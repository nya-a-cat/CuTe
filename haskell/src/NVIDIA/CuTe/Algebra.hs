module NVIDIA.CuTe.Algebra
  ( composition
  , rightInverse
  , leftInverse
  , complement
  , complementTo
  , logicalDivide
  , logicalProduct
  , nullspace
  , greatestCommonDomain
  , layoutAdd
  ) where

import Data.List (sortOn)
import NVIDIA.CuTe.Internal
import NVIDIA.CuTe.Layout
import NVIDIA.CuTe.Shape

composition :: Layout -> Layout -> Either CuteError Layout
composition a b =
  case layoutTree b of
    Tuple modes -> makeLayout <$> traverse (composition a . UnsafeLayout) modes
    Leaf (extent, stride) -> composeLeaf (coalesceZ a) extent stride

rightInverse :: Layout -> Layout
rightInverse value =
  let modes = flatModes (coalesceZ value)
      prefixes = take (length modes) (scanl (*) 1 (map fst modes))
      chain = sortOn (\(stride, _, _) -> stride) (zip3 (map snd modes) (map fst modes) prefixes)
      result = follow 1 chain
   in coalesce (fromFlatModes result)
 where
  follow _ [] = []
  follow current ((stride, extent, domainStride) : more)
    | stride == 0 || extent == 1 = follow current more
    | stride /= current = follow current more
    | otherwise = (extent, domainStride) : follow (extent * current) more

leftInverse :: Layout -> Either CuteError Layout
leftInverse value = do
  let modes = flatModes (coalesceZ value)
      prefixes = take (length modes) (scanl (*) 1 (map fst modes))
      chain = sortOn (\(stride, _, _) -> stride) (zip3 (map snd modes) (map fst modes) prefixes)
  result <- follow 1 [(1, 0)] chain
  pure (coalesceZ (fromFlatModes result))
 where
  follow _ result [] = Right result
  follow current result ((stride, extent, domainStride) : more)
    | stride == 0 || extent == 1 = follow current result more
    | otherwise =
        let (gap, remainder) = stride `divMod` current
            previousExtent = fst (last result)
         in if remainder /= 0
              then Left DivisibilityViolation
              else
                if gap < previousExtent
                  then Left NonInjectiveLayout
                  else
                    let padded = init result ++ [(gap, snd (last result))]
                     in follow (current * gap) (padded ++ [(extent, domainStride)]) more

complement :: Layout -> Either CuteError Layout
complement value = do
  (shapes, strides') <- foldComplement [] [1] ordered
  pure (coalesceZ (fromFlatModes (zip (shapes ++ [1]) strides')))
 where
  ordered = sortOn snd (flatModes value)

complementTo :: Layout -> Shape -> Either CuteError Layout
complementTo value target = do
  validateShape target
  base <- complement value
  let modes = flatModes base
      (prefix, finalMode) = (init modes, last modes)
      residual = residualExtents (snd finalMode) (flattenTree target)
      residualShape = Tuple (map Leaf residual)
  tailLayout <- compactWith (snd finalMode) residualShape
  pure (coalesce (makeLayout (map (fromFlatModes . pure) prefix ++ [tailLayout])))

logicalDivide :: Layout -> Layout -> Either CuteError Layout
logicalDivide a tile = do
  rest <- complementTo tile (layoutShape a)
  composition a (makeLayout [tile, rest])

logicalProduct :: Layout -> Layout -> Either CuteError Layout
logicalProduct a tiler = do
  holes <- complement a
  repeated <- composition holes tiler
  pure (makeLayout [a, repeated])

nullspace :: Layout -> Layout
nullspace value =
  let modes = flatModes value
      prefixes = take (length modes) (scanl (*) 1 (map fst modes))
      zeroModes = [(extent, prefix) | ((extent, stride), prefix) <- zip modes prefixes, stride == 0]
   in fromFlatModes zeroModes

greatestCommonDomain :: Shape -> Shape -> Either CuteError Layout
greatestCommonDomain a b = do
  validateShape a
  validateShape b
  let result = walk (flattenTree a) (flattenTree b) 1 1 []
  pure (fromFlatModes (if null result then [(1, 0)] else result))

layoutAdd :: Layout -> Layout -> Either CuteError Layout
layoutAdd a b
  | layoutSize a /= layoutSize b = Left (SizeMismatch (layoutSize a) (layoutSize b))
  | otherwise = do
      let ac = coalesce a
          bc = coalesce b
      domain <- greatestCommonDomain (layoutShape ac) (layoutShape bc)
      if layoutSize domain /= layoutSize a
        then Left DivisibilityViolation
        else do
          newStrides <- traverse addAt (flattenTree (layoutStride domain))
          strideTree <-
            case rebuildLike (layoutShape domain) newStrides of
              Just (result, []) -> Right result
              _ -> Left ProfileMismatch
          coalesce <$> layout (layoutShape domain) strideTree
 where
  addAt offset = (+) <$> evaluateFlat a offset <*> evaluateFlat b offset

composeLeaf :: Layout -> Integer -> Integer -> Either CuteError Layout
composeLeaf a extent stride
  | stride == 0 = Right (fromFlatModes [(extent, 0)])
  | extent == 1 = do
      mapped <- evaluateFlat a stride
      pure (fromFlatModes [(1, mapped)])
  | stride < 0 = Left DivisibilityViolation
  | otherwise = do
      truncated <- truncateModes (stride * extent) (flatModes a)
      shifted <- removePrefix stride truncated
      pure (coalesce (fromFlatModes shifted))

truncateModes :: Integer -> [(Integer, Integer)] -> Either CuteError [(Integer, Integer)]
truncateModes _ [] = Left EmptyLayout
truncateModes target [( _, stride)] = Right [(target, stride)]
truncateModes target ((extent, stride) : more) =
  let (quotient, remainder) = target `divMod` extent
   in if quotient == 0
        then Right [(remainder, stride)]
        else
          if remainder /= 0
            then Left DivisibilityViolation
            else ((extent, stride) :) <$> truncateModes quotient more

removePrefix :: Integer -> [(Integer, Integer)] -> Either CuteError [(Integer, Integer)]
removePrefix _ [] = Left EmptyLayout
removePrefix prefix [(extent, stride)] =
  let (quotient, remainder) = extent `divMod` prefix
   in if remainder == 0
        then Right [(quotient, stride * prefix)]
        else Left DivisibilityViolation
removePrefix prefix ((extent, stride) : more) =
  let (quotient, remainder) = extent `divMod` prefix
   in if remainder == 0
        then Right ((quotient, stride * prefix) : more)
        else
          let (nextPrefix, prefixRemainder) = prefix `divMod` extent
           in if prefixRemainder /= 0
                then Left DivisibilityViolation
                else ((1, stride) :) <$> removePrefix nextPrefix more

foldComplement
  :: [Integer]
  -> [Integer]
  -> [(Integer, Integer)]
  -> Either CuteError ([Integer], [Integer])
foldComplement shapes strides' [] = Right (shapes, strides')
foldComplement shapes strides' ((extent, stride) : more)
  | stride == 0 || extent == 1 = foldComplement shapes strides' more
  | stride < last strides' = Left NonInjectiveLayout
  | otherwise =
      foldComplement
        (shapes ++ [stride `div` last strides'])
        (strides' ++ [stride * extent])
        more

residualExtents :: Integer -> [Integer] -> [Integer]
residualExtents _ [] = []
residualExtents covered (extent : more) =
  ceilingDiv extent covered : residualExtents (ceilingDiv covered extent) more

ceilingDiv :: Integer -> Integer -> Integer
ceilingDiv numerator denominator = (numerator + denominator - 1) `div` denominator

walk
  :: [Integer]
  -> [Integer]
  -> Integer
  -> Integer
  -> [(Integer, Integer)]
  -> [(Integer, Integer)]
walk [] _ _ _ result = result
walk _ [] _ _ result = result
walk (1 : as) bs pA pB result = walk as bs pA pB result
walk as (1 : bs) pA pB result = walk as bs pA pB result
walk left@(a : as) right@(b : bs) pA pB result =
  let aligned = lcm pA pB
      residueA = aligned `div` pA
      residueB = aligned `div` pB
      alignedFactor =
        if a `mod` residueA == 0 && b `mod` residueB == 0
          then gcd (a `div` residueA) (b `div` residueB)
          else 1
   in if alignedFactor /= 1
        then
          walk
            ((a `div` (residueA * alignedFactor)) : as)
            ((b `div` (residueB * alignedFactor)) : bs)
            (aligned * alignedFactor)
            (aligned * alignedFactor)
            (result ++ [(alignedFactor, aligned)])
        else
          let endA = pA * a
              endB = pB * b
              advanceA = endB `mod` endA == 0 || endA `mod` endB /= 0
              advanceB = endA `mod` endB == 0 || endB `mod` endA /= 0
              nextA = if advanceA then as else left
              nextB = if advanceB then bs else right
              nextPA = if advanceA then endA else pA
              nextPB = if advanceB then endB else pB
           in walk nextA nextB nextPA nextPB result
