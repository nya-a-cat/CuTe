module NVIDIA.CuTe.Layout
  ( layout
  , compact
  , compactWith
  , makeLayout
  , layoutShape
  , layoutStride
  , layoutSize
  , layoutRank
  , layoutDepth
  , evaluate
  , evaluateFlat
  , subLayout
  , coalesce
  , coalesceZ
  , makeLayoutLike
  , makeOrderedLayout
  , fromFlatModes
  , flatModes
  ) where

import Data.List (sortOn)
import NVIDIA.CuTe.Internal
import NVIDIA.CuTe.Shape

layout :: Shape -> Stride -> Either CuteError Layout
layout shape stride = do
  validateShape shape
  case zipTree (,) shape stride of
    Just result -> Right (UnsafeLayout result)
    Nothing -> Left ProfileMismatch

compact :: Shape -> Either CuteError Layout
compact = compactWith 1

compactWith :: Integer -> Shape -> Either CuteError Layout
compactWith base shape = prefixProducts base shape >>= layout shape

makeLayout :: [Layout] -> Layout
makeLayout = UnsafeLayout . Tuple . map layoutTree

layoutShape :: Layout -> Shape
layoutShape (UnsafeLayout tree) = fst (unzipTree tree)

layoutStride :: Layout -> Stride
layoutStride (UnsafeLayout tree) = snd (unzipTree tree)

layoutSize :: Layout -> Integer
layoutSize = shapeSize . layoutShape

layoutRank :: Layout -> Int
layoutRank = treeRank . layoutShape

layoutDepth :: Layout -> Int
layoutDepth = treeDepth . layoutShape

evaluate :: Layout -> Coord -> Either CuteError Integer
evaluate value coordinate = do
  natural <- naturalize coordinate (layoutShape value)
  case zipTree (*) natural (layoutStride value) of
    Just products -> Right (sum (flattenTree products))
    Nothing -> Left CoordinateMismatch

evaluateFlat :: Layout -> Integer -> Either CuteError Integer
evaluateFlat value = evaluate value . Leaf

subLayout :: [Int] -> Layout -> Either CuteError Layout
subLayout path value = UnsafeLayout <$> descend path (layoutTree value)
 where
  descend [] tree = Right tree
  descend (0 : rest) tree@(Leaf _) = descend rest tree
  descend modes@(mode : rest) (Tuple xs)
    | mode < 0 || mode >= length xs = Left (InvalidMode modes)
    | otherwise = descend rest (xs !! mode)
  descend modes (Leaf _) = Left (InvalidMode modes)

coalesceZ :: Layout -> Layout
coalesceZ = fromFlatModes . foldModes . flatModes

coalesce :: Layout -> Layout
coalesce value =
  case flatModes (coalesceZ value) of
    modes@(_ : _ : _) | fst (last modes) == 1 -> fromFlatModes (init modes)
    _ -> coalesceZ value

makeLayoutLike :: Layout -> Layout
makeLayoutLike value =
  let modes = flatModes value
      indexed = zip [0 :: Int ..] modes
      ordered = sortOn (snd . snd) indexed
      (_, assigned) = foldl assign (1, replicate (length modes) 0) ordered
      result = zip (map fst modes) assigned
   in rebuildFromShape (layoutShape value) result
 where
  assign (current, output) (i, (extent, sourceStride))
    | sourceStride == 0 = (current, output)
    | otherwise = (current * extent, replaceAt i current output)

makeOrderedLayout :: Shape -> Tree Integer -> Either CuteError Layout
makeOrderedLayout shape order = do
  validateShape shape
  if not (sameProfile shape order)
    then Left ProfileMismatch
    else do
      let extents = flattenTree shape
          indexed = zip3 [0 :: Int ..] extents (flattenTree order)
          ordered = sortOn (\(_, _, priority) -> priority) indexed
          (_, assigned) = foldl assign (1, replicate (length extents) 0) ordered
      case rebuildLike shape assigned of
        Just (stride, []) -> layout shape stride
        _ -> Left ProfileMismatch
 where
  assign (current, output) (i, extent, _) =
    (current * extent, replaceAt i current output)

fromFlatModes :: [(Integer, Integer)] -> Layout
fromFlatModes [] = UnsafeLayout (Leaf (1, 0))
fromFlatModes [mode] = UnsafeLayout (Leaf mode)
fromFlatModes modes = UnsafeLayout (Tuple (map Leaf modes))

flatModes :: Layout -> [(Integer, Integer)]
flatModes = flattenTree . layoutTree

naturalize :: Coord -> Shape -> Either CuteError Coord
naturalize (Leaf i) shape = idxToCoord i shape
naturalize (Tuple cs) (Tuple ss)
  | length cs == length ss = Tuple <$> sequence (zipWith naturalize cs ss)
  | otherwise = Left CoordinateMismatch
naturalize (Tuple _) (Leaf _) = Left CoordinateMismatch

foldModes :: [(Integer, Integer)] -> [(Integer, Integer)]
foldModes = foldl append []
 where
  append modes next = merge (dropTrailingUnits modes) next
  dropTrailingUnits = reverse . dropWhile ((== 1) . fst) . reverse
  merge [] mode = [mode]
  merge modes (sb, db) =
    let (sa, da) = last modes
     in if sa * da == db && (sa - 1) * da + db == (2 * sa - 1) * da
          then init modes ++ [(sa * sb, da)]
          else modes ++ [(sb, db)]

rebuildFromShape :: Shape -> [(Integer, Integer)] -> Layout
rebuildFromShape shape modes =
  case rebuildLike shape modes of
    Just (tree, []) -> UnsafeLayout tree
    _ -> fromFlatModes modes

replaceAt :: Int -> a -> [a] -> [a]
replaceAt i value xs = take i xs ++ [value] ++ drop (i + 1) xs
