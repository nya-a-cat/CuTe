module NVIDIA.CuTe.Shape
  ( dim
  , tuple
  , index
  , coords
  , step
  , strides
  , shapeSize
  , treeRank
  , treeDepth
  , congruent
  , weaklyCongruent
  , compatible
  , commonRefinement
  , commonCoarsening
  , idxToCoord
  , coordToIndex
  , coordinates
  , prefixProducts
  , validateShape
  ) where

import Control.Monad (foldM)
import NVIDIA.CuTe.Internal

dim :: Integer -> Shape
dim = Leaf

tuple :: [Tree a] -> Tree a
tuple = Tuple

index :: Integer -> Coord
index = Leaf

coords :: [Coord] -> Coord
coords = Tuple

step :: Integer -> Stride
step = Leaf

strides :: [Stride] -> Stride
strides = Tuple

shapeSize :: Shape -> Integer
shapeSize = product . flattenTree

treeRank :: Tree a -> Int
treeRank (Leaf _) = 1
treeRank (Tuple xs) = length xs

treeDepth :: Tree a -> Int
treeDepth (Leaf _) = 0
treeDepth (Tuple xs) = 1 + maximum (0 : map treeDepth xs)

congruent :: Tree a -> Tree b -> Bool
congruent = sameProfile

weaklyCongruent :: Tree a -> Tree b -> Bool
weaklyCongruent (Leaf _) _ = True
weaklyCongruent (Tuple as) (Tuple bs) =
  length as == length bs && and (zipWith weaklyCongruent as bs)
weaklyCongruent (Tuple _) (Leaf _) = False

compatible :: Shape -> Shape -> Bool
compatible (Leaf a) b = a == shapeSize b
compatible (Tuple as) (Tuple bs) =
  length as == length bs && and (zipWith compatible as bs)
compatible (Tuple _) (Leaf _) = False

commonRefinement :: Shape -> Shape -> Either CuteError Shape
commonRefinement a b = do
  validateShape a
  validateShape b
  refine a b
 where
  refine (Leaf x) (Leaf y)
    | x == y = Right (Leaf x)
    | otherwise = Left (SizeMismatch x y)
  refine x@(Leaf n) y@(Tuple _)
    | n == shapeSize y = Right y
    | otherwise = Left (SizeMismatch n (shapeSize y))
  refine x@(Tuple _) y@(Leaf n)
    | shapeSize x == n = Right x
    | otherwise = Left (SizeMismatch (shapeSize x) n)
  refine (Tuple xs) (Tuple ys)
    | length xs /= length ys = Left (RankMismatch (length xs) (length ys))
    | otherwise = Tuple <$> sequence (zipWith refine xs ys)

commonCoarsening :: Shape -> Shape -> Either CuteError Shape
commonCoarsening a b = do
  validateShape a
  validateShape b
  if shapeSize a /= shapeSize b
    then Left (SizeMismatch (shapeSize a) (shapeSize b))
    else Right (coarsen a b)
 where
  coarsen (Tuple xs) (Tuple ys)
    | length xs == length ys =
        case sequence (zipWith commonCoarsening xs ys) of
          Right result -> Tuple result
          Left _ -> Leaf (product (map shapeSize xs))
  coarsen x _ = Leaf (shapeSize x)

idxToCoord :: Integer -> Shape -> Either CuteError Coord
idxToCoord idx shape = do
  validateShape shape
  case flattenTree shape of
    [] -> Right (Tuple [])
    extents -> do
      let natural = unravel idx extents
      case rebuildLike shape natural of
        Just (result, []) -> Right result
        _ -> Left CoordinateMismatch
 where
  unravel x [_] = [x]
  unravel x (extent : rest) =
    let (q, r) = x `divMod` extent
     in r : unravel q rest
  unravel _ [] = []

coordToIndex :: Coord -> Shape -> Either CuteError Integer
coordToIndex (Leaf i) _ = Right i
coordToIndex (Tuple cs) (Tuple ss)
  | length cs /= length ss = Left CoordinateMismatch
  | otherwise = do
      values <- sequence (zipWith coordToIndex cs ss)
      let bases = scanl (*) 1 (map shapeSize ss)
      pure (sum (zipWith (*) values bases))
coordToIndex (Tuple _) (Leaf _) = Left CoordinateMismatch

coordinates :: Shape -> Either CuteError [Coord]
coordinates shape = do
  validateShape shape
  traverse (`idxToCoord` shape) [0 .. shapeSize shape - 1]

prefixProducts :: Integer -> Shape -> Either CuteError Stride
prefixProducts base shape = do
  validateShape shape
  let values = take (length (flattenTree shape)) (scanl (*) base (flattenTree shape))
  case rebuildLike shape values of
    Just (result, []) -> Right result
    _ -> Left ProfileMismatch

validateShape :: Shape -> Either CuteError ()
validateShape = foldM check () . flattenTree
 where
  check () extent
    | extent > 0 = Right ()
    | otherwise = Left (InvalidExtent extent)
