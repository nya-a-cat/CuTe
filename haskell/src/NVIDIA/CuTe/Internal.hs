{-# LANGUAGE DeriveFoldable #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE DeriveTraversable #-}

module NVIDIA.CuTe.Internal
  ( Tree (..)
  , Shape
  , Coord
  , Stride
  , Layout (..)
  , CuteError (..)
  , flattenTree
  , rebuildLike
  , sameProfile
  , zipTree
  , unzipTree
  , unwrapTree
  , renderTree
  ) where

import Data.List (intercalate)

data Tree a
  = Leaf !a
  | Tuple [Tree a]
  deriving (Eq, Foldable, Functor, Ord, Traversable)

type Shape = Tree Integer
type Coord = Tree Integer
type Stride = Tree Integer

-- Pairing every extent with its stride makes profile mismatch impossible
-- after construction.
newtype Layout = UnsafeLayout {layoutTree :: Tree (Integer, Integer)}
  deriving (Eq)

data CuteError
  = InvalidExtent !Integer
  | ProfileMismatch
  | CoordinateMismatch
  | InvalidMode [Int]
  | RankMismatch !Int !Int
  | DivisibilityViolation
  | NonInjectiveLayout
  | SizeMismatch !Integer !Integer
  | EmptyLayout
  deriving (Eq, Show)

instance Show a => Show (Tree a) where
  show = renderTree

instance Show Layout where
  show (UnsafeLayout tree) =
    let (s, d) = unzipTree tree
     in renderTree s ++ ":" ++ renderTree d

flattenTree :: Tree a -> [a]
flattenTree (Leaf x) = [x]
flattenTree (Tuple xs) = concatMap flattenTree xs

rebuildLike :: Tree b -> [a] -> Maybe (Tree a, [a])
rebuildLike (Leaf _) (x : xs) = Just (Leaf x, xs)
rebuildLike (Leaf _) [] = Nothing
rebuildLike (Tuple ps) xs = do
  (values, rest) <- go ps xs
  pure (Tuple values, rest)
 where
  go [] ys = Just ([], ys)
  go (p : more) ys = do
    (value, ys') <- rebuildLike p ys
    (values, ys'') <- go more ys'
    pure (value : values, ys'')

sameProfile :: Tree a -> Tree b -> Bool
sameProfile (Leaf _) (Leaf _) = True
sameProfile (Tuple as) (Tuple bs) =
  length as == length bs && and (zipWith sameProfile as bs)
sameProfile _ _ = False

zipTree :: (a -> b -> c) -> Tree a -> Tree b -> Maybe (Tree c)
zipTree f (Leaf a) (Leaf b) = Just (Leaf (f a b))
zipTree f (Tuple as) (Tuple bs)
  | length as == length bs = Tuple <$> sequence (zipWith (zipTree f) as bs)
zipTree _ _ _ = Nothing

unzipTree :: Tree (a, b) -> (Tree a, Tree b)
unzipTree (Leaf (a, b)) = (Leaf a, Leaf b)
unzipTree (Tuple xs) =
  let pairs = map unzipTree xs
   in (Tuple (map fst pairs), Tuple (map snd pairs))

unwrapTree :: Tree a -> Tree a
unwrapTree (Tuple [x]) = unwrapTree x
unwrapTree x = x

renderTree :: Show a => Tree a -> String
renderTree (Leaf x) = show x
renderTree (Tuple xs) =
  case xs of
    [x] -> "(" ++ renderTree x ++ ",)"
    _ -> "(" ++ intercalate ", " (map renderTree xs) ++ ")"
