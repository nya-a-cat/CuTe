module Main (main) where

import Control.Monad (forM_, unless)
import Data.List (sort)
import NVIDIA.CuTe
import System.Exit (exitFailure)

main :: IO ()
main = do
  shapeProperties
  layoutProperties
  algebraExamples
  algebraProperties
  putStrLn "All CuTe Haskell tests passed."

shapeProperties :: IO ()
shapeProperties = do
  let s = tuple [dim 3, tuple [dim 2, dim 4]]
  expectEqual "shape size" 24 (shapeSize s)
  expectEqual "shape rank" 2 (treeRank s)
  expectEqual "shape depth" 2 (treeDepth s)
  forM_ [0 .. shapeSize s - 1] $ \i -> do
    coordinate <- require (idxToCoord i s)
    expectEqual "coordinate round trip" i =<< require (coordToIndex coordinate s)
  expectEqual "flat coordinate" 17 =<< require (coordToIndex (coords [index 2, index 5]) s)
  expect "compatibility" (compatible (dim 24) s)
  expect "weak congruence" (weaklyCongruent (dim 0) s)
  expectEqual
    "common refinement"
    (tuple [dim 2, tuple [dim 3, dim 5]])
    =<< require (commonRefinement (tuple [dim 2, dim 15]) (tuple [dim 2, tuple [dim 3, dim 5]]))
  expectEqual
    "common coarsening"
    (tuple [dim 4, dim 15])
    =<< require (commonCoarsening (tuple [dim 4, tuple [dim 3, dim 5]]) (tuple [tuple [dim 2, dim 2], dim 15]))

layoutProperties :: IO ()
layoutProperties = do
  matrix <- make (tuple [dim 3, dim 4]) (strides [step 4, step 1])
  expectEqual "row-major natural evaluation" 11 =<< require (evaluate matrix (coords [index 2, index 3]))
  expectEqual "row-major flat evaluation" 11 =<< require (evaluateFlat matrix 11)

  hierarchical <- make (tuple [dim 3, tuple [dim 2, dim 4]]) (strides [step 2, strides [step 1, step 6]])
  expectEqual "hierarchical evaluation" 8 =<< require (evaluateFlat hierarchical 7)
  forM_ [0 .. layoutSize hierarchical - 1] $ \i -> do
    coordinate <- require (idxToCoord i (layoutShape hierarchical))
    flatValue <- require (evaluateFlat hierarchical i)
    naturalValue <- require (evaluate hierarchical coordinate)
    expectEqual "coordinate forms agree" flatValue naturalValue

  compactLayout <- require (compact (tuple [dim 4, dim 8]))
  expectedCompact <- make (tuple [dim 4, dim 8]) (strides [step 1, step 4])
  expectEqual "compact layout" expectedCompact compactLayout

  source <- make (tuple [dim 2, tuple [dim 1, dim 6]]) (strides [step 1, strides [step 6, step 2]])
  expectedCoalesced <- make (dim 12) (step 1)
  expectEqual "coalesce" expectedCoalesced (coalesce source)
  forM_ [0 .. layoutSize source - 1] $ \i -> do
    sourceValue <- require (evaluateFlat source i)
    coalescedValue <- require (evaluateFlat (coalesce source) i)
    expectEqual "coalesce preserves map" sourceValue coalescedValue

  ordered <- require (makeOrderedLayout (tuple [dim 4, dim 8]) (tuple [Leaf 1, Leaf 0]))
  rowMajor <- make (tuple [dim 4, dim 8]) (strides [step 8, step 1])
  expectEqual "ordered layout" rowMajor ordered

algebraExamples :: IO ()
algebraExamples = do
  a <- make (tuple [dim 6, dim 2]) (strides [step 8, step 2])
  b <- make (tuple [dim 4, dim 3]) (strides [step 3, step 1])
  composed <- require (composition a b)
  expectedComposition <-
    make
      (tuple [tuple [dim 2, dim 2], dim 3])
      (strides [strides [step 24, step 2], step 8])
  expectEqual "composition example" expectedComposition composed

  columnMajor <- make (tuple [dim 4, dim 8]) (strides [step 1, step 4])
  inverse <- make (dim 32) (step 1)
  expectEqual "right inverse" inverse (rightInverse columnMajor)
  expectEqual "left inverse" inverse =<< require (leftInverse columnMajor)

  sparse <- make (dim 4) (step 2)
  expectedComplement <- make (tuple [dim 2, dim 1]) (strides [step 1, step 8])
  expectEqual "complement" expectedComplement =<< require (complement sparse)

  dividend <- make (dim 24) (step 1)
  divisor <- make (dim 4) (step 2)
  divided <- require (logicalDivide dividend divisor)
  expectedDivide <-
    make
      (tuple [dim 4, tuple [dim 2, dim 3]])
      (strides [step 2, strides [step 1, step 8]])
  expectEqual "logical divide" expectedDivide divided

  tile <- make (tuple [dim 2, dim 2]) (strides [step 4, step 1])
  repetitions <- make (dim 6) (step 1)
  productLayout <- require (logicalProduct tile repetitions)
  expectedProduct <-
    make
      (tuple [tuple [dim 2, dim 2], tuple [dim 2, dim 3]])
      (strides [strides [step 4, step 1], strides [step 2, step 8]])
  expectEqual "logical product" expectedProduct productLayout

  withNull <- make (tuple [dim 2, dim 4, dim 6]) (strides [step 1, step 2, step 0])
  expectedNull <- make (dim 6) (step 8)
  expectEqual "nullspace" expectedNull (nullspace withNull)

  gcdLayout <- require (greatestCommonDomain (tuple [dim 5, dim 3, dim 4]) (tuple [dim 10, dim 6]))
  expectedGcd <- make (tuple [dim 5, dim 2]) (strides [step 1, step 30])
  expectEqual "greatest common domain" expectedGcd gcdLayout

  addLeft <- make (tuple [dim 4, dim 3]) (strides [step 1, step 4])
  addRight <- make (tuple [dim 4, dim 3]) (strides [step 3, step 1])
  added <- require (layoutAdd addLeft addRight)
  expectedAdd <- make (tuple [dim 4, dim 3]) (strides [step 4, step 5])
  expectEqual "layout add" expectedAdd added

algebraProperties :: IO ()
algebraProperties = do
  layouts <- sequence
    [ make (tuple [dim 4, dim 8]) (strides [step 1, step 4])
    , make (tuple [dim 4, dim 8]) (strides [step 8, step 1])
    , make (tuple [dim 2, dim 3, dim 4]) (strides [step 1, step 2, step 6])
    , make (tuple [dim 2, dim 3, dim 4]) (strides [step 12, step 4, step 1])
    ]
  forM_ layouts $ \value -> do
    let inverse = rightInverse value
    forM_ [0 .. layoutSize inverse - 1] $ \i -> do
      ri <- require (evaluateFlat inverse i)
      ari <- require (evaluateFlat value ri)
      rari <- require (evaluateFlat inverse ari)
      expectEqual "right-inverse law" ri rari

  original <- make (dim 24) (step 1)
  tile <- make (dim 4) (step 2)
  divided <- require (logicalDivide original tile)
  originalImage <- traverse (require . evaluateFlat original) [0 .. layoutSize original - 1]
  dividedImage <- traverse (require . evaluateFlat divided) [0 .. layoutSize divided - 1]
  expectEqual "logical divide preserves image" (sort originalImage) (sort dividedImage)

make :: Shape -> Stride -> IO Layout
make shape stride = require (layout shape stride)

require :: Show e => Either e a -> IO a
require (Right value) = pure value
require (Left err) = do
  putStrLn ("Unexpected error: " ++ show err)
  exitFailure

expect :: String -> Bool -> IO ()
expect label condition = unless condition $ do
  putStrLn ("FAILED: " ++ label)
  exitFailure

expectEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
expectEqual label expected actual =
  unless (expected == actual) $ do
    putStrLn ("FAILED: " ++ label)
    putStrLn ("  expected: " ++ show expected)
    putStrLn ("  actual:   " ++ show actual)
    exitFailure
