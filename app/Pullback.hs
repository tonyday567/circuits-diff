-- | Pullback oracles — the chain-rule-under-feedback claim of
-- 'Circuit.Diff.Pullback.evalPullback' and the lazy-knot behaviour of the
-- @Trace (,) Pullback@ instance.
--
-- Ported from the former @circuits@ @Axioma.Pullback@ topic when
-- 'Circuit.Diff.Pullback' moved here. Each assertion names exactly what it
-- tests: 'evalPullback' composition through copy/tensor/merge and through a
-- library 'trace' knot; the zero-coupling lazy knot; an identity self-coupling
-- knot whose output path does not demand the recursive channel; and a
-- strict-'Double' knot whose output path demands nonzero self-coupling and
-- diverges.
module Pullback
  ( runPullbackTests,
  )
where

import Circuit.Bimonoid (Copy (..), Merge (..))
import Circuit.Category ((.))
import Circuit.Diff.Pullback (Pullback (..), evalPullback)
import Circuit.Net (Net, widen)
import Circuit.Syntax (Layer (unit), Syntax (Lift))
import Circuit.Tensor (SemiTensor (..), Tensor)
import Circuit.Traced (Trace (..))
import Control.Exception (evaluate)
import Data.Maybe (isNothing)
import System.Exit (exitFailure)
import System.Timeout (timeout)
import Prelude hiding (id, (.)) -- avoid clash with NumHask.Prelude

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-9

check :: String -> Bool -> IO ()
check name ok =
  if ok
    then putStrLn $ "  PASS " ++ name
    else do
      putStrLn $ "  FAIL " ++ name
      exitFailure

-- | Cotangent net for the acyclic chain-rule clause: the cotangent flow of
-- the primal map @u ↦ 2u + 3u@, built from copy, parallel scale, and merge
-- rows. Guards the 'evalPullback' chain-rule claim.
chainNet :: Net (,) Pullback Double Double
chainNet = mergeN . parN . copyN
  where
    copyN :: Net (,) Pullback Double (Double, Double)
    copyN = unit (copy :: Pullback Double (Double, Double))
    parN :: Net (,) Pullback (Double, Double) (Double, Double)
    parN = widen (tensor (Lift (Pullback (* 2))) (Lift (Pullback (* 3))))
    mergeN :: Net (,) Pullback (Double, Double) Double
    mergeN = unit (merge :: Pullback (Double, Double) Double)

-- | Convergent feedback body: the channel-out cotangent @dx = 3 dy@ has no
-- self-coupling, so the lazy 'trace' knot terminates.  Primal story:
-- @x' = 2u@, @y = 3x@, composite gradient @dy/du = 6@.  Guards the
-- zero-coupling lazy-knot behaviour of the @Trace (,) Pullback@ instance.
convergentBody :: Pullback (Double, Double) (Double, Double)
convergentBody = Pullback (\(dx', dy) -> (3.0 * dy, 2.0 * dx'))

-- | Cotangent net combining a library 'trace' knot with a downstream
-- pullback: @evalPullback@ composes the knot's cotangent with the later
-- stage under plain arrow composition.  The downstream scale doubles the
-- convergent body's @6@ to @12@.
traceChainNet :: Net (,) Pullback Double Double
traceChainNet = unit (Pullback (* 2)) . unit (trace convergentBody)

-- | Demanding feedback body: channel self-coupling @a = 0.5@ and output
-- @db = b * dx'@ demands @dx'@, so the lazy 'trace' knot loops on strict
-- 'Double' despite the primal fixed point @x = 4u@ (composite gradient @8@).
-- Guards only the divergence of nonzero demanding self-coupling; no closed
-- form is used or asserted.
divergentBody :: Pullback (Double, Double) (Double, Double)
divergentBody = Pullback (\(dx', dy) -> (a * dx' + c * dy, b * dx'))
  where
    a = 0.5
    b = 2.0
    c = 2.0

-- | Identity self-coupling feedback body: the channel self-coupling is @1@,
-- yet the output @db = dc@ does not demand @dx@, so the lazy knot returns
-- the input cotangent rather than diverging.
identitySelfCouplingBody :: Pullback (Double, Double) (Double, Double)
identitySelfCouplingBody = Pullback (\(dx, dc) -> (dx, dc))

runPullbackTests :: IO ()
runPullbackTests = do
  putStrLn "Pullback oracles"
  check
    "evalPullback: acyclic cotangent chain rule via copy, tensor, and merge"
    (near (evalPullback chainNet 1.0) 5.0)
  check
    "evalPullback: cotangent chain rule composes a library trace knot with a downstream pullback"
    (near (evalPullback traceChainNet 1.0) 12.0)
  check
    "trace (Pullback): zero-coupling lazy knot returns the demanded cotangent"
    (near (runPullback (trace convergentBody) 1.0) 6.0)
  check
    "trace (Pullback): identity self-coupling does not diverge when the output path ignores the channel"
    (near (runPullback (trace identitySelfCouplingBody) 1.0) 1.0)
  result <- timeout 1000000 (evaluate (runPullback (trace divergentBody) 1.0))
  check
    "trace (Pullback): demanding nonzero self-coupling diverges on strict Double"
    (isNothing result)
