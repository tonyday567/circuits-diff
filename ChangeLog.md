0.1.0.0
===

- Extracted `NumHask.Diff` from `numhask-free`.
- Carrier-only package: `Diff'` newtype with NumHask instances for
  reverse-mode automatic differentiation.
- Add `Circuit.Diff.Pullback` (unchecked cotangent carrier `Pullback` and
  `evalPullback`) moved from `circuits`, with its oracles in
  `circuits-diff-axioma`.
