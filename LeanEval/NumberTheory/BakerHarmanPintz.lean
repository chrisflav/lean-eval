import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.PrimeCounting
import EvalTools.Markers

/-!
# Baker–Harman–Pintz Short-Interval Prime Theorem

This module states the Baker–Harman–Pintz (2001) lower bound for primes in short intervals:
there exist constants $c > 0$ and $X_0 \ge 2$ such that for every real number $x \ge X_0$,
the half-open interval $(x - x^{21/40}, x]$ contains at least $c x^{21/40} / \log x$ prime numbers:
\[
  \frac{c \, x^{21/40}}{\log x} \le \pi(\lfloor x \rfloor) - \pi(\lfloor x - x^{21/40} \rfloor).
\]

Reference: R. C. Baker, G. Harman, and J. Pintz (2001), *The difference between consecutive
primes, II*, Proc. London Math. Soc. (3) 83, no. 3, 532–562, Theorem 1.
<https://doi.org/10.1112/plms/83.3.532>
-/

namespace LeanEval.NumberTheory.BakerHarmanPintz

/-- **Baker–Harman–Pintz Short-Interval Prime Theorem**: there exist constants `c > 0` and
`X₀ ≥ 2` such that for every real number `x ≥ X₀`, the half-open interval
`(x - x ^ (21 / 40), x]` contains at least `c * x ^ (21 / 40) / Real.log x` prime numbers, i.e.,
`c * x ^ ((21 : ℝ) / 40) / Real.log x ≤
  (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ)`.

Reference: R. C. Baker, G. Harman, and J. Pintz (2001), *The difference between consecutive
primes, II*, Proc. London Math. Soc. (3) 83, no. 3, 532–562, Theorem 1. -/
@[eval_problem]
theorem baker_harman_pintz_short_interval_primes :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x ^ ((21 : ℝ) / 40) / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) -
          (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ) := by
  sorry

end LeanEval.NumberTheory.BakerHarmanPintz
