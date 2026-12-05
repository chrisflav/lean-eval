import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import EvalTools.Markers

namespace LeanEval.NumberTheory.ZaharescuQuadraticApproximation

/-!
# Zaharescu's Quadratic Diophantine Approximation Theorem

For every `ε > 0`, there exists a constant `C > 0` depending only on `ε` such that for every real
number `ξ` and every integer `N ≥ 1`, there exists `n ∈ {1, ..., N}` satisfying
`‖n² ξ‖ ≤ C N^(-4/7 + ε)`, where `‖x‖ = |x - round x|` is the distance to the nearest integer
(A. Zaharescu, *Small values of `n² α (mod 1)`*, *Inventiones Mathematicae* **121** (1995),
379–388, Theorem 2).

This improves Heilbronn's (1948) uniform exponent `1/2 - ε` to `4/7 - ε`. The nearest-integer
distance `TauCeti.distInt` is taken directly from
`TauCeti.NumberTheory.CircleMethod.AdditiveCharacter`.
-/

open TauCeti

/-- **Zaharescu's Quadratic Diophantine Approximation Theorem**
(A. Zaharescu, *Small values of $n^2 \alpha \pmod{1}$*, *Inventiones Mathematicae* **121** (1995),
379–388, Theorem 2, DOI: `10.1007/BF01884304`): for every $\varepsilon > 0$, there exists a
constant $C > 0$ depending only on $\varepsilon$ such that for every real $\xi$ and every integer
$N \ge 1$, there exists $n \in \{1, \dots, N\}$ with
$\|n^2 \xi\|_{\mathbb{Z}} \le C N^{-4/7 + \varepsilon}$. -/
@[eval_problem]
theorem zaharescu_quadratic_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        distInt ((n : ℝ) ^ 2 * ξ) ≤ C * (N : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  sorry

end LeanEval.NumberTheory.ZaharescuQuadraticApproximation
