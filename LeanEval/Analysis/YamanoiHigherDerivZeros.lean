import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EvalTools.Markers

/-!
# Yamanoi's Theorem on Zeros of Higher Derivatives

This file states Yamanoi's second-main-theorem inequality for zeros of higher derivatives
of transcendental meromorphic functions in the complex plane:

K. Yamanoi, *Zeros of higher derivatives of meromorphic functions in the complex plane*,
Proc. London Math. Soc. (3) 106 (2013), 703–780, Theorem 1.1.
-/

namespace LeanEval.Analysis.YamanoiHigherDerivZeros

open Filter MeasureTheory Real Set Topology ValueDistribution
open scoped ENNReal Finset

/-- A function `f : ℂ → ℂ` is transcendental meromorphic if it is meromorphic on `ℂ`,
its Nevanlinna characteristic `T(r, f)` is eventually positive, and
`log r / T(r, f) → 0` as `r → +∞`. -/
def IsTranscendental (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ (∀ᶠ r in atTop, 0 < characteristic f ⊤ r) ∧
    Tendsto (fun r : ℝ ↦ log r / characteristic f ⊤ r) atTop (𝓝 0)

/-- Logarithmic outer measure `∫⁻ t in E ∩ [1, ∞), t⁻¹ dt` of `E : Set ℝ`. -/
noncomputable def logMeasure (E : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in E ∩ Ici (1 : ℝ), ENNReal.ofReal t⁻¹

/-- A set `E ⊆ ℝ` has zero logarithmic density if
`(logMeasure (E ∩ [1, R])).toReal / log R → 0` as `R → +∞`. -/
def HasZeroLogDensity (E : Set ℝ) : Prop :=
  Tendsto (fun R : ℝ ↦ (logMeasure (E ∩ Icc (1 : ℝ) R)).toReal / log R) atTop (𝓝 0)

/-- **Yamanoi's Theorem on Zeros of Higher Derivatives** (K. Yamanoi, *Zeros of higher
derivatives of meromorphic functions in the complex plane*, Proc. London Math. Soc. (3) 106
(2013), 703–780, Theorem 1.1): for every transcendental meromorphic function `f : ℂ → ℂ`,
integer `k ≥ 1`, real `ε > 0`, and finite set `A : Finset ℂ`, there exists an exceptional
set `E ⊆ (e, ∞)` of zero logarithmic density such that for all `r > e` outside `E`,
`k * N̄(r, f) + ∑ a ∈ A, (N(r, 1/(f - a)) - N̄(r, 1/(f - a))) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)`. -/
@[eval_problem]
theorem yamanoi_higher_deriv_zeros
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (A : Finset ℂ) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (k : ℝ) * truncatedLogCounting f ⊤ r +
          ∑ a ∈ A, (logCounting f a r - truncatedLogCounting f a r) ≤
        logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r := by
  sorry

end LeanEval.Analysis.YamanoiHigherDerivZeros
