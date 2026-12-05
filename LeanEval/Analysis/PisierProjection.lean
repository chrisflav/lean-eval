import Mathlib
import EvalTools.Markers

namespace LeanEval.Analysis.PisierProjection

/-!
# Pisier's square-root projection lower bound

Gilles Pisier (1983, *Acta Math.* **151**, 181–208; monograph exposition in CBMS Regional Conference
Series in Mathematics **60**, 1986, Ch. 10) constructed an infinite-dimensional separable real
Banach space `X` (providing counterexamples to Grothendieck's conjecture on injective and projective
tensor products) in which every finite-rank continuous linear projection has operator norm bounded
below by a uniform positive multiple of the square root of its rank: there exists `δ > 0` such that
every continuous idempotent linear map `P : X →L[ℝ] X` with finite-dimensional range satisfies
`δ * √(Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) ≤ ‖P‖`.

Up to the constant `δ`, this lower bound matches the universal upper bound of the Kadec–Snobar
theorem (1971), which guarantees that every `n`-dimensional subspace of any normed space over `ℝ` or
`ℂ` is the range of a continuous linear projection of operator norm at most `√n`.

The statement requires no custom definitions beyond Mathlib.
-/

/-- **Pisier's square-root projection lower bound theorem (1983, 1986).**
There exist an infinite-dimensional separable real Banach space `X` and a constant `δ > 0` such
that every continuous idempotent linear projection `P : X →L[ℝ] X` with finite-dimensional range
satisfies `δ * √(Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) ≤ ‖P‖`. -/
@[eval_problem]
theorem pisier_projection_lower_bound :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ P : X →L[ℝ] X, IsIdempotentElem P →
            FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) →
            δ * Real.sqrt (Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) ≤ ‖P‖ := by
  sorry

end LeanEval.Analysis.PisierProjection
