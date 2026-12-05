import Mathlib
import EvalTools.Markers

namespace LeanEval.Analysis.DoreMalevaUniversalDifferentiability

/-!
# The Doré–Maleva compact Lebesgue-null universal differentiability theorem

Michael Doré and Olga Maleva proved that for every integer `d ≥ 2`, Euclidean space `ℝ^d`
contains a compact subset of `d`-dimensional Lebesgue measure zero that is a *universal
differentiability set*, meaning every globally Lipschitz function `f : ℝ^d → ℝ` is Fréchet
differentiable at some point of the set.

This strengthens David Preiss's 1990 construction of a Lebesgue-null `G_δ` universal
differentiability set in `ℝ^2` by achieving compactness in all dimensions `d ≥ 2`.
In contrast, for `d = 1` every Lebesgue-null subset of `ℝ` fails to be a universal
differentiability set.
-/

open MeasureTheory
open scoped NNReal

/-- A subset `S` of a real normed vector space `E` is a *universal differentiability set* if every
globally Lipschitz function `f : E → ℝ` is Fréchet differentiable at some point `x ∈ S`. -/
def IsUniversalDiffSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : Prop :=
  ∀ f : E → ℝ, (∃ K : ℝ≥0, LipschitzWith K f) → ∃ x ∈ S, DifferentiableAt ℝ f x

/-- **Doré–Maleva compact Lebesgue-null universal differentiability theorem**
(Doré and Maleva, *Math. Ann.* 351 (2011), 633–663): for every integer `d ≥ 2`, Euclidean space
`ℝ^d` (`EuclideanSpace ℝ (Fin d)`) contains a compact subset `C` of `d`-dimensional Lebesgue
measure zero (`volume C = 0`) that is a universal differentiability set (`IsUniversalDiffSet C`),
i.e., every globally Lipschitz function `f : EuclideanSpace ℝ (Fin d) → ℝ` is Fréchet
differentiable at some point of `C`. -/
@[eval_problem]
theorem dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact C ∧ volume C = 0 ∧ IsUniversalDiffSet C := by
  sorry

end LeanEval.Analysis.DoreMalevaUniversalDifferentiability
