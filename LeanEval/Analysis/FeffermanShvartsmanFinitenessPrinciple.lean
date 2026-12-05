import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import EvalTools.Markers

/-!
# Fefferman–Shvartsman Finiteness Principle for Lipschitz Selections

This file formalizes the sharp Finiteness Principle for Lipschitz selections of low-dimensional
compact convex set-valued mappings due to Charles Fefferman and Pavel Shvartsman,
*Sharp Finiteness Principles for Lipschitz Selections*, Geom. Funct. Anal. **28** (2018), no. 6,
1641–1705 (DOI: `10.1007/s00039-018-0467-6`).

For a real Banach space `X` and an integer `m ≥ 1`, let `compactConvexDimLe m X` (`𝓚_m(X)`) be the
family of all nonempty compact convex subsets `K ⊆ X` whose affine hull has real vector-space
dimension (`Module.rank`) at most `m`, and define the sharp finiteness number
`finitenessNumber m X = 2 ^ min (m + 1) (dim_ℝ X)` (using `Cardinal.toNat` of
`min ((m + 1 : ℕ) : Cardinal) (Module.rank ℝ X)`, which is always finite and avoids the
infinite-dimensional `Module.finrank = 0` convention). The theorem asserts that there exists a
positive constant `γ : ℝ≥0`, depending only on `m`, such that for every extended pseudometric
space `M`, every real Banach space `X`, and every set-valued map `F : M → Set X` taking values in
`compactConvexDimLe m X`, if every finite subset `S ⊆ M` of cardinality at most
`finitenessNumber m X` admits a `1`-Lipschitz selection of `F|_S`, then `F` admits a global
`γ`-Lipschitz selection.
-/

namespace LeanEval.Analysis.FeffermanShvartsmanFinitenessPrinciple

open scoped NNReal

universe u v

/-- The family `𝓚_m(X)` of all nonempty compact convex subsets `K ⊆ X` whose affine hull has
real vector-space dimension (`Module.rank`) at most `m`. -/
def compactConvexDimLe (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (Set X) :=
  {K | K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    Module.rank ℝ (affineSpan ℝ K).direction ≤ (m : Cardinal)}

/-- The finiteness exponent `ℓ(m, X) = min (m + 1) (dim_ℝ X)` governing the Fefferman–Shvartsman
finiteness principle for `𝓚_m(X)`. -/
noncomputable def finitenessExponent (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℕ :=
  Cardinal.toNat (min ((m + 1 : ℕ) : Cardinal) (Module.rank ℝ X))

/-- The sharp finiteness number `N(m, X) = 2 ^ ℓ(m, X)` for `𝓚_m(X)`. -/
noncomputable def finitenessNumber (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℕ :=
  2 ^ finitenessExponent m X

/-- A map `f : M → X` is a `lam`-Lipschitz selection of a set-valued map `F : M → Set X` if
`f x ∈ F x` for all `x` and `LipschitzWith lam f`. -/
def IsLipschitzSelection {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (F : M → Set X) (lam : ℝ≥0) (f : M → X) : Prop :=
  (∀ x, f x ∈ F x) ∧ LipschitzWith lam f

/-- `HasLipschitzSelection F lam` asserts the existence of a global `lam`-Lipschitz selection of
`F : M → Set X`. -/
def HasLipschitzSelection {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (F : M → Set X) (lam : ℝ≥0) : Prop :=
  ∃ f : M → X, IsLipschitzSelection F lam f

/-- `HasFinsetLipschitzSelection F N lam` asserts that every finite subset `S : Finset M` of
cardinality at most `N` admits a `lam`-Lipschitz selection of `F|_S`. -/
def HasFinsetLipschitzSelection {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (F : M → Set X) (N : ℕ) (lam : ℝ≥0) : Prop :=
  ∀ S : Finset M, S.card ≤ N → ∃ f : S → X, (∀ x : S, f x ∈ F x.1) ∧ LipschitzWith lam f

/-- **Fefferman–Shvartsman Finiteness Principle for Lipschitz Selections (2018).**
For every integer `m ≥ 1`, there exists a positive constant `γ : ℝ≥0` depending only on `m` such
that for every extended pseudometric space `M`, every real Banach space `X`, and every set-valued
mapping `F : M → Set X` taking values in `compactConvexDimLe m X`, if every finite subset of `M`
of cardinality at most `finitenessNumber m X` admits a `1`-Lipschitz selection of `F`, then `F`
admits a global `γ`-Lipschitz selection.

Reference: C. Fefferman and P. Shvartsman, *Sharp Finiteness Principles for Lipschitz Selections*,
Geom. Funct. Anal. 28 (2018), no. 6, 1641–1705, DOI: `10.1007/s00039-018-0467-6`. -/
@[eval_problem]
theorem fefferman_shvartsman_finiteness_principle (m : ℕ) (hm : 1 ≤ m) :
    ∃ γ : ℝ≥0, 0 < γ ∧
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (F : M → Set X),
        (∀ x, F x ∈ compactConvexDimLe m X) →
          HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
            HasLipschitzSelection F γ := by
  sorry

end LeanEval.Analysis.FeffermanShvartsmanFinitenessPrinciple
