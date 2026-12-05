import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Sobolev.W1p.Basic
import EvalTools.Markers

/-!
# Optimal Lieb–Thirring Constants: Aizenman–Lieb Monotonicity and Laptev–Weidl Sharpness

For a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E ≥ 1`
equipped with its canonical orthonormal-basis Lebesgue measure `volume`, the Schrödinger operator
`-Δ + V` on `L²(E)` satisfies the Lieb–Thirring eigenvalue moment inequalities
`∑ j, (-λ_j) ^ γ ≤ L_{γ, d} * ∫ x, V_-(x) ^ (γ + d / 2)` for every admissible moment exponent `γ`
(`γ ≥ 1 / 2` if `d = 1`, `γ > 0` if `d = 2`, and `γ ≥ 0` if `d ≥ 3`, including the
Cwikel–Lieb–Rozenblum bound-state counting endpoint `γ = 0`).

Let `L_{γ, d}` denote the optimal (least) Lieb–Thirring constant and
`L_{γ, d}^{\mathrm{cl}} = (4π)^{-d/2} Γ(γ + 1) / Γ(γ + d / 2 + 1)` the classical semiclassical
phase-space constant. Then the optimal ratio `R(γ) = L_{γ, d} / L_{γ, d}^{\mathrm{cl}}` satisfies:
1. `R(γ) ≥ 1` for every admissible `γ` (semiclassical Weyl lower bound),
2. `R` is antitone on the admissible exponents (Aizenman–Lieb, 1978), and
3. `R(3 / 2) = 1`, hence `R(γ) = 1` for all `γ ≥ 3 / 2` (Laptev–Weidl, 2000).

The Sobolev space `W^{1,2}(E)`, its `L²` value and weak-gradient projections, and the canonical
inner-product-space Lebesgue measure are reused directly from `TauCeti.Analysis.Sobolev.W1p.Basic`
and Mathlib.
-/

namespace LeanEval.Analysis.LiebThirringOptimalRatio

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

/-- The set of admissible Lieb–Thirring moment exponents in dimension `d`:
`1 / 2 ≤ γ` when `d = 1`, `0 < γ` when `d = 2`, and `0 ≤ γ` when `3 ≤ d`
(including the Cwikel–Lieb–Rozenblum endpoint `γ = 0`). -/
def liebThirringAdmissibleExponents (d : ℕ) : Set ℝ :=
  {γ : ℝ | (d = 1 ∧ 1 / 2 ≤ γ) ∨ (d = 2 ∧ 0 < γ) ∨ (3 ≤ d ∧ 0 ≤ γ)}

/-- The classical semiclassical (Weyl phase-space) Lieb–Thirring constant
`L_{γ, d}^{\mathrm{cl}} = (4π)^{-d/2} Γ(γ + 1) / Γ(γ + d/2 + 1)
  = (2π)^{-d} ∫_{ℝ^d} (1 - |ξ|^2)_+^γ dξ`. -/
noncomputable def liebThirringClassicalConst (γ : ℝ) (d : ℕ) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    (Real.Gamma (γ + 1) / Real.Gamma (γ + (d : ℝ) / 2 + 1))

/-- `L` is a valid Lieb–Thirring constant of moment order `γ` on a finite-dimensional real inner
product space `E` (with canonical orthonormal-basis Lebesgue volume): for every form-integrable
real potential `V : E → ℝ` whose negative part `V_-(x) = max (-V x) 0` lies in `L^{γ + d/2}(E)`
and every finite `L²`-orthonormal family of negative-energy weak eigenfunctions
`u : Fin m → W^{1,2}(E)` of `-Δ + V` with eigenvalues `lam j < 0`,
`∑ j : Fin m, (-lam j) ^ γ ≤ L * ∫ x : E, max (-V x) 0 ^ (γ + d / 2)`. -/
def IsLiebThirringConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (γ L : ℝ) : Prop :=
  ∀ (V : E → ℝ),
    (∀ u w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2,
      Integrable (fun x : E ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) volume) →
    Integrable (fun x : E ↦
      max (-V x) 0 ^ (γ + (Module.finrank ℝ E : ℝ) / 2)) volume →
    ∀ {m : ℕ} (u : Fin m → TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2)
      (lam : Fin m → ℝ),
      Orthonormal ℝ (fun j : Fin m ↦ TauCeti.W1p.value (u j)) →
      (∀ j : Fin m, lam j < 0) →
      (∀ (j : Fin m) (w : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2),
        ⟪TauCeti.W1p.gradient (u j), TauCeti.W1p.gradient w⟫_ℝ +
            ∫ x : E, V x * TauCeti.W1p.value (u j) x * TauCeti.W1p.value w x =
          lam j * ⟪TauCeti.W1p.value (u j), TauCeti.W1p.value w⟫_ℝ) →
      ∑ j : Fin m, (-lam j) ^ γ ≤
        L * ∫ x : E, max (-V x) 0 ^ (γ + (Module.finrank ℝ E : ℝ) / 2)

/-- **Aizenman–Lieb and Laptev–Weidl Optimal Lieb–Thirring Ratio Theorem**:
on any finite-dimensional real inner product Borel space `E` of dimension
`d := Module.finrank ℝ E ≥ 1` equipped with canonical orthonormal-basis Lebesgue volume, there
exists a ratio function `R : ℝ → ℝ` (uniquely determined on admissible exponents as
`L_{γ, d} / L_{γ, d}^{\mathrm{cl}}`) such that:
1. `R (3 / 2) = 1` (Laptev–Weidl sharp semiclassical threshold at `γ = 3 / 2`, which together
   with (2) and (3) forces `R γ = 1` for all `γ ≥ 3 / 2`),
2. `R` is antitone on `liebThirringAdmissibleExponents d` (Aizenman–Lieb monotonicity), and
3. for every admissible exponent `γ ∈ liebThirringAdmissibleExponents d`, `1 ≤ R γ` (semiclassical
   lower bound) and `R γ * liebThirringClassicalConst γ d` is the least valid Lieb–Thirring
   constant of order `γ` on `E` (Lieb–Thirring, Cwikel–Lieb–Rozenblum, and Weidl). -/
@[eval_problem]
theorem lieb_thirring_optimal_ratio
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ R : ℝ → ℝ,
      R (3 / 2) = 1 ∧
      AntitoneOn R (liebThirringAdmissibleExponents (Module.finrank ℝ E)) ∧
      ∀ γ ∈ liebThirringAdmissibleExponents (Module.finrank ℝ E),
        1 ≤ R γ ∧
        IsLeast {L : ℝ | IsLiebThirringConst E γ L}
          (R γ * liebThirringClassicalConst γ (Module.finrank ℝ E)) := by
  sorry

end LeanEval.Analysis.LiebThirringOptimalRatio
