import EvalTools.Markers
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.QExpansion

namespace LeanEval.NumberTheory.WeightTwoHolomorphicProjection

/-!
# Weight-Two Holomorphic Projection Theorem

This module states the scalar-valued weight-`2` holomorphic projection theorem of Sturm (1980),
Gross–Zagier (1986), and Imamoğlu–Raum–Richter (2014) on the upper half-plane `ℍ`.

Given a finite-index subgroup `Γ ≤ SL(2, ℤ)`, a period `N > 0` with `T^N ∈ Γ`, and a continuous
weight-`2` `Γ`-invariant function `f : ℍ → ℂ` of moderate growth at all cusps (approaching a
constant at rate `O((Im τ)^(-α))` for some `α > 0` at every cusp, with positive-index horizontal
Fourier coefficients `O(y^(ε - 1))` as `y → 0⁺`), the Mellin-regularized weight-`2` holomorphic
projection `holomorphicProjection 2 N f` decomposes as `g + c • EisensteinSeries.E2` for a
holomorphic modular form `g : ModularForm (Γ.map (mapGL ℝ)) 2` and a scalar `c : ℂ`. Moreover,
its `q`-expansion coefficients match `holProjConstTerm N f` and `holProjCoeff 2 N f n`, and the
non-holomorphic completion `g + c • E2Star` intertwines holomorphic projection with every
`SL(2, ℤ)` slash preserving moderate growth.

## Main definitions

* `fourierCoeffAtHeight`: the `n`-th horizontal Fourier coefficient `c(f; n / N; y)` at height
  `y > 0` and period `N > 0`.
* `holProjCoeff`: the `n`-th Mellin-regularized Fourier coefficient `c(π_k^hol(f); n / N)`.
* `holProjConstTerm`: the constant term `lim_{y → ∞} c(f; 0; y)` of the holomorphic projection.
* `holomorphicProjection`: the scalar-valued weight-`k`, period-`N` holomorphic projection operator.
* `HasModerateWeightTwoGrowth`: the moderate-growth predicate for weight-`2` holomorphic
  projection.
* `E2Star`: Ramanujan's completed non-holomorphic weight-`2` Eisenstein series
  `E₂*(τ) = E₂(τ) - 3 / (π Im τ)`.

## Main results

* `holomorphicProjection_weightTwo_mem_quasiModular`: the weight-`2` holomorphic projection
  theorem.

## References

* J. Sturm, *Projections of $C^\infty$ automorphic forms*, Bull. Amer. Math. Soc. (N.S.) **2**
  (1980), no. 3, 435–439, doi:10.1090/S0273-0979-1980-14757-6.
* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math.
  **84** (1986), no. 2, 225–320, doi:10.1007/BF01388809.
* Ö. Imamoğlu, M. Raum, and O. K. Richter, *Holomorphic projections and Ramanujan's mock theta
  functions*, Proc. Natl. Acad. Sci. USA **111** (2014), no. 11, 3961–3967,
  doi:10.1073/pnas.1311621111.
-/

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Topology

/-- The `n`-th Fourier coefficient `c(f; n / N; y)` of `f : ℍ → ℂ` at height `y > 0` and period
`N > 0`: `N⁻¹ ∫_{0}^{N} f(x + i y) exp(-2 π i n (x + i y) / N) dx`, and `0` otherwise. -/
noncomputable def fourierCoeffAtHeight (N : ℕ) (f : ℍ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  if 0 < y ∧ N ≠ 0 then
    ((N : ℂ))⁻¹ * ∫ x in (0 : ℝ)..(N : ℝ),
      f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))
  else 0

/-- The `n`-th Mellin-regularized Fourier coefficient `c(π_k^hol(f); n / N)` for weight `k ≥ 2`,
period `N ≥ 1`, and index `n ≥ 1`, extended by `0` outside that range. -/
noncomputable def holProjCoeff (k N : ℕ) (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  if N = 0 ∨ n = 0 ∨ k < 2 then 0
  else
    (((4 * π * (n : ℝ) / (N : ℝ)) ^ (k - 1) / Real.Gamma ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
          fourierCoeffAtHeight N f (n : ℤ) y *
            cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))

/-- The constant term `c̃(f; 0) = lim_{y → ∞} c(f; 0; y)` of the holomorphic projection. -/
noncomputable def holProjConstTerm (N : ℕ) (f : ℍ → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun y : ℝ ↦ fourierCoeffAtHeight N f 0 y)

/-- The scalar-valued weight-`k`, period-`N` holomorphic projection operator
`π_k^hol(f)(τ) = c̃(f; 0) + ∑_{n ≥ 1} c(π_k^hol(f); n / N) exp(2 π i n τ / N)`. -/
noncomputable def holomorphicProjection (k N : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  holProjConstTerm N f +
    ∑' n : ℕ, if n = 0 then 0 else
      holProjCoeff k N f n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ))

/-- Moderate growth condition for weight-`2` holomorphic projection of a continuous `Γ`-invariant
function `f : ℍ → ℂ` of period `N` (`T^N ∈ Γ`): uniform `O((Im τ)^(-α))` approach to constants
at all cusps and `O(y^(ε - 1))` bounds on positive Fourier coefficients as `y → 0⁺`. -/
def HasModerateWeightTwoGrowth (Γ : Subgroup SL(2, ℤ)) (N : ℕ) (f : ℍ → ℂ) : Prop :=
  0 < N ∧ (ModularGroup.T ^ N ∈ Γ) ∧ Continuous f ∧ (∀ γ ∈ Γ, f ∣[(2 : ℤ)] γ = f) ∧
    (∃ α : ℝ, 0 < α ∧ ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦ (f ∣[(2 : ℤ)] γ) τ - c₀) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α))) ∧
    (∀ n : ℕ, 0 < n → ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ ↦ fourierCoeffAtHeight N f (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun y : ℝ ↦ y ^ (ε - 1)))

/-- Ramanujan's non-holomorphic completed weight-`2` Eisenstein series
`E₂*(τ) = E₂(τ) - 3 / (π Im τ)`. -/
noncomputable def E2Star (τ : ℍ) : ℂ :=
  EisensteinSeries.E2 τ - (3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹

/-- **Weight-`2` holomorphic projection theorem** (Sturm 1980; Gross–Zagier 1986;
Imamoğlu–Raum–Richter 2014): if `Γ ≤ SL(2, ℤ)` has finite index and `f : ℍ → ℂ` satisfies
`HasModerateWeightTwoGrowth Γ N f`, then `holomorphicProjection 2 N f` decomposes as
`g + c • EisensteinSeries.E2` for `g : ModularForm (Γ.map (mapGL ℝ)) 2` and `c : ℂ`, its
`q`-expansion coefficients match `holProjConstTerm N f` and `holProjCoeff 2 N f n`, and the
completion `g + c • E2Star` intertwines holomorphic projection with every `SL(2, ℤ)` slash. -/
@[eval_problem]
theorem holomorphicProjection_weightTwo_mem_quasiModular
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {N : ℕ} {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) :
    ∃ (g : ModularForm (Γ.map (mapGL ℝ)) 2) (c : ℂ),
      holomorphicProjection 2 N f = (g : ℍ → ℂ) + c • EisensteinSeries.E2 ∧
      (UpperHalfPlane.qExpansion (N : ℝ) (holomorphicProjection 2 N f)).coeff 0 =
        holProjConstTerm N f ∧
      (∀ n : ℕ, 0 < n →
        (UpperHalfPlane.qExpansion (N : ℝ) (holomorphicProjection 2 N f)).coeff n =
          holProjCoeff 2 N f n) ∧
      (∀ (γ : SL(2, ℤ)) {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex] {N' : ℕ},
        HasModerateWeightTwoGrowth Γ' N' (f ∣[(2 : ℤ)] γ) →
        ∃ (g' : ModularForm (Γ'.map (mapGL ℝ)) 2) (c' : ℂ),
          holomorphicProjection 2 N' (f ∣[(2 : ℤ)] γ) = (g' : ℍ → ℂ) + c' • EisensteinSeries.E2 ∧
          (((g : ℍ → ℂ) + c • E2Star) ∣[(2 : ℤ)] γ) = (g' : ℍ → ℂ) + c' • E2Star) := by
  sorry

end LeanEval.NumberTheory.WeightTwoHolomorphicProjection
