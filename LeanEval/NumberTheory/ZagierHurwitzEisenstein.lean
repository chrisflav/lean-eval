import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.NumberTheory.HurwitzClassNumber
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Multiplier
import EvalTools.Markers

namespace LeanEval.NumberTheory.ZagierHurwitzEisenstein

/-!
# Zagier's Non-Holomorphic Weight-3/2 Eisenstein Series

This module formalizes Zagier's theorem (Zagier 1975; Hirzebruch–Zagier 1976) that the generating
series of Hurwitz class numbers `∑' D : ℕ, H(D) q^D` (with `H(0) = -1/12`) becomes a
non-holomorphic modular form of weight `3/2` for `Γ₀(4)` upon adding an explicit non-holomorphic
completion involving the upper incomplete Gamma function `Γ(-1/2, 4π m² Im τ)`.

## Main definitions

* `zagierHolPart`: the holomorphic class-number generating series `∑' D : ℕ, H(D) e^{2π i D τ}`,
  using `TauCeti.hurwitzClassNumber`.
* `zagierNonholPart`: the non-holomorphic completion
  `(1 / (8π)) (Im τ)^{-1/2} + (1 / (4√π)) ∑_{m ≥ 1} m Γ(-1/2, 4π m² Im τ) e^{-2π i m² τ}`,
  using `Complex.upperIncompleteGamma`.
* `zagierEisensteinSeries`: Zagier's non-holomorphic weight-`3/2` Eisenstein series
  `zagierHolPart + zagierNonholPart`.
* `halfWeightSLSlash`: the half-integral weight slash operator
  `(f |_{k/2} γ)(τ) = (c τ + d)^{-k/2} f(γ • τ)` for `γ ∈ SL₂(ℤ)`.

## Main results

* `zagier_hurwitzEisenstein_modular`: `zagierEisensteinSeries` transforms under `Γ₀(4)` with
  automorphy factor `TauCeti.thetaAutomorphy γ τ ^ 3` (equivalently `ν_θ(γ)^3 (c τ + d)^{3/2}` by
  `TauCeti.thetaAutomorphy_eq_of_mem_Gamma0`), and for every `γ ∈ SL₂(ℤ)` its weight-`3/2` slash
  approaches a constant with error `O((Im τ)^{-1/2})` as `Im τ → ∞`.
-/

open Asymptotics Complex CongruenceSubgroup Real
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

/-- The holomorphic part `∑' D : ℕ, H(D) e^{2π i D τ}` of Zagier's weight-`3/2` Eisenstein series,
where `H(D) = TauCeti.hurwitzClassNumber D` is the Hurwitz class number (`H(0) = -1/12`). -/
noncomputable def zagierHolPart (τ : ℍ) : ℂ :=
  ∑' D : ℕ, (TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * (τ : ℂ))

/-- The non-holomorphic completion of Zagier's weight-`3/2` Eisenstein series,
`(1 / (8π)) (Im τ)^{-1/2} + (1 / (4√π)) ∑_{m ≥ 1} m Γ(-1/2, 4π m² Im τ) e^{-2π i m² τ}`. -/
noncomputable def zagierNonholPart (τ : ℍ) : ℂ :=
  ((1 / (8 * π) : ℝ) : ℂ) * ((τ.im ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
    ((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * ∑' m : ℕ,
      if m = 0 then 0
      else (m : ℂ) *
        Complex.upperIncompleteGamma (-(1 / 2 : ℂ)) ((4 * π * (m : ℝ) ^ 2 * τ.im : ℝ) : ℂ) *
        cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))

/-- Zagier's non-holomorphic weight-`3/2` Hurwitz Eisenstein series
`E_{3/2}(τ) = zagierHolPart τ + zagierNonholPart τ`. -/
noncomputable def zagierEisensteinSeries (τ : ℍ) : ℂ :=
  zagierHolPart τ + zagierNonholPart τ

/-- The half-integral weight slash operator `(f |_{k/2} γ)(τ) = (c τ + d)^{-k/2} f(γ • τ)`
for `k : ℤ` and `γ ∈ SL₂(ℤ)`. -/
noncomputable def halfWeightSLSlash (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ * f (γ • τ)

/-- **Zagier's non-holomorphic weight-3/2 Eisenstein series theorem** (Zagier 1975;
Hirzebruch–Zagier 1976): `zagierEisensteinSeries` transforms under `Γ₀(4)` with weight-`3/2`
theta automorphy factor `TauCeti.thetaAutomorphy γ τ ^ 3`, and at every cusp `γ ∈ SL₂(ℤ)` its
weight-`3/2` slash approaches a constant with error `O((Im τ)^{-1/2})` as `Im τ → ∞`. -/
@[eval_problem]
theorem zagier_hurwitzEisenstein_modular :
    (∀ γ ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      zagierEisensteinSeries (γ • τ) =
        TauCeti.thetaAutomorphy γ τ ^ 3 * zagierEisensteinSeries τ) ∧
    (∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash 3 γ zagierEisensteinSeries τ - c₀)
        =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  sorry

end LeanEval.NumberTheory.ZagierHurwitzEisenstein
