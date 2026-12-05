/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.BoundedVariation.Perimeter
import EvalTools.Markers

/-!
# Smooth Regularity of Three-Dimensional Liquid-Drop Minimizers

This file states the smooth boundary regularity theorem for global minimizers of Gamow's
three-dimensional liquid-drop variational functional on `EuclideanSpace ℝ (Fin 3)`:

`E(Ω) = P(Ω) + (1 / 2) ∬_{Ω × Ω} ‖x - y‖⁻¹ dx dy`,

where `P(Ω) = TauCeti.perimeter volume ⊤ Ω` is De Giorgi's distributional perimeter and the nonlocal
repulsive term is the three-dimensional Coulomb self-energy.

Every Borel-measurable global minimizer `Ω ⊆ ℝ³` at prescribed positive volume `V > 0` admits a
Lebesgue-a.e. equivalent nonempty compact smooth-boundary representative `Ω_reg` (whose interior is
a bounded open set with local `C^∞` defining functions of nonvanishing gradient along its boundary,
and which equals the closure of its interior). In the general Riesz setting on `ℝᴺ`,
Bonacini–Cristoferi (2014, Theorem 2.7) proves boundedness, empty singular set for `N < 8`, and
`C^{3,β}` boundary regularity; in the three-dimensional Coulomb case (`N = 3`, Newtonian potential
`-Δ v_Ω = 4π χ_Ω`), elliptic Schauder bootstrapping of the Euler–Lagrange equation
`H_{∂Ω} + v_Ω = λ` lifts the boundary regularity to `C^∞`.

## References

* H. Knüpfer and C. B. Muratov, *On an isoperimetric problem with a competing nonlocal term II:
  The general case*, Comm. Pure Appl. Math. **67** (2014), no. 12, 1974–1994,
  DOI `10.1002/cpa.21479`.
* M. Bonacini and R. Cristoferi, *Local and global minimality results for a nonlocal isoperimetric
  problem on ℝᴺ*, SIAM J. Math. Anal. **46** (2014), no. 4, 2310–2349, Theorem 2.7 (establishing
  boundedness and `C^{3,β}` regularity for general Riesz kernels, bootstrapped to `C^∞` in the
  three-dimensional Coulomb case), DOI `10.1137/130929898`.
-/

namespace LeanEval.Analysis.BonaciniCristoferiLiquidDropRegularity

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- Mutual Coulomb interaction `∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹` between subsets
`s, t ⊆ EuclideanSpace ℝ (Fin 3)` with respect to three-dimensional Lebesgue measure `volume`. -/
noncomputable def coulombInteraction (s t : Set (EuclideanSpace ℝ (Fin 3))) : ℝ≥0∞ :=
  ∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹

/-- Coulomb self-energy `(1 / 2) * coulombInteraction s s` of a subset
`s ⊆ EuclideanSpace ℝ (Fin 3)` in `[0, ∞]`. -/
noncomputable def coulombEnergy (s : Set (EuclideanSpace ℝ (Fin 3))) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * coulombInteraction s s

/-- Gamow's three-dimensional liquid-drop energy `P(s) + D(s)` in `[0, ∞]`, combining De Giorgi's
distributional perimeter `TauCeti.perimeter volume ⊤ s` with the repulsive Coulomb self-energy
`coulombEnergy s`. -/
noncomputable def liquidDropEnergy (s : Set (EuclideanSpace ℝ (Fin 3))) : ℝ≥0∞ :=
  TauCeti.perimeter volume ⊤ s + coulombEnergy s

/-- `Ω ⊆ ℝ³` is a global minimizer of Gamow's three-dimensional liquid-drop functional at volume
`V` if `Ω` is Borel measurable with `volume Ω = ENNReal.ofReal V` and minimizes `liquidDropEnergy`
among all Borel-measurable subsets of `ℝ³` of volume `ENNReal.ofReal V`. -/
def IsLiquidDropMinimizer (V : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  MeasurableSet Ω ∧ volume Ω = ENNReal.ofReal V ∧
    ∀ Ω' : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet Ω' → volume Ω' = ENNReal.ofReal V →
      liquidDropEnergy Ω ≤ liquidDropEnergy Ω'

/-- An open subset `U ⊆ ℝ³` is a smooth bounded domain if it is open, bounded, and every frontier
point `x₀ ∈ frontier U` admits an open neighborhood `W` and a smooth defining function
`φ : EuclideanSpace ℝ (Fin 3) → ℝ` with `φ x₀ = 0`, `gradient φ x₀ ≠ 0`, and
`W ∩ U = W ∩ {x | φ x < 0}`. -/
def IsSmoothBoundedDomain (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
    ∀ x₀ ∈ frontier U,
      ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (φ : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsOpen W ∧ x₀ ∈ W ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ W ∩ U = W ∩ {x | φ x < 0}

/-- A subset `Ω ⊆ ℝ³` is a compact smooth-boundary domain if its interior is a smooth bounded open
domain and `Ω` coincides with the closure of its interior. -/
def IsCompactSmoothDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsSmoothBoundedDomain (interior Ω) ∧ closure (interior Ω) = Ω

/-- **Smooth Regularity of Three-Dimensional Liquid-Drop Minimizers** (Knüpfer–Muratov 2014,
*Comm. Pure Appl. Math.* **67**(12), 1974–1994; Bonacini–Cristoferi 2014,
*SIAM J. Math. Anal.* **46**(4), 2310–2349, Theorem 2.7 for boundedness and `C^{3,β}` regularity
together with elliptic Schauder bootstrapping of `H_{∂Ω} + v_Ω = λ` in the 3D Coulomb case):
every global minimizer `Ω ⊆ ℝ³` of Gamow's liquid-drop functional at positive volume `V > 0` admits
a Lebesgue-a.e. equivalent nonempty compact smooth-boundary representative `Ω_reg`, which is itself
a minimizer with the same De Giorgi perimeter and Coulomb self-energy. -/
@[eval_problem]
theorem bonacini_cristoferi_liquid_drop_smooth_regularity
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : 0 < V) (hΩ : IsLiquidDropMinimizer V Ω) :
    ∃ Ω_reg : Set (EuclideanSpace ℝ (Fin 3)),
      Ω_reg.Nonempty ∧ IsCompactSmoothDomain Ω_reg ∧ Ω =ᵐ[volume] Ω_reg ∧
        IsLiquidDropMinimizer V Ω_reg ∧
        TauCeti.perimeter volume ⊤ Ω_reg = TauCeti.perimeter volume ⊤ Ω ∧
        coulombEnergy Ω_reg = coulombEnergy Ω := by
  sorry

end LeanEval.Analysis.BonaciniCristoferiLiquidDropRegularity
