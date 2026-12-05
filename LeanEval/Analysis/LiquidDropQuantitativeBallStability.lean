/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Perimeter
import EvalTools.Markers

/-!
# Uniform Quantitative Ball Stability for the 3D Liquid-Drop Functional

This file states the uniform quantitative stability of Euclidean balls in `ℝ³` for Gamow's
liquid-drop energy

`E(Ω) = P(Ω) + (1 / 2) ∬_{Ω × Ω} ‖x - y‖⁻¹ dx dy`

under small isoperimetric deficit, uniformly across all volumes `V ∈ (0, Vmax]` strictly below the
Rayleigh–Bohr–Wheeler quadrupolar instability threshold `V_c = 10` (where the fissility parameter
`D(B_V) / (2 P(B_V)) = V / 10` reaches `1`).

## Main result

* `uniform_quantitative_ball_stability_of_small_isoperimetric_deficit`: for every `0 < Vmax < 10`,
  there exist `ε > 0` and `c > 0` such that for every `V ∈ (0, Vmax]` and every Borel measurable
  set `Ω ⊆ ℝ³` of volume `V` with `P(Ω) < (1 + ε) P(B_V)`, there exists a center `x ∈ ℝ³` such that
  `E(B_V) + c * V ^ (2 / 3) * (|Ω ∆ B(x, R_V)| / V) ^ 2 ≤ E(Ω)`.

## References

* M. Bonacini and R. Cristoferi, *Local and global minimality results for a nonlocal isoperimetric
  problem on ℝᴺ*, SIAM J. Math. Anal. **46** (2014), no. 4, 2310–2349, Theorems 2.8 and 2.9,
  DOI `10.1137/130929898`.
* A. Figalli, N. Fusco, F. Maggi, V. Millot, and M. Morini, *Isoperimetry and stability properties
  of balls with respect to nonlocal energies*, Comm. Math. Phys. **336** (2015), no. 1, 441–507,
  Theorem 1.5 (nonlocal `s`-perimeter analogue), DOI `10.1007/s00220-014-2244-1`.
* N. Fusco, F. Maggi, and A. Pratelli, *The sharp quantitative isoperimetric inequality*, Ann. of
  Math. (2) **168** (2008), no. 3, 941–980, Theorem 1.1, DOI `10.4007/annals.2008.168.941`.
* A. Figalli, F. Maggi, and A. Pratelli, *A mass transportation approach to quantitative
  isoperimetric inequalities*, Invent. Math. **182** (2010), no. 1, 167–211, Theorem 1.1,
  DOI `10.1007/s00222-010-0261-z`.
-/

namespace LeanEval.Analysis.LiquidDropQuantitativeBallStability

open MeasureTheory Metric Set
open scoped ENNReal symmDiff

/-- Mutual Coulomb interaction `∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹` between `s, t ⊆ E` with
respect to ambient `volume`. -/
noncomputable def coulombInteraction {E : Type*} [SeminormedAddCommGroup E] [MeasureSpace E]
    (s t : Set E) : ℝ≥0∞ :=
  ∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹

/-- Coulomb self-energy `(1 / 2) * coulombInteraction s s` of `s ⊆ E` with respect to `volume`. -/
noncomputable def coulombEnergy {E : Type*} [SeminormedAddCommGroup E] [MeasureSpace E]
    (s : Set E) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * coulombInteraction s s

/-- Gamow liquid-drop energy `TauCeti.perimeter volume ⊤ s + coulombEnergy s` in `[0, ∞]`. -/
noncomputable def liquidDropEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (s : Set E) : ℝ≥0∞ :=
  TauCeti.perimeter volume ⊤ s + coulombEnergy s

/-- Radius `(3 * max m 0 / (4 * π)) ^ (1 / 3)` of an open ball of volume `max m 0` in `ℝ³`. -/
noncomputable def ballRadiusOfVolume (m : ℝ) : ℝ :=
  (3 * max m 0 / (4 * Real.pi)) ^ (1 / 3 : ℝ)

/-- Perimeter `(36 * π) ^ (1 / 3) * max m 0 ^ (2 / 3)` of a ball of volume `max m 0` in `ℝ³`. -/
noncomputable def ballPerimeterOfVolume (m : ℝ) : ℝ :=
  (36 * Real.pi) ^ (1 / 3 : ℝ) * max m 0 ^ (2 / 3 : ℝ)

/-- Coulomb self-energy `(1 / 5) * (36 * π) ^ (1 / 3) * max m 0 ^ (5 / 3)` of a ball of volume
`max m 0` in `ℝ³`. -/
noncomputable def ballCoulombOfVolume (m : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (36 * Real.pi) ^ (1 / 3 : ℝ) * max m 0 ^ (5 / 3 : ℝ)

/-- Gamow liquid-drop energy `ballPerimeterOfVolume m + ballCoulombOfVolume m` of a ball of volume
`max m 0` in `ℝ³`. -/
noncomputable def ballLiquidDropOfVolume (m : ℝ) : ℝ :=
  ballPerimeterOfVolume m + ballCoulombOfVolume m

/-- **Uniform Quantitative Ball Stability Under Small Isoperimetric Deficit Below the
Rayleigh–Bohr–Wheeler Threshold** (Bonacini and Cristoferi 2014, Theorems 2.8 and 2.9; cf. also
Figalli, Fusco, Maggi, Millot, and Morini 2015, Theorem 1.5 for fractional `s`-perimeters; combined
with the sharp quantitative isoperimetric inequality of Fusco, Maggi, and Pratelli 2008,
Theorem 1.1, and Figalli, Maggi, and Pratelli 2010, Theorem 1.1):

For every `0 < Vmax < 10` (strictly below the `ℓ = 2` quadrupolar instability threshold `V_c = 10`,
where the Bohr–Wheeler fissility `D(B_V) / (2 P(B_V)) = V / 10` equals `1`), there exist `ε > 0`
and `c > 0` such that for every volume `V ∈ (0, Vmax]` and every Borel set `Ω ⊆ ℝ³` of volume `V`
whose perimeter satisfies `P(Ω) < (1 + ε) P(B_V)`, there exists a center `x ∈ ℝ³` such that
`E(Ω) ≥ E(B_V) + c * V ^ (2 / 3) * (|Ω ∆ B(x, R_V)| / V) ^ 2`. -/
@[eval_problem]
theorem uniform_quantitative_ball_stability_of_small_isoperimetric_deficit
    {Vmax : ℝ} (hVmax₀ : 0 < Vmax) (hVmax : Vmax < 10) :
    ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ ⦃V : ℝ⦄, 0 < V → V ≤ Vmax →
        ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄,
          MeasurableSet Ω → volume Ω = ENNReal.ofReal V →
          TauCeti.perimeter volume ⊤ Ω < ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) →
          ∃ x : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballLiquidDropOfVolume V +
              c * V ^ (2 / 3 : ℝ) *
                (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2) ≤
              liquidDropEnergy Ω := by
  sorry

end LeanEval.Analysis.LiquidDropQuantitativeBallStability
