/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.BoundedVariation.Perimeter
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import EvalTools.Markers

/-!
# Alt–Caffarelli Lipschitz Regularity and Finite-Perimeter Free Boundary

This file states the local Lipschitz regularity and finite-perimeter free-boundary theorem of
Alt and Caffarelli (1981) for local minimizers of the one-phase Bernoulli variational functional

`J_Q(u; Ω) = ∫_Ω (‖∇ u(x)‖² + Q² 1_{u > 0}(x)) dx`

on a ball `B_R(0)` in a finite-dimensional real inner product space `E` of dimension `n ≥ 2` with
constant Bernoulli weight `Q > 0`.

For every local minimizer `u` of `J_Q` on `B_R(0)` and every concentric smaller radius `0 < r < R`:
1. `u` is Lipschitz continuous on the closed ball `closedBall 0 r`;
2. the positivity set `{x ∈ B_R(0) | 0 < u x}` has finite Caccioppoli perimeter on `B_r(0)`;
3. the singular free boundary `(∂{u > 0} ∩ B_r(0)) \ ∂*{u > 0}` outside De Giorgi's reduced
   boundary has `(n - 1)`-dimensional Euclidean Hausdorff measure zero.

## References

* H. W. Alt and L. A. Caffarelli, *Existence and regularity for a minimum problem with free
  boundary*, J. Reine Angew. Math. **325** (1981), 105–144, Theorems 3.2 and 4.5,
  DOI `10.1515/crll.1981.325.105`.
-/

namespace LeanEval.Analysis.AltCaffarelliLipschitzPerimeter

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

/-- Alt–Caffarelli one-phase Bernoulli energy
`J_Q(u; Ω) = ∫_Ω (‖∇ u(x)‖² + Q² 1_{u > 0}(x)) dμ(x)` for a Sobolev function
`u ∈ TauCeti.W1p μ Ω 2` on an open domain `Ω : Opens E`. -/
noncomputable def altCaffarelliFunctional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Q : ℝ) (Ω : Opens E)
    (u : TauCeti.W1p μ Ω 2) : ℝ :=
  ∫ x in (Ω : Set E),
    (‖TauCeti.W1p.gradient u x‖ ^ 2 +
      Q ^ 2 * {y : E | 0 < TauCeti.W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ

/-- Local minimizer of the Alt–Caffarelli one-phase functional `J_Q` (`Q > 0`) on an open set
`Ω ⊆ E` of a finite-dimensional real inner product space: `u` is continuous and nonnegative on
`Ω`, harmonic on `{x ∈ Ω | 0 < u x}`, belongs to `W^{1,2}(B_r(x₀))` on every ball
`closedBall x₀ r ⊆ Ω`, and minimizes `J_Q(·; B_r(x₀))` among all a.e.-nonnegative competitors
`v ∈ W^{1,2}(B_r(x₀))` with `v - u ∈ W^{1,2}_0(B_r(x₀))`. -/
structure IsAltCaffarelliMinimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : ℝ) (Ω : Set E) (u : E → ℝ) : Prop where
  weight_pos : 0 < Q
  isOpen_domain : IsOpen Ω
  continuousOn_sol : ContinuousOn u Ω
  nonneg : ∀ x ∈ Ω, 0 ≤ u x
  memW12_ball : ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
    ∃ uW : TauCeti.W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2,
      TauCeti.W1p.value uW =ᵐ[volume.restrict (ball x₀ r)] u
  harmonicOnNhd_pos : HarmonicOnNhd u {x ∈ Ω | 0 < u x}
  minimizes_ball : ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
    ∀ (uW v : TauCeti.W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2),
      TauCeti.W1p.value uW =ᵐ[volume.restrict (ball x₀ r)] u →
      (∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ TauCeti.W1p.value v x) →
      v - uW ∈ TauCeti.w1p0Submodule volume ⟨ball x₀ r, isOpen_ball⟩ 2 →
      altCaffarelliFunctional volume Q ⟨ball x₀ r, isOpen_ball⟩ uW ≤
        altCaffarelliFunctional volume Q ⟨ball x₀ r, isOpen_ball⟩ v

/-- A set `s ⊆ E` has finite Caccioppoli perimeter on an open domain `Ω : Opens E` with respect to
`μ` if `s` is `μ.restrict Ω`-null-measurable and its distributional perimeter
`TauCeti.perimeter μ Ω s` is finite. -/
def HasFinitePerimeterOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Opens E) (s : Set E) : Prop :=
  NullMeasurableSet s (μ.restrict Ω) ∧ TauCeti.perimeter μ Ω s < ∞

/-- **Alt–Caffarelli Lipschitz Regularity and Finite-Perimeter Free Boundary**
(Alt and Caffarelli 1981, *J. Reine Angew. Math.* **325**, 105–144, Theorems 3.2 and 4.5):
every local minimizer `u` of `J_Q` on `B_R(0) ⊆ E` (`dim E ≥ 2`) is Lipschitz on `closedBall 0 r`
(`0 < r < R`), its positivity set `{x ∈ B_R(0) | 0 < u x}` has finite Caccioppoli perimeter on
`B_r(0)`, and the singular set `(∂{u > 0} ∩ B_r(0)) \ ∂*{u > 0}` has `(dim E - 1)`-dimensional
Euclidean Hausdorff measure zero. -/
@[eval_problem]
theorem alt_caffarelli_lipschitz_and_perimeter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ finrank ℝ E) {Q R r : ℝ} (hr : 0 < r) (hrR : r < R) {u : E → ℝ}
    (hu : IsAltCaffarelliMinimizer Q (ball 0 R) u) :
    (∃ K : ℝ≥0, LipschitzOnWith K u (closedBall 0 r)) ∧
      HasFinitePerimeterOn volume ⟨ball 0 r, isOpen_ball⟩
        {x ∈ ball (0 : E) R | 0 < u x} ∧
      μHE[finrank ℝ E - 1]
        ((frontier {x ∈ ball (0 : E) R | 0 < u x} ∩ ball 0 r) \
          TauCeti.reducedBoundary volume ⟨ball 0 r, isOpen_ball⟩
            {x ∈ ball (0 : E) R | 0 < u x}) = 0 := by
  sorry

end LeanEval.Analysis.AltCaffarelliLipschitzPerimeter
