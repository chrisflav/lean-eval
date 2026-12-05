/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import EvalTools.Markers

/-!
# Alt–Caffarelli Flatness-Implies-`C^{1,α}` Reduced Free-Boundary Regularity Theorem

This file states the Alt–Caffarelli free-boundary regularity theorem for local minimizers of the
one-phase Bernoulli variational functional

`J_Q(u; Ω) = ∫_Ω (‖∇u(x)‖² + Q² 1_{u > 0}(x)) dx`

with constant positive weight `Q > 0` on a ball `B_R(0)` in a finite-dimensional real inner
product space `E` of dimension at least `2`.

At every point `x₀` of De Giorgi's reduced boundary `∂*{u > 0} ∩ B_r(0)` (`0 < r < R`), the
interior gradient norm `‖∇u(x)‖` converges to `Q` as `x → x₀` within `{u > 0}`, and in a
sufficiently small ball `B_ρ(x₀) ⊆ B_r(0)` the positivity set `{u > 0}` is the strict epigraph
of a `C^{1,α}` function `g` vanishing to first order at the origin over the tangent hyperplane
orthogonal to a unit normal `ν`.

## References

* H. W. Alt and L. A. Caffarelli, *Existence and regularity for a minimum problem with free
  boundary*, J. Reine Angew. Math. **325** (1981), 105–144, Theorems 4.8 and 8.1,
  DOI `10.1515/crll.1981.325.105`.
-/

namespace LeanEval.Analysis.AltCaffarelliFlatFreeBoundary

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Gradient NNReal RealInnerProductSpace Topology

/-- Alt–Caffarelli one-phase Bernoulli energy
`J_Q(u; Ω) = ∫_Ω (‖∇u(x)‖² + Q² 1_{u > 0}(x)) dμ(x)` for a Sobolev function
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

/-- **Alt–Caffarelli Flatness-Implies-`C^{1,α}` Reduced Free-Boundary Theorem**
(Alt and Caffarelli 1981, *J. Reine Angew. Math.* **325**, 105–144, Theorems 4.8 and 8.1):
at every reduced-boundary point `x₀ ∈ ∂*{u > 0} ∩ B_r(0)` of a local minimizer `u` of `J_Q` on
`B_R(0) ⊆ E` (`dim E ≥ 2`, `0 < r < R`), the interior gradient norm tends to `Q` as `x → x₀`
within `{u > 0}` and `{u > 0}` is locally a `C^{1,α}` epigraph over the tangent hyperplane at
`x₀`. -/
@[eval_problem]
theorem alt_caffarelli_flat_free_boundary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ finrank ℝ E) {Q R r : ℝ} (hr : 0 < r) (hrR : r < R) {u : E → ℝ}
    (hu : IsAltCaffarelliMinimizer Q (ball 0 R) u)
    {x₀ : E} (hx₀ : x₀ ∈ TauCeti.reducedBoundary volume ⟨ball 0 r, isOpen_ball⟩
      {x ∈ ball (0 : E) R | 0 < u x}) :
    Tendsto (fun x ↦ ‖∇ u x‖) (𝓝[{x ∈ ball (0 : E) R | 0 < u x}] x₀) (𝓝 Q) ∧
      ∃ ρ ∈ Ioo 0 (r - ‖x₀‖), ∃ α ∈ Ioo (0 : ℝ≥0) 1, ∃ (Cg : ℝ≥0) (ν : E) (g : E → ℝ),
        ‖ν‖ = 1 ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧ ∇ g 0 = 0 ∧
          HolderOnWith Cg α (∇ g) (closedBall 0 ρ) ∧
          {x ∈ ball x₀ ρ | 0 < u x} =
            {x ∈ ball x₀ ρ | g ((x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν) < ⟪x - x₀, ν⟫_ℝ} := by
  sorry

end LeanEval.Analysis.AltCaffarelliFlatFreeBoundary
