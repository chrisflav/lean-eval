/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Sobolev.W1p.Zero
import EvalTools.Markers

/-!
# Frehse–Caffarelli Optimal Interior `C^{1,1}` Regularity for the Classical Obstacle Problem

This file states the Frehse–Caffarelli optimal interior `C^{1,1}` regularity theorem for the
classical (Laplacian) obstacle problem on an open set `Ω ⊆ ℝ^N` (`N ≥ 1`).

Given an obstacle `ψ ∈ C²(Ω)` and boundary datum `g ∈ W^{1,2}(Ω)`, a variational solution `u`
belongs to the Kinderlehrer–Stampacchia admissible convex set

`K_{ψ, g}(Ω) = {v ∈ W^{1,2}(Ω) | v - g ∈ W^{1,2}_0(Ω) ∧ ψ ≤ v a.e. on Ω}`

and satisfies the Stampacchia variational inequality

`0 ≤ ∫_Ω ⟪∇ u, ∇ (v - u)⟫` for every `v ∈ K_{ψ, g}(Ω)`

(equivalently, `u` minimizes the Dirichlet energy `v ↦ ½ ∫_Ω ‖∇ v‖²` over `K_{ψ, g}(Ω)`).

The theorem asserts that on every concentric pair of balls `closedBall x₀ r ⊂ ball x₀ R ⊆ Ω`
(`0 < r < R`), `u` admits a `C¹(ball x₀ R)` representative whose Fréchet derivative is Lipschitz
on `closedBall x₀ r` (i.e., `u ∈ C^{1,1}_{loc}(Ω)`). This regularity is optimal: even for smooth
obstacles, the second derivatives of `u` generally jump across the free boundary `∂{u > ψ}`.

## References

* J. Frehse, *On the regularity of the solution of a second order variational inequality*,
  Boll. Un. Mat. Ital. (4) **6** (1972), 312–315.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Pure and Applied Mathematics **88**, Academic Press, New York, 1980,
  Chapter IV, §6, ISBN `0-12-407350-6`.
* L. A. Caffarelli, *The obstacle problem revisited*, J. Fourier Anal. Appl. **4** (1998), 383–402,
  Theorem 2, DOI `10.1007/BF02498216`.
-/

namespace LeanEval.Analysis.FrehseCaffarelliObstacleC11

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped InnerProductSpace NNReal

/-- The Kinderlehrer–Stampacchia admissible convex set
`K_{ψ, g}(Ω) = {v ∈ W^{1,2}(Ω) | v - g ∈ W^{1,2}_0(Ω) ∧ ψ ≤ v a.e. on Ω}` for an obstacle
`ψ : ℝ^N → ℝ` and boundary datum `g ∈ W^{1,2}(Ω)`. -/
def obstacleAdmissibleSet {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (g : W1p volume Ω 2) : Set (W1p volume Ω 2) :=
  {v : W1p volume Ω 2 |
    v - g ∈ w1p0Submodule volume Ω 2 ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ψ x ≤ W1p.value v x}

/-- Variational solution of the classical (homogeneous) obstacle problem in `W^{1,2}(Ω)`:
`u ∈ K_{ψ, g}(Ω)` satisfies the Stampacchia variational inequality
`0 ≤ ∫_Ω ⟪∇ u, ∇ (v - u)⟫` for every `v ∈ K_{ψ, g}(Ω)`. -/
def IsVariationalObstacleSol {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (g u : W1p volume Ω 2) : Prop :=
  u ∈ obstacleAdmissibleSet Ω ψ g ∧
    ∀ v ∈ obstacleAdmissibleSet Ω ψ g,
      0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪W1p.gradient u x, W1p.gradient (v - u) x⟫_ℝ

/-- **Frehse–Caffarelli Optimal Interior `C^{1,1}` Regularity for the Classical Obstacle Problem**:
for every `N ≥ 1`, open set `Ω ⊆ ℝ^N`, boundary datum `g ∈ W^{1,2}(Ω)`, obstacle `ψ ∈ C²(Ω)`,
and variational obstacle solution `u ∈ W^{1,2}(Ω)` (`IsVariationalObstacleSol ψ g u`), on every
concentric `closedBall x₀ r ⊂ ball x₀ R ⊆ Ω` (`0 < r < R`), `u` admits a `C¹(ball x₀ R)`
representative `u_rep` whose Fréchet derivative `fderiv ℝ u_rep` is Lipschitz on `closedBall x₀ r`. -/
@[eval_problem]
theorem frehse_caffarelli_obstacle_c11_regularity {N : ℕ} [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {g u : W1p volume Ω 2}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hu : IsVariationalObstacleSol ψ g u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ u_rep : EuclideanSpace ℝ (Fin N) → ℝ,
      (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (ball x₀ R)] u_rep ∧
      ContDiffOn ℝ 1 u_rep (ball x₀ R) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ u_rep) (closedBall x₀ r) := by
  sorry

end LeanEval.Analysis.FrehseCaffarelliObstacleC11
