/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Support
import EvalTools.Markers

/-!
# Caffarelli's Regular Free-Boundary Theorem for the Classical Obstacle Problem

This file states Caffarelli's regularity theorem for the free boundary of the normalized classical
obstacle problem `Δ u = 1_{u > 0}` (`u ≥ 0`) on a ball `B_R(0) ⊆ ℝⁿ` (`n ≥ 1`), combined with
higher smoothness via the Kinderlehrer–Nirenberg theorem.

If `u` is a classical obstacle solution on `B_R(0)` with `0 ∈ ∂{u > 0}` (i.e. `u(0) = 0` and
`0 ∈ closure {x ∈ B_R(0) | u(x) > 0}`) and the coincidence set `{u = 0}` has positive upper
Lebesgue density at `0`, then in a smaller ball `B_ρ(0)` (`0 < ρ < R`) the noncoincidence set
`{u > 0}` is the epigraph of a smooth (`C^∞`) function `g` tangent to a hyperplane `e^⊥` at the
origin.

## References

* L. A. Caffarelli, *The regularity of free boundaries in higher dimensions*, Acta Math. **139**
  (1977), 155–184, Theorem 2, DOI `10.1007/bf02392236`.
* D. Kinderlehrer and L. Nirenberg, *Regularity in free boundary problems*, Ann. Scuola Norm. Sup.
  Pisa Cl. Sci. (4) **4** (1977), 373–437, Theorem 1.
* L. A. Caffarelli, *The obstacle problem revisited*, J. Fourier Anal. Appl. **4** (1998), 383–402,
  Theorem 7, DOI `10.1007/bf02498216`.
* A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics **136**, AMS, 2012, Chapters 4 & 6,
  DOI `10.1090/gsm/136`.
-/

namespace LeanEval.Analysis.CaffarelliObstacleFreeBoundary

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

/-- Normalized classical obstacle solution on an open set `Ω ⊆ ℝⁿ`: `u ∈ C¹(Ω)` is nonnegative, is
`C²` on `{x ∈ Ω | 0 < u x}` where `Δ u = 1`, and satisfies `Δ u = 1_{u > 0}` weakly on `Ω`. -/
structure IsClassicalObstacleSol {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Openness of the domain `Ω`. -/
  isOpen_domain : IsOpen Ω
  /-- Continuous differentiability of `u` on `Ω`. -/
  contDiffOn_one : ContDiffOn ℝ 1 u Ω
  /-- Nonnegativity of `u` on `Ω`. -/
  nonneg : ∀ x ∈ Ω, 0 ≤ u x
  /-- `C²` regularity of `u` on the noncoincidence set `{x ∈ Ω | 0 < u x}`. -/
  contDiffOn_pos : ContDiffOn ℝ 2 u {x ∈ Ω | 0 < u x}
  /-- Pointwise normalized Laplacian `Δ u = 1` on `{x ∈ Ω | 0 < u x}`. -/
  laplacian_pos : ∀ x ∈ Ω, 0 < u x → Δ u x = 1
  /-- Weak Euler–Lagrange equation against compactly supported smooth test functions in `Ω`. -/
  weak_euler_lagrange : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ = -∫ x in {x ∈ Ω | 0 < u x}, φ x

/-- **Caffarelli's Regular Free-Boundary Theorem for the Classical Obstacle Problem**:
let `n ≥ 1`, `R > 0`, `δ > 0`, and let `u : ℝⁿ → ℝ` solve the normalized classical obstacle problem
`Δ u = 1_{u > 0}` (`u ≥ 0`) on `B_R(0)` with `0` on the free boundary (`u 0 = 0` and
`0 ∈ closure {x ∈ B_R(0) | 0 < u x}`). Suppose the coincidence set `{u = 0}` has upper Lebesgue
density at least `δ` at the origin: for every `r₀ > 0` there exists `r ∈ (0, min r₀ R)` such that
`δ · |B_r(0)| ≤ |B_r(0) ∩ {u = 0}|`. Then there exist a radius `ρ ∈ (0, R)`, a unit normal
`e ∈ ℝⁿ`, and a smooth (`C^∞`) function `g : ℝⁿ → ℝ` invariant along `e` with `g 0 = 0` and
`∇ g 0 = 0` such that inside `B_ρ(0)` the noncoincidence set `{u > 0}` equals the epigraph
`{x ∈ B_ρ(0) | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ}`. -/
@[eval_problem]
theorem caffarelli_obstacle_regular_free_boundary {n : ℕ} (hn : 1 ≤ n)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalObstacleSol (ball 0 R) u) (hu0 : u 0 = 0)
    (hfb : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure {x ∈ ball 0 R | 0 < u x})
    (hdens : ∀ r₀ > 0, ∃ r ∈ Ioo 0 (min r₀ R),
      δ * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
        volume.real {x ∈ ball 0 r | u x = 0}) :
    ∃ (ρ : ℝ) (e : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      ρ ∈ Ioo 0 R ∧ ‖e‖ = 1 ∧ ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ ∇ g 0 = 0 ∧
      (∀ x, g (x - ⟪x, e⟫_ℝ • e) = g x) ∧
      {x ∈ ball 0 ρ | 0 < u x} = {x ∈ ball 0 ρ | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ} := by
  sorry

end LeanEval.Analysis.CaffarelliObstacleFreeBoundary
