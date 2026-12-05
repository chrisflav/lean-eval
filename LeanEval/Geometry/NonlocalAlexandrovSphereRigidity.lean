/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EvalTools.Markers

/-!
# Nonlocal Alexandrov Sphere Rigidity

This file formalizes the nonlocal Alexandrov theorem for constant fractional mean curvature
hypersurfaces, proved independently by Ciraolo–Figalli–Maggi–Novaga (2018) and
Cabré–Fall–Solà-Morales–Weth (2018).

For a fractional parameter `s ∈ (0, 1 / 2)` and dimension `n ≥ 2`, the normalized principal-value
nonlocal mean curvature of a set `Ω ⊆ ℝ^n` at a boundary point `p ∈ ∂Ω` is defined as
`H_s^Ω(p) = ω_{n-2}⁻¹ · lim_{ε → 0⁺} ∫_{ℝ^n \ B_ε(p)} (χ_{Ωᶜ}(x) - χ_Ω(x)) / ‖x - p‖^{n + 2s} dx`,
where `ω_{n-2}` is the surface area of the unit sphere `S^{n-2} ⊂ ℝ^{n-1}`.

In contrast to the classical local Alexandrov theorem—which requires connectedness since a disjoint
union of equal-radius spheres has constant classical mean curvature—the long-range interaction of
the nonlocal operator forces rigidity without any connectedness hypothesis: every bounded nonempty
`C^{1,γ}` open set `Ω ⊆ ℝ^n` (`γ ∈ [2s, 1)`) with constant normalized nonlocal mean curvature along
`∂Ω` is a single open Euclidean ball of positive radius.

## References

* G. Ciraolo, A. Figalli, F. Maggi, and M. Novaga, *Rigidity and sharp stability estimates for
  hypersurfaces with constant and almost-constant nonlocal mean curvature*, J. Reine Angew. Math.
  **741** (2018), 275–294, Theorem 1.1, DOI `10.1515/crelle-2015-0088`.
* X. Cabré, M. M. Fall, J. Solà-Morales, and T. Weth, *Curves and surfaces with constant nonlocal
  mean curvature: Meeting Alexandrov and Delaunay*, J. Reine Angew. Math. **745** (2018),
  253–280, Theorem 1.1, DOI `10.1515/crelle-2015-0117`.
-/

namespace LeanEval.Geometry.NonlocalAlexandrovSphereRigidity

open Filter MeasureTheory Metric Set Topology

/-- The signed characteristic function `χ_{Ωᶜ} - χ_Ω` of a subset `Ω`. -/
noncomputable def signedIndicator {E : Type*} (Ω : Set E) (x : E) : ℝ :=
  Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x

/-- The surface area `ω_k` of the unit sphere `S^k ⊂ ℝ^{k+1}` via `Measure.toSphere`. -/
noncomputable def unitSphereArea (k : ℕ) : ℝ :=
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))).real Set.univ

/-- The unnormalized truncated principal-value nonlocal mean curvature integral of `Ω` at `p`
outside `Metric.ball p ε`. -/
noncomputable def nonlocalMeanCurvatureUnnormTrunc (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  ∫ x in (Metric.ball p ε)ᶜ, signedIndicator Ω x / ‖x - p‖ ^ ((n : ℝ) + 2 * s)

/-- The `ω_{n-2}`-normalized truncated principal-value nonlocal mean curvature of `Ω` at `p`
outside `Metric.ball p ε`. -/
noncomputable def nonlocalMeanCurvatureTrunc (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  (unitSphereArea (n - 2))⁻¹ * nonlocalMeanCurvatureUnnormTrunc n s Ω p ε

/-- Predicate that the normalized principal-value nonlocal mean curvature `H_s^Ω(p)` exists and
equals `H`. -/
def HasNonlocalMeanCurvature (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ) : Prop :=
  Tendsto (nonlocalMeanCurvatureTrunc n s Ω p) (𝓝[>] 0) (𝓝 H)

/-- A bounded nonempty open set `Ω ⊆ ℝ^n` whose boundary `frontier Ω` is locally the regular zero
level set of a `C^{1,γ}` defining function negative inside `Ω`. -/
def IsC1HolderBoundedOpen (n : ℕ) (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
        ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U, ‖gradient φ y - gradient φ z‖ ≤ M * ‖y - z‖ ^ γ

/-- **Nonlocal Alexandrov Sphere Rigidity** (Ciraolo–Figalli–Maggi–Novaga 2018, *J. Reine Angew.
Math.* **741**, 275–294, Theorem 1.1, DOI `10.1515/crelle-2015-0088`; Cabré–Fall–Solà-Morales–Weth
2018, *J. Reine Angew. Math.* **745**, 253–280, Theorem 1.1, DOI `10.1515/crelle-2015-0117`):
for `2 ≤ n`, `s ∈ (0, 1 / 2)`, and `γ ∈ [2s, 1)`, any `C^{1,γ}` bounded nonempty open set
`Ω ⊆ ℝ^n` (with no connectedness hypothesis on `Ω`) whose normalized nonlocal mean curvature takes
a constant value `H₀` at every `p ∈ frontier Ω` is a single open Euclidean ball of positive
radius. -/
@[eval_problem]
theorem nonlocal_alexandrov {n : ℕ} (hn : 2 ≤ n)
    {s γ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Ico (2 * s) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω)
    (hconst : ∃ H₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvature n s Ω p H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r := by
  sorry

end LeanEval.Geometry.NonlocalAlexandrovSphereRigidity
