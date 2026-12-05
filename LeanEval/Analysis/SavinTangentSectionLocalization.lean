/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.Convex.Section.Basic
import EvalTools.Markers

/-!
# Savin Tangent-Section Ellipsoid Localization for the Real Monge–Ampère Equation

This file states Savin's tangent-section ellipsoid localization theorem for classical convex
solutions of the real Monge–Ampère equation `lam ≤ det D²u ≤ Lam` on bounded uniformly convex
`C³` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`) with `C³` Dirichlet boundary data `φ`.

At every interior point `y ∈ Ω`, the maximal interior section
`S_u(y, h) = {z ∈ Ω | u z < u y + ⟪∇ u y, z - y⟫ + h}` (`TauCeti.convexSection`) tangent to
`frontier Ω` has height `h ≍ dist(y, frontier Ω)²` and admits a unimodular linear equivalence
`A : ℝⁿ ≃L[ℝ] ℝⁿ` (`det A = 1`) with logarithmic shear control
`‖A‖, ‖A⁻¹‖ ≤ K₀ * (1 + |log h|)` normalizing `h^{-1/2} A (S_u(y, h) - y)` between universal
Euclidean balls `ball 0 r₁` and `ball 0 r₂`.

## References

* O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
  J. Amer. Math. Soc. **26** (2013), no. 1, 63–99, DOI `10.1090/s0894-0347-2012-00747-4`.
* O. Savin, *Global `W^{2,p}` estimates for the Monge–Ampère equation*,
  Proc. Amer. Math. Soc. **141** (2013), no. 10, 3573–3578,
  DOI `10.1090/s0002-9939-2013-11748-x`.
* N. Q. Le and O. Savin, *Boundary regularity for solutions to the linearized Monge–Ampère
  equations*, Arch. Ration. Mech. Anal. **210** (2013), no. 3, 813–836, Proposition 3.2,
  DOI `10.1007/s00205-013-0653-5`.
* N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
  surface equations*, Ann. of Math. (2) **167** (2008), no. 3, 993–1028,
  DOI `10.4007/annals.2008.167.993`.
-/

namespace LeanEval.Analysis.SavinTangentSectionLocalization

open Filter InnerProductSpace Metric Set Topology
open TauCeti (convexSection)
open scoped ContDiff Gradient RealInnerProductSpace

/-- A bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is uniformly convex of class `C^k`
if it admits an open neighborhood `W ⊇ closure Ω`, a `C²` and `C^k` defining function `ρ : ℝⁿ → ℝ`
on `W`, and a uniform convexity constant `c > 0` such that `Ω = {x ∈ W | ρ x < 0}`, `ρ = 0` and
`∇ ρ ≠ 0` on `frontier Ω`, and `c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ` for all `x ∈ W` and
`v ∈ ℝⁿ`. -/
def IsUniformlyConvexDomainOfClass {n : ℕ} (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 ρ W ∧ ContDiffOn ℝ k ρ W ∧ 0 < c ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)

/-- The Monge–Ampère Hessian determinant `det D²u(x) = det (fderiv ℝ (∇ u) x)`. -/
noncomputable def mongeAmpereDet {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fderiv ℝ (∇ u) x).toLinearMap.det

/-- Predicate bundling the Savin tangent-section ellipsoid localization properties for a convex
function `u` on `Ω ⊆ ℝⁿ` at an interior point `y ∈ Ω`, with tangent section height `h`,
normalizing unimodular linear equivalence `A`, inner/outer Euclidean radii `r₁, r₂`, quadratic
distance comparison constants `c₁, C₁`, and logarithmic shear constant `K₀`. -/
structure TangentSectionLocalization {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (r₁ r₂ c₁ C₁ K₀ h : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Positivity of the tangent section height `h`. -/
  height_pos : 0 < h
  /-- Quadratic lower bound `c₁ * dist(y, ∂Ω)² ≤ h` on the section height. -/
  height_lower : c₁ * (Metric.infDist y (frontier Ω)) ^ 2 ≤ h
  /-- Quadratic upper bound `h ≤ C₁ * dist(y, ∂Ω)²` on the section height. -/
  height_upper : h ≤ C₁ * (Metric.infDist y (frontier Ω)) ^ 2
  /-- Tangency of the closure of the `h`-section to the boundary `frontier Ω`. -/
  touches_frontier :
    (frontier Ω ∩ closure (convexSection Ω u y
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)).Nonempty
  /-- Strict interior containment of all smaller sections `0 < h' < h`. -/
  strictly_interior_lt :
    ∀ h' : ℝ, 0 < h' → h' < h →
      closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω
  /-- Unimodularity (`det A = 1`) of the normalizing linear equivalence `A`. -/
  det_eq_one : A.toLinearMap.det = 1
  /-- Logarithmic shear upper bound on the operator norm `‖A‖`. -/
  norm_le :
    ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      K₀ * (1 + |Real.log h|)
  /-- Logarithmic shear upper bound on the inverse operator norm `‖A⁻¹‖`. -/
  norm_symm_le :
    ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      K₀ * (1 + |Real.log h|)
  /-- Inner Euclidean ball containment `B_{r₁}(0) ⊆ h^{-1/2} A (S_u(y, h) - y)`. -/
  ball_subset_image :
    ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
      (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
        convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
  /-- Outer Euclidean ball containment `h^{-1/2} A (S_u(y, h) - y) ⊆ B_{r₂}(0)`. -/
  image_subset_ball :
    (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
        convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) r₂

/-- **Savin tangent-section ellipsoid localization**:
on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam`, `Mφ ≥ 0`,
and a modulus of continuity `ωφ` (`ωφ(t) → 0` as `t → 0⁺`), there exist universal constants
`0 < r₁ ≤ r₂`, `0 < c₁ ≤ C₁`, and `K₀ > 0` such that for every convex `u ∈ C(closure Ω) ∩ C²(Ω)`
satisfying `lam ≤ det D²u ≤ Lam` on `Ω` and agreeing on `frontier Ω` with a `C³` boundary datum
`φ` bounded by `Mφ` whose third Fréchet derivative admits modulus of continuity `ωφ` on `Ω`,
and every interior point `y ∈ Ω`, the maximal interior section
`S_u(y, h) = convexSection Ω u y (innerₗ _ (∇ u y)) h` tangent to `frontier Ω` satisfies
`c₁ * dist(y, frontier Ω)² ≤ h ≤ C₁ * dist(y, frontier Ω)²` and admits a unimodular linear
equivalence `A` with `‖A‖, ‖A⁻¹‖ ≤ K₀ * (1 + |log h|)` normalizing `h^{-1/2} A (S_u(y, h) - y)`
between `ball 0 r₁` and `ball 0 r₂`. -/
@[eval_problem]
theorem savin_tangent_section_localization
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ (r₁ r₂ c₁ C₁ K₀ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < K₀ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
          ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ ωφ ‖x - y‖) →
        Set.EqOn u φ (frontier Ω) →
        ∀ y ∈ Ω,
          ∃ (h : ℝ) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
            TangentSectionLocalization Ω u y r₁ r₂ c₁ C₁ K₀ h A := by
  sorry

end LeanEval.Analysis.SavinTangentSectionLocalization
