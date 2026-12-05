import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Sobolev.W1p.Zero
import EvalTools.Markers

/-!
# Seeley–Ivrii–Pham The Lai–Hörmander–Safarov–Vassiliev Sharp Weyl Remainder for Variational Laplacians

On any nonempty smooth bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), let `V ⊆ W^{1,2}(Ω)` be a linear
subspace containing `W^{1,2}_0(Ω)` and let `B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` be a symmetric bilinear form
sandwiched between the Neumann and Dirichlet energy forms:
`‖∇v‖_{L^2(Ω)}^2 ≤ B v v` for all `v ∈ V`, and `B v v ≤ ‖∇v‖_{L^2(Ω)}^2` for all
`v ∈ W^{1,2}_0(Ω)`. Then any `L²(Ω)` orthonormal eigenbasis `(basis, ev, u)` of `B` in `V` with
nondecreasing eigenvalues `ev` satisfies the sharp Weyl remainder estimate
`N(lam) - L_{0,d} |Ω| lam ^ (d / 2) = O(lam ^ ((d - 1) / 2))` as `lam → ∞`,
where `L_{0,d} = (4π)^{-d/2} / Γ(1 + d/2) = (2π)^{-d} ω_d` is the semiclassical Weyl constant.

The first-order Sobolev spaces `W^{1,2}(Ω)` and `W^{1,2}_0(Ω)` together with the `L²` value and
weak-gradient projections are reused directly from `TauCeti.Analysis.Sobolev.W1p.Basic` and
`TauCeti.Analysis.Sobolev.W1p.Zero`.
-/

namespace LeanEval.Analysis.SeeleyIvriiHormanderWeylRemainder

open Asymptotics Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff InnerProductSpace

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin d)` is a smooth bounded domain if it is open, bounded,
and every `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a smooth defining function
`φ : EuclideanSpace ℝ (Fin d) → ℝ` with `φ x₀ = 0`, `∇ φ x₀ ≠ 0`, and
`V ∩ Ω = V ∩ {x | φ x < 0}`. -/
def IsSmoothBoundedDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}

/-- Eigenvalue counting function `#{k : ℕ | ev k ≤ lam}` up to threshold `lam : ℝ`. -/
noncomputable def eigenvalueCountingLe (ev : ℕ → ℝ) (lam : ℝ) : ℕ :=
  ({k : ℕ | ev k ≤ lam}).ncard

/-- The semiclassical Weyl constant
`L_{γ, d} = Γ(γ + 1) / ((4π)^{d/2} Γ(γ + 1 + d/2))`.
At `γ = 0`, `L_{0, d} = (2π)^{-d} ω_d`, where `ω_d` is the volume of the unit ball in `ℝ^d`. -/
noncomputable def semiclassicalConst (γ : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (γ + 1) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (γ + 1 + (d : ℝ) / 2))

/-- **Seeley–Ivrii–Pham The Lai–Hörmander–Safarov–Vassiliev Sharp Weyl Remainder for Variational
Laplacians**: on any nonempty smooth bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), let
`V ⊆ W^{1,2}(Ω)` be a linear subspace containing `W^{1,2}_0(Ω)` and let `B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`
be a symmetric bilinear form sandwiched between the Neumann and Dirichlet energy forms:
`‖∇v‖_{L^2(Ω)}^2 ≤ B v v` for all `v ∈ V`, and `B v v ≤ ‖∇v‖_{L^2(Ω)}^2` for all
`v ∈ W^{1,2}_0(Ω)`. Then any `L²(Ω)` orthonormal eigenbasis `(basis, ev, u)` of `B` in `V` with
nondecreasing eigenvalues `ev` satisfies
`N(lam) - L_{0,d} |Ω| lam ^ (d / 2) = O(lam ^ ((d - 1) / 2))` as `lam → ∞`. -/
@[eval_problem]
theorem seeley_ivrii_hormander_variational_weyl_remainder
    {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (V : Submodule ℝ (W1p volume Ω 2))
    (hV_dir : w1p0Submodule volume Ω 2 ≤ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x y : V, B x y = B y x)
    (hB_lower : ∀ x : V, ‖W1p.gradient (x : W1p volume Ω 2)‖ ^ 2 ≤ B x x)
    (hB_upper : ∀ x : V, (x : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 →
      B x x ≤ ‖W1p.gradient (x : W1p volume Ω 2)‖ ^ 2)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (ev : ℕ → ℝ) (u : ℕ → V) (hmono : Monotone ev)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : V),
      B (u k) v = ev k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    (fun lam : ℝ ↦
      (eigenvalueCountingLe ev lam : ℝ) -
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          lam ^ ((d : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) := by
  sorry

end LeanEval.Analysis.SeeleyIvriiHormanderWeylRemainder
