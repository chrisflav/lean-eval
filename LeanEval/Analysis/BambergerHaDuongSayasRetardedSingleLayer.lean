/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import EvalTools.Markers

/-!
# Bamberger–Ha Duong–Sayas Causal Retarded Single-Layer Representation and Solvability

This file states the causal Kirchhoff retarded single-layer representation, boundary density
uniqueness, and smooth causal solvability theorem for the three-dimensional exterior Dirichlet
acoustic wave problem on a nonempty bounded Lipschitz (and, for smooth solvability, `C^∞`) domain
`D ⊂ ℝ³` with connected exterior `(closure D)ᶜ` and wave speed `c > 0`.

For a boundary density `g : ℝ → ℝ³ → ℝ` on `frontier D`, the Kirchhoff retarded single-layer
potential is

`(𝒮_D g)(x, t) = ∫_{y ∈ frontier D} g(t - c⁻¹ ‖x - y‖, y) / (4 π ‖x - y‖) dμHE[2](y)`.

The theorem asserts three statements:
1. Every causal classical exterior Dirichlet wave solution `u` with finite local `L²` energy up to
   `frontier D` coincides on `(interior D)ᶜ × ℝ` with `𝒮_D g` for any continuous causal boundary
   density `g` solving `𝒮_D g = -uInc` on `frontier D × ℝ`.
2. Any two continuous causal boundary densities on `frontier D` solving `𝒮_D g_j = -uInc` agree
   pointwise on `ℝ × frontier D`.
3. When `D` is a smooth (`C^∞`) domain and `uInc` is `C^∞` on an open neighborhood `W` of
   `frontier D × ℝ` vanishing on `frontier D` for `t ≤ t₀`, there exist a causal classical exterior
   Dirichlet wave solution `u` and a continuous causal boundary density `g` vanishing for `t ≤ t₀`
   such that `𝒮_D g = -uInc` on `frontier D × ℝ`, `u = 𝒮_D g` on `(interior D)ᶜ × ℝ`, and `g`
   satisfies uniform temporal and spatial Lipschitz bounds on `(-∞, T] × frontier D` for every
   horizon `T ∈ ℝ`.

## References

* A. Bamberger and T. Ha-Duong, *Formulation variationnelle espace-temps pour le calcul par
  potentiel retardé de la diffraction d'une onde acoustique (I)*, Math. Methods Appl. Sci. **8**
  (1986), no. 1, 405–435, Theorems 1–2, DOI `10.1002/mma.1670080127`.
* F.-J. Sayas, *Retarded Potentials and Time Domain Boundary Integral Equations: A Road Map*,
  Springer Series in Computational Mathematics, vol. 50, Springer, 2016, Propositions 1.4.2, 1.5.1,
  2.5.1 and Theorem 3.3.1, ISBN `978-3-319-26643-5`, DOI `10.1007/978-3-319-26645-9`.
-/

namespace LeanEval.Analysis.BambergerHaDuongSayasRetardedSingleLayer

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff

/-- An open set `Ω ⊆ F` is a **`C^n` domain** modeled on tangential space `E` if every boundary
point `x₀ ∈ frontier Ω` admits an affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` with `e x₀ = 0`,
a local boundary function `φ : E → ℝ` of class `C^n` at `0` satisfying `φ 0 = 0` and
`fderiv ℝ φ 0 = 0`, and positive cylinder radii `a, b > 0` such that inside
`TauCeti.normalCylinder a b`, `Ω` is the strict epigraph `{z | φ z.snd < z.fst}`. -/
def IsContDiffDomain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : WithTop ℕ∞) (Ω : Set F) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω,
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
      e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ n φ 0 ∧ fderiv ℝ φ 0 = 0 ∧
        ∀ z ∈ TauCeti.normalCylinder a b, e.symm z ∈ Ω ↔ φ z.snd < z.fst

/-- Acoustic wave operator `□_c u(x, t) = c⁻¹ ^ 2 * ∂_{tt} u(x, t) - Δ_x u(x, t)` on a
finite-dimensional real inner product space `E`. -/
noncomputable def acousticWaveOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  c⁻¹ ^ 2 * iteratedDeriv 2 (u x) t - Δ (fun y ↦ u y t) x

/-- Classical homogeneous acoustic wave equation `□_c u = 0` on `Ω × ℝ`, requiring `c > 0` and
joint `C²` regularity on `Ω × ℝ`. -/
def SatisfiesClassicalWaveEq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (u : E → ℝ → ℝ) (Ω : Set E) : Prop :=
  0 < c ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ univ) ∧
    ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOp c u x t = 0

/-- Kirchhoff retarded single-layer potential
`(𝒮_D g)(x, t) = ∫ y in frontier D, g (t - c⁻¹ * ‖x - y‖) y / (4 * π * ‖x - y‖) ∂μHE[2]` on
`frontier D ⊆ ℝ³`. -/
noncomputable def retardedSingleLayerPotential (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ y in frontier D, g (t - c⁻¹ * ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) ∂μHE[2]

/-- Predicate asserting that `g` solves the sound-soft retarded single-layer boundary integral
equation `(𝒮_D g)(x, t) = -uInc x t` for all `x ∈ frontier D` and `t ∈ ℝ`. -/
def SolvesRetardedSingleLayerBIE (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x ∈ frontier D, ∀ t : ℝ, retardedSingleLayerPotential D c g x t = -uInc x t

/-- Causal classical exterior Dirichlet wave solution `u : ℝ³ → ℝ → ℝ` for `(D, c, uInc)`:
1. `(x, t) ↦ u x t` is jointly continuous on `(interior D)ᶜ × ℝ`;
2. `u` satisfies the classical `C²` wave equation `□_c u = 0` on `(closure D)ᶜ × ℝ`;
3. `u x t = -uInc x t` for all `x ∈ frontier D` and `t ∈ ℝ`;
4. `u` is causal (`∃ t₀, ∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0`);
5. `u` has finite local `L²` energy up to `frontier D` on `(ball 0 R \ closure D) × (-∞, T]` for
   every `R > 0` and `T ∈ ℝ`. -/
def IsCausalExteriorWaveSolution (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) ((interior D)ᶜ ×ˢ univ) ∧
  SatisfiesClassicalWaveEq c u (closure D)ᶜ ∧
  (∀ x ∈ frontier D, ∀ t : ℝ, u x t = -uInc x t) ∧
  (∃ t₀ : ℝ, ∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
  (∀ (R : ℝ), 0 < R → ∀ T : ℝ,
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) 2
      (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)) ∧
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) 2
      (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)))

/-- **Bamberger–Ha Duong and Sayas Causal Retarded Single-Layer Representation and Solvability**
(Bamberger and Ha-Duong 1986, *Math. Methods Appl. Sci.* **8**, 405–435, Theorems 1–2;
Sayas 2016, *Retarded Potentials and Time Domain Boundary Integral Equations*, Springer,
Propositions 1.4.2, 1.5.1, 2.5.1 and Theorem 3.3.1):
on a nonempty bounded Lipschitz domain `D ⊂ ℝ³` with connected exterior `(closure D)ᶜ` and wave
speed `c > 0`:
1. Every causal classical exterior Dirichlet wave solution `u` for `(D, c, uInc)` coincides on
   `(interior D)ᶜ × ℝ` with the Kirchhoff retarded single-layer potential `𝒮_D g` of any continuous
   causal boundary density `g` solving `𝒮_D g = -uInc` on `frontier D × ℝ`;
2. Any two continuous causal boundary densities on `frontier D` solving `𝒮_D g_j = -uInc` coincide
   pointwise on `ℝ × frontier D`;
3. When `D` is smooth of class `C^∞` and `uInc` is `C^∞` on an open neighborhood `W` of
   `frontier D × ℝ` vanishing on `frontier D` for `t ≤ t₀`, there exist a causal classical exterior
   Dirichlet wave solution `u` and a continuous boundary density `g` vanishing for `t ≤ t₀`,
   solving `𝒮_D g = -uInc` with `u = 𝒮_D g` on `(interior D)ᶜ × ℝ`, and satisfying uniform temporal
   and spatial Lipschitz bounds on `(-∞, T] × frontier D` for every horizon `T ∈ ℝ`. -/
@[eval_problem]
theorem bamberger_ha_duong_sayas_retarded_single_layer
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c) :
    (∀ (uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
        (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCausalExteriorWaveSolution D c uInc u →
      ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D) →
      (∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g t y = 0) →
      SolvesRetardedSingleLayerBIE D c g uInc →
      ∀ x ∈ (interior D)ᶜ, ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t) ∧
    (∀ (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
        (g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      ContinuousOn (Function.uncurry g₁) (univ ×ˢ frontier D) →
      ContinuousOn (Function.uncurry g₂) (univ ×ˢ frontier D) →
      (∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g₁ t y = 0) →
      (∃ t₂ : ℝ, ∀ t ≤ t₂, ∀ y ∈ frontier D, g₂ t y = 0) →
      SolvesRetardedSingleLayerBIE D c g₁ uInc →
      SolvesRetardedSingleLayerBIE D c g₂ uInc →
      ∀ t : ℝ, ∀ y ∈ frontier D, g₁ t y = g₂ t y) ∧
    (∀ (W : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
        (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t₀ : ℝ),
      IsContDiffDomain ∞ D (EuclideanSpace ℝ (Fin 2)) →
      IsOpen W → frontier D ×ˢ univ ⊆ W →
      ContDiffOn ℝ ∞ (Function.uncurry uInc) W →
      (∀ x ∈ frontier D, ∀ t ≤ t₀, uInc x t = 0) →
      ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
          (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsCausalExteriorWaveSolution D c uInc u ∧
        ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D) ∧
        (∀ t ≤ t₀, ∀ y ∈ frontier D, g t y = 0) ∧
        (∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
        SolvesRetardedSingleLayerBIE D c g uInc ∧
        (∀ x ∈ (interior D)ᶜ, ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t) ∧
        (∀ T : ℝ, ∃ Kt Ky : ℝ, 0 ≤ Kt ∧ 0 ≤ Ky ∧
          (∀ t₁ ≤ T, ∀ t₂ ≤ T, ∀ y ∈ frontier D, |g t₁ y - g t₂ y| ≤ Kt * |t₁ - t₂|) ∧
          (∀ t ≤ T, ∀ y₁ ∈ frontier D, ∀ y₂ ∈ frontier D,
            |g t y₁ - g t y₂| ≤ Ky * ‖y₁ - y₂‖))) := by
  sorry

end LeanEval.Analysis.BambergerHaDuongSayasRetardedSingleLayer
