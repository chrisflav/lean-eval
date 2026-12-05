/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Holder
import EvalTools.Markers

/-!
# Boundary Regularity for Planar Nonlocal Minimal Graphs

This file formalizes Theorem 1.2 ("Continuity implies differentiability") of Dipierro, Savin, and
Valdinoci (2020) on the boundary regularity of two-dimensional nonlocal `s`-minimal graphs.

For a fractional parameter `s ∈ (0, 1)`, the localized fractional `s`-perimeter of a set `E₀` in a
domain `Ω` of a finite-dimensional real inner product space `E` is defined via the nonlocal
interaction functional
`L_s(A, B) = ∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (dim E + s)`
as `Per_s(E₀, Ω) = L_s(E₀ ∩ Ω, E₀ᶜ) + L_s(E₀ \ Ω, E₀ᶜ ∩ Ω)`. A set `E₀` is locally `s`-minimal in
`Ω` if it minimizes `Per_s(·, K)` (with finite perimeter) on every bounded open subset `K ⊆ Ω`.

Theorem 1.2 of Dipierro–Savin–Valdinoci (2020) asserts a sharp discontinuity/smoothness dichotomy
at the boundary of planar nonlocal minimal graphs: if `0 < s < α < 1`, `0 < h < 1`,
`u ∈ C^{1,α}([-h, 0])`, `u` is continuous on `(0, 1)`, the subgraph
`{(x₁, x₂) ∈ ℝ² | x₂ < u(x₁)}` is locally `s`-minimal in `(0, 1) × ℝ`, and `u` has matching left
and right limits at `0`, then `u ∈ C^{1,η}([-h, 1/2])` for every `η ∈ (0, min α ((1 + s) / 2))`.

## References

* S. Dipierro, O. Savin, and E. Valdinoci, *Nonlocal minimal graphs in the plane are generically
  sticky*, Comm. Math. Phys. **376** (2020), 2005–2063, Theorem 1.2,
  DOI `10.1007/s00220-020-03771-8`.
* S. Dipierro, O. Savin, and E. Valdinoci, *Boundary behavior of nonlocal minimal surfaces*,
  J. Funct. Anal. **272** (2017), 1791–1851, DOI `10.1016/j.jfa.2016.11.016`.
-/

namespace LeanEval.Geometry.DipierroSavinValdinociContImpliesDiff

open Filter MeasureTheory Module Set Topology
open scoped ENNReal NNReal

/-- The nonlocal `s`-interaction functional `L_s(A, B)` between two subsets `A` and `B` of a
finite-dimensional real inner product space `E`, defined as
`∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (dim E + s)`. -/
noncomputable def nonlocalInteraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (A B : Set E) : ℝ≥0∞ :=
  ∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((finrank ℝ E : ℝ) + s)

/-- The localized fractional `s`-perimeter of `E₀` in `Ω`:
`Per_s(E₀, Ω) = L_s(E₀ ∩ Ω, E₀ᶜ) + L_s(E₀ \ Ω, E₀ᶜ ∩ Ω)`. -/
noncomputable def fractionalPerimeter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (E₀ Ω : Set E) : ℝ≥0∞ :=
  nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ + nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ Ω)

/-- A set `E₀` is a fractional `s`-perimeter minimizer in `Ω` if `E₀` is null-measurable,
`Per_s(E₀, Ω) < ⊤`, and `Per_s(E₀, Ω) ≤ Per_s(F, Ω)` for every null-measurable competitor `F`
agreeing with `E₀` outside `Ω`. -/
def IsFractionalMinimizerOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (Ω E₀ : Set E) : Prop :=
  NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
    ∀ F : Set E, NullMeasurableSet F volume → F \ Ω = E₀ \ Ω →
      fractionalPerimeter s E₀ Ω ≤ fractionalPerimeter s F Ω

/-- A set `E₀` is locally `s`-minimal in an ambient domain `Ω` if it is null-measurable and
minimizes the fractional `s`-perimeter in every bounded open subset `K ⊆ Ω`. -/
def IsFractionalLocallyMinimal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (Ω E₀ : Set E) : Prop :=
  NullMeasurableSet E₀ volume ∧
    ∀ K : Set E, IsOpen K → Bornology.IsBounded K → K ⊆ Ω →
      IsFractionalMinimizerOn s K E₀

/-- A function `u : ℝ → ℝ` belongs to `C^{1,α}(S)` if it is `C^1` on `S` and its derivative
`derivWithin u S` is `α`-Hölder continuous on `S`. -/
def IsC1AlphaOn (α : ℝ) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 u S ∧ ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin u S) S

/-- **Continuity at the boundary implies `C^{1,η}` regularity for 2D nonlocal minimal graphs**
(Dipierro–Savin–Valdinoci 2020, *Comm. Math. Phys.* **376**, Theorem 1.2,
DOI `10.1007/s00220-020-03771-8`):
if `0 < s < α < 1`, `0 < h < 1`, `u ∈ C^{1,α}([-h, 0])`, `u` is continuous on `(0, 1)`, the
subgraph of `u` is locally `s`-minimal in `(0, 1) × ℝ`, and `u` has matching left and right limits
at `0`, then `u ∈ C^{1,η}([-h, 1/2])` for every `η ∈ (0, min α ((1 + s) / 2))`. -/
@[eval_problem]
theorem dipierro_savin_valdinoci_cont_implies_diff {s α h : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsα : s < α) (hα1 : α < 1) (hh0 : 0 < h) (hh1 : h < 1)
    {u : ℝ → ℝ} (hu_left : IsC1AlphaOn α u (Icc (-h) 0)) (hu_cont : ContinuousOn u (Ioo 0 1))
    (hmin : IsFractionalLocallyMinimal s (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1})
    (hlim : ∃ L : ℝ, Tendsto u (𝓝[<] 0) (𝓝 L) ∧ Tendsto u (𝓝[>] 0) (𝓝 L)) :
    ∀ η ∈ Ioo 0 (min α ((1 + s) / 2)), IsC1AlphaOn η u (Icc (-h) (1 / 2)) := by
  sorry

end LeanEval.Geometry.DipierroSavinValdinociContImpliesDiff
