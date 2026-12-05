/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Convex.Function
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import EvalTools.Markers

/-!
# Ambrosio's `SBV` Compactness and Lower Semicontinuity Theorem

This file states Luigi Ambrosio's compactness and lower semicontinuity theorem in the space
`SBV(Ω)` of special functions of bounded variation on a bounded open domain `Ω` in a
finite-dimensional real inner product space `E` (`1 ≤ finrank ℝ E`).

For any convex, nondecreasing, superlinear integrand `θ : ℝ → ℝ` on `[0, ∞)` with `θ 0 = 0`,
and any sequence `(u k)` in `SBV(Ω)` with uniformly bounded `L^∞(Ω)` norm and uniformly bounded
sum of bulk gradient energy `∫_Ω θ(‖∇ u_k‖) dx` and jump-set measure `ℋ^{d-1}(S_{u_k})`,
there exists a subsequence `(u (φ j))` converging strongly in `L¹(Ω)` to a limit `u₀ ∈ SBV(Ω)`
satisfying the same `L^∞(Ω)` bound, along which both the bulk gradient energy and the
`(d - 1)`-dimensional Euclidean Hausdorff measure of the approximate discontinuity set are
lower semicontinuous.

## References

* L. Ambrosio, *A compactness theorem for a new class of functions of bounded variation*,
  Boll. Un. Mat. Ital. B (7) **3** (1989), no. 4, 857–881, Theorem 2.1.
* L. Ambrosio, *Existence theory for a new class of variational problems*,
  Arch. Ration. Mech. Anal. **111** (1990), no. 4, 291–322, §§2–3,
  DOI `10.1007/BF00376024`.
* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford Mathematical Monographs, Oxford University Press, 2000, Ch. 4,
  Theorems 4.7 and 4.8, ISBN `978-0-19-850245-6`, DOI `10.1093/oso/9780198502456.001.0001`.
-/

namespace LeanEval.Analysis.AmbrosioSBVCompactness

open Filter MeasureTheory TopologicalSpace
open scoped Topology

/-- A function `u : E → ℝ` is a *special function of bounded variation* (`SBV`) on an open domain
`Ω : Opens E` (Ambrosio–Fusco–Pallara, Definition 4.1 & Proposition 4.2) if `u ∈ BV(Ω)` and the
Lebesgue-singular part of its total-variation Radon measure `|Du|` on `Ω` is concentrated on a
countably `(finrank ℝ E - 1)`-rectifiable subset of `E` (equivalently, its Cantor derivative
vanishes identically). -/
def MemSBV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) (u : E → ℝ) : Prop :=
  TauCeti.MemBV volume Ω u ∧
    ∃ S : Set E, TauCeti.CountablyRectifiable (Module.finrank ℝ E - 1) S ∧
      (TauCeti.variationMeasure volume Ω u).singularPart
        (volume.comap ((↑) : Ω → E)) (((↑) : Ω → E) ⁻¹' S)ᶜ = 0

/-- A map `f : X → Y` into a topological space `Y` has **`μ`-approximate limit** `y` at `x : X`
if for every neighborhood `V ∈ 𝓝 y`, the set `{z : X | f z ∉ V}` has `μ`-density `0` at `x`
(i.e. `x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}`). -/
def HasApproxLimitAt {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] (μ : Measure X) (f : X → Y) (x : X) (y : Y) : Prop :=
  ∀ V ∈ 𝓝 y, x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}

/-- The *approximate discontinuity set* `S_u ⊆ Ω` of `u : E → ℝ` on an open domain `Ω : Opens E`
(Ambrosio–Fusco–Pallara, Definition 3.63), consisting of points `x ∈ Ω` at which `u` admits no
real approximate limit. For functions in `L^∞(Ω)`, this coincides pointwise with the `L¹`
Lebesgue-point approximate discontinuity set. -/
def bvApproxDiscontinuitySet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → ℝ) : Set E :=
  {x ∈ (Ω : Set E) | ¬ ∃ z : ℝ, HasApproxLimitAt volume u x z}

/-- **Ambrosio's `SBV` Compactness and Lower Semicontinuity Theorem** (Ambrosio 1989, Theorem 2.1;
Ambrosio 1990, §§2–3; Ambrosio–Fusco–Pallara 2000, Theorems 4.7 and 4.8):
on a bounded open domain `Ω : Opens E` in a finite-dimensional real inner product space `E` of
dimension `1 ≤ finrank ℝ E`, for any convex nondecreasing superlinear integrand `θ : ℝ → ℝ` on
`[0, ∞)` with `θ 0 = 0` and any sequence `(u k)` in `SBV(Ω)` with uniformly bounded `L^∞(Ω)` norm
and uniformly bounded bulk `θ(‖∇ u_k‖)` plus `ℋ^{d-1}(S_{u_k})` energy, there exists a subsequence
converging strongly in `L¹(Ω)` to `u₀ ∈ SBV(Ω)` with the same `L^∞(Ω)` bound along which both the
bulk convex gradient integral and the `(d - 1)`-dimensional Euclidean Hausdorff measure of
`S_{u_k}` are lower semicontinuous. -/
@[eval_problem]
theorem ambrosio_sbv_compactness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    {θ : ℝ → ℝ} (hθ0 : θ 0 = 0) (hθ_conv : ConvexOn ℝ (Set.Ici 0) θ)
    (hθ_mono : MonotoneOn θ (Set.Ici 0))
    (hθ_superlin : Tendsto (fun t : ℝ ↦ θ t / t) atTop atTop)
    {u : ℕ → E → ℝ} (hu_sbv : ∀ k, MemSBV Ω (u k))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hu_linf : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E), |u k x| ≤ M)
    (hu_energy : ∀ k,
      (∫⁻ x : Ω, ENNReal.ofReal
          (θ ‖TauCeti.acDerivativeDensity volume Ω (u k) (volume.comap ((↑) : Ω → E)) x‖)
          ∂volume.comap ((↑) : Ω → E)) +
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u k)) ≤
      ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (u₀ : E → ℝ),
      StrictMono φ ∧
      MemSBV Ω u₀ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ M) ∧
      Tendsto (fun j ↦ ∫⁻ x in (Ω : Set E), ‖u (φ j) x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) ∧
      ((∫⁻ x : Ω, ENNReal.ofReal
          (θ ‖TauCeti.acDerivativeDensity volume Ω u₀ (volume.comap ((↑) : Ω → E)) x‖)
          ∂volume.comap ((↑) : Ω → E)) ≤
        liminf (fun j ↦ ∫⁻ x : Ω, ENNReal.ofReal
          (θ ‖TauCeti.acDerivativeDensity volume Ω (u (φ j)) (volume.comap ((↑) : Ω → E)) x‖)
          ∂volume.comap ((↑) : Ω → E)) atTop) ∧
      (μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u₀) ≤
        liminf (fun j ↦
          μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u (φ j)))) atTop) := by
  sorry

end LeanEval.Analysis.AmbrosioSBVCompactness
