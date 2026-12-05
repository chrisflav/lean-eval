/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import EvalTools.Markers

/-!
# De Giorgi–Carriero–Leaci Jump-Set Closedness and Interior `C¹` Regularity for Mumford–Shah Minimizers

This file states the De Giorgi–Carriero–Leaci essential closedness theorem for the approximate
discontinuity set `S_u` together with interior `C¹` regularity away from `closure S_u` for global
`SBV` minimizers of the Mumford–Shah free-discontinuity functional

`MS_{α,β}(u; g, Ω) = ∫_Ω ‖∇u‖² dx + α ∫_Ω (u - g)² dx + β ℋ^{d-1}(S_u)`

on a bounded open domain `Ω` in a finite-dimensional real inner product space `E` of dimension
`d ≥ 1`, with positive weights `α, β > 0` and bounded data `g ∈ L^∞(Ω)`.

## References

* E. De Giorgi, M. Carriero, and A. Leaci, *Existence theorem for a minimum problem with free
  discontinuity set*, Arch. Ration. Mech. Anal. **108** (1989), no. 3, 195–218, Theorem 1.1 & §4,
  DOI `10.1007/BF01052971`.
* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Chapter 7, §§7.1–7.2 & Theorem 7.21,
  ISBN `978-0-19-850245-6`, DOI `10.1093/oso/9780198502456.001.0001`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Chapter 9, Theorem 9.11, DOI `10.1007/978-3-642-61798-0`.
-/

namespace LeanEval.Analysis.DeGiorgiCarrieroLeaciMumfordShahRegularity

open MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- A map `f : X → Y` into a topological space `Y` has `μ`-approximate limit `y` at `x : X`
if for every neighborhood `V ∈ 𝓝 y`, the set `{z : X | f z ∉ V}` has `μ`-density zero at `x`
(`x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}`). -/
def HasApproxLimitAt {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace Y]
    (μ : Measure X) (f : X → Y) (x : X) (y : Y) : Prop :=
  ∀ V ∈ 𝓝 y, x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}

/-- The approximate discontinuity set `S_u ⊆ Ω` of `u : E → ℝ` on an open domain `Ω : Opens E`
(Ambrosio–Fusco–Pallara Def. 3.63), consisting of points `x ∈ Ω` at which `u` admits no real
approximate limit with respect to Lebesgue measure `volume`. -/
def bvApproxDiscontinuitySet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → ℝ) : Set E :=
  {x ∈ (Ω : Set E) | ¬ ∃ z : ℝ, HasApproxLimitAt volume u x z}

/-- A function `u : E → ℝ` is a special function of bounded variation (`SBV`) on an open domain
`Ω : Opens E` (Ambrosio–Fusco–Pallara Def. 4.1 & Prop. 4.2) if `u ∈ BV(Ω)` and the
Lebesgue-singular part of its total-variation Radon measure `|Du|` on `Ω` is concentrated on a
countably `(finrank ℝ E - 1)`-rectifiable subset of `E` (equivalently, its Cantor derivative
vanishes identically). -/
def MemSBV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (u : E → ℝ) : Prop :=
  TauCeti.MemBV volume Ω u ∧
    ∃ S : Set E, TauCeti.CountablyRectifiable (Module.finrank ℝ E - 1) S ∧
      (TauCeti.variationMeasure volume Ω u).singularPart
        (volume.comap ((↑) : Ω → E)) (((↑) : Ω → E) ⁻¹' S)ᶜ = 0

/-- The `SBV` Mumford–Shah free-discontinuity functional `MS_{α,β}(u; g, Ω)` on an open domain
`Ω : Opens E` in a finite-dimensional real inner product space `E` (Ambrosio–Fusco–Pallara Ch. 7):
for `u ∈ SBV(Ω)`,
`∫_Ω ‖∇u‖² dx + α ∫_Ω (u - g)² dx + β ℋ^{d-1}(S_u)`,
taking the value `⊤` when `¬ MemSBV Ω u`. -/
noncomputable def sbvMumfordShahEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α β : ℝ) (g : E → ℝ) (Ω : Opens E) (u : E → ℝ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (MemSBV Ω u)
  if MemSBV Ω u then
    (∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω u (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) +
      ENNReal.ofReal α *
        (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u x - g x) ^ 2) ∂volume) +
      ENNReal.ofReal β *
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u)
  else ⊤

/-- **De Giorgi–Carriero–Leaci Jump-Set Closedness and Interior `C¹` Regularity for Mumford–Shah
Minimizers** (E. De Giorgi, M. Carriero, and A. Leaci, *Existence theorem for a minimum problem
with free discontinuity set*, Arch. Ration. Mech. Anal. **108** (1989), no. 3, 195–218, Thm. 1.1 &
§4, DOI `10.1007/BF01052971`; L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation
and Free Discontinuity Problems*, OUP, 2000, Ch. 7, §§7.1–7.2 & Thm. 7.21, ISBN `978-0-19-850245-6`,
DOI `10.1093/oso/9780198502456.001.0001`; interior `W^{2,q}_loc ↪ C¹` regularity: D. Gilbarg and
N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, Ch. 9,
Thm. 9.11, DOI `10.1007/978-3-642-61798-0`): for bounded open `Ω : Opens E` (`1 ≤ finrank ℝ E`),
`0 < α, β`, `volume.restrict Ω`-a.e. measurable `g` (`|g| ≤ M` a.e., `0 ≤ M`), and a global
minimizer `u ∈ SBV(Ω)` of `sbvMumfordShahEnergy α β g Ω` with `|u| ≤ M` a.e.,
`(closure (bvApproxDiscontinuitySet Ω u) ∩ Ω) \ bvApproxDiscontinuitySet Ω u` is `ℋ^{d-1}`-null
and `u` admits an a.e. representative `C¹` on `Ω \ closure (bvApproxDiscontinuitySet Ω u)`. -/
@[eval_problem]
theorem de_giorgi_carriero_leaci_mumford_shah_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M)
    {g u : E → ℝ} (hg_meas : AEMeasurable g (volume.restrict (Ω : Set E)))
    (hg_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ M)
    (hu_sbv : MemSBV Ω u)
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |u x| ≤ M)
    (hmin : ∀ v : E → ℝ, sbvMumfordShahEnergy α β g Ω u ≤ sbvMumfordShahEnergy α β g Ω v) :
    μHE[Module.finrank ℝ E - 1]
        ((closure (bvApproxDiscontinuitySet Ω u) ∩ (Ω : Set E)) \
          bvApproxDiscontinuitySet Ω u) = 0 ∧
      ∃ u_reg : E → ℝ,
        (u_reg =ᵐ[volume.restrict (Ω : Set E)] u) ∧
        ContDiffOn ℝ 1 u_reg ((Ω : Set E) \ closure (bvApproxDiscontinuitySet Ω u)) := by
  sorry

end LeanEval.Analysis.DeGiorgiCarrieroLeaciMumfordShahRegularity
