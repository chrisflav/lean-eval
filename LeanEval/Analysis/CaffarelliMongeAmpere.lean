/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Convex.MongeAmpere.Basic
import EvalTools.Markers

/-!
# Caffarelli Interior Regularity for the Real Monge–Ampère Equation

This file states Caffarelli's interior regularity theorem for Aleksandrov solutions of the real
Monge–Ampère equation `det D²u = f` on a bounded open convex domain `Ω` in a finite-dimensional
real inner product space `E` (`dim E ≥ 1`) with homogeneous Dirichlet boundary data `u = 0` on
`∂Ω`.

Given `u ∈ C(Ω̄)` convex on `Ω` with `u = 0` on `∂Ω` whose Aleksandrov Monge–Ampère measure
`μ_u` (`TauCeti.mongeAmpereMeasure`) satisfies `λ dx ≤ μ_u ≤ Λ dx` on `Ω` for constants
`0 < λ ≤ Λ`:
1. `u` is strictly convex on `Ω`;
2. `u ∈ C¹(Ω)` and `∇ u` is `α`-Hölder continuous on every compact subset `K ⊆ Ω` for some
   `α ∈ (0, 1)`;
3. if `μ_u = f dx` on `Ω` with `f ∈ C^{0,β}(Ω)` (`β ∈ (0, 1)`) taking values in `[λ, Λ]`, then
   `u ∈ C²(Ω)` and the Hessian `fderiv ℝ (∇ u)` is `β`-Hölder continuous on `K`.

## References

* L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation
  and their strict convexity*, Ann. of Math. (2) **131** (1990), no. 1, 129–134,
  DOI `10.2307/1971509`.
* L. A. Caffarelli, *Interior `W^{2,p}` estimates for solutions of the Monge–Ampère equation*,
  Ann. of Math. (2) **131** (1990), no. 1, 135–150, Theorem 2, DOI `10.2307/1971510`.
* L. A. Caffarelli, *Some regularity properties of solutions of Monge Ampère equation*,
  Comm. Pure Appl. Math. **44** (1991), no. 8–9, 965–969, DOI `10.1002/cpa.3160440809`.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, Chapter 3, DOI `10.4171/170`.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications **89**, Birkhäuser, 2016, Chapters 5–6,
  DOI `10.1007/978-3-319-43374-5`.
-/

namespace LeanEval.Analysis.CaffarelliMongeAmpere

open MeasureTheory Set
open scoped ContDiff ENNReal Gradient NNReal

/-- Domain-localized Aleksandrov Monge–Ampère measure `μ_u` of `u : E → ℝ` on `Ω ⊆ E` with
respect to a reference measure `μ`, obtained by extending `u` by `⊤` outside `Ω` and applying
`TauCeti.mongeAmpereMeasure`. -/
noncomputable def mongeAmpereMeasureOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Ω : Set E) (u : E → ℝ) : Measure E :=
  open Classical in
  TauCeti.mongeAmpereMeasure μ fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤

/-- **Caffarelli's Interior Regularity Theorem for the Real Monge–Ampère Equation**:
let `Ω ⊆ E` be a bounded open convex domain in a finite-dimensional real inner product space `E`
of dimension `≥ 1`, let `K ⊆ Ω` be compact, and let `u : E → ℝ` be convex on `Ω`, continuous on
`closure Ω`, and vanish on `frontier Ω`. Suppose the Aleksandrov Monge–Ampère measure `μ_u` of
`u` on `Ω` satisfies
`(volume.restrict Ω).withDensity lam ≤ μ_u ≤ (volume.restrict Ω).withDensity Lam`
for constants `0 < lam ≤ Lam`. Then:
1. `u` is strictly convex on `Ω`;
2. `u` is `C¹` on `Ω` and `∇ u` is `α`-Hölder continuous on `K` for some `α ∈ (0, 1)`;
3. if `μ_u` has a `β`-Hölder continuous density `f` (`β ∈ (0, 1)`) on `Ω` with values in
   `[lam, Lam]`, then `u` is `C²` on `Ω` and the Hessian `fderiv ℝ (∇ u)` is `β`-Hölder continuous
   on `K`. -/
@[eval_problem]
theorem caffarelli_monge_ampere_regularity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω K : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hdir : ∀ x ∈ frontier Ω, u x = 0)
    (hlo : (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal lam) ≤
      mongeAmpereMeasureOn volume Ω u)
    (hhi : mongeAmpereMeasureOn volume Ω u ≤
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal Lam)) :
    StrictConvexOn ℝ Ω u ∧
      (ContDiffOn ℝ 1 u Ω ∧ ∃ (α C : ℝ≥0), α ∈ Ioo 0 1 ∧ HolderOnWith C α (∇ u) K) ∧
      (∀ (f : E → ℝ) (β Cf : ℝ≥0),
        β ∈ Ioo 0 1 → HolderOnWith Cf β f Ω →
        (∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Lam) →
        mongeAmpereMeasureOn volume Ω u =
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (f x)) →
        ContDiffOn ℝ 2 u Ω ∧ ∃ C₂ : ℝ≥0, HolderOnWith C₂ β (fderiv ℝ (∇ u)) K) := by
  sorry

end LeanEval.Analysis.CaffarelliMongeAmpere
