/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import EvalTools.Markers

/-!
# Tamanini's $C^{1,1/2}$ Regularity and Convergence for Perimeter Quasiminimizers

This file states Italo Tamanini's $C^{1,1/2}$ regularity and normal-graph $C^{1,\alpha}$
convergence theorem for perimeter $\omega$-quasiminimizers (Tamanini 1982, 1984; Maggi 2012,
Theorems 21.8 and 26.6):

In any finite-dimensional real inner product space `E` of dimension `2 ≤ dim E`, if `E₀ ⊆ ball 0 R`
(`0 < R`) is a nonempty bounded `C³` domain that is an `ω`-perimeter quasiminimizer (`0 ≤ ω`) on
`⊤`, and `(E_seq h)_{h ∈ ℕ}` is a uniformly bounded sequence (`E_seq h ⊆ ball 0 R`) of
`ω`-perimeter quasiminimizers on `⊤` converging to `E₀` in `L¹` (`volume (E_seq h ∆ E₀) → 0`),
then `(E_seq h)` eventually has essential interior bounded by a `C^{1,1/2}` normal graph over
`frontier E₀` along `TauCeti.outerNormal volume ⊤ E₀`, with graph profiles converging to `0` in
`C^{1,α}` for every `α ∈ (0, 1 / 2)`.

## Main result

* `tamanini_quasiminimizer_c1Half_regularity`: $C^{1,1/2}$ normal-graph regularity and
  $C^{1,\alpha}$ ($\alpha \in (0, 1/2)$) convergence for uniformly bounded sequences of
  $\omega$-perimeter quasiminimizers converging in $L^1$ to a bounded $C^3$ domain.

## References

* I. Tamanini, *Boundaries of Caccioppoli sets with Hölder-continuous normal vector*,
  J. Reine Angew. Math. **334** (1982), 27–39, DOI `10.1515/crll.1982.334.27`.
* I. Tamanini, *Regularity results for almost minimal oriented hypersurfaces in $\mathbb{R}^N$*,
  Quad. Dip. Mat. Univ. Lecce **1** (1984), Theorem 1.9.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Studies in
  Advanced Mathematics **135**, Cambridge University Press, Cambridge, 2012, Theorems 21.8 and
  26.6, ISBN `978-1-107-02103-7`, DOI `10.1017/CBO9781139108133`.
-/

namespace LeanEval.Geometry.TamaniniQuasiminimizerRegularity

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology symmDiff

/-- A set `s ⊆ E` has **locally finite perimeter** in an open set `Ω ⊆ E` with respect to `μ` if
its indicator `s.indicator 1` is locally `μ`-integrable on `Ω` and every compact subset `K ⊆ Ω` is
contained in an open set `U` on which `TauCeti.perimeter μ U s ≠ ∞`. -/
def HasLocallyFinitePerimeterOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Opens E) (s : Set E) : Prop :=
  LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ ∧
    ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
      TauCeti.perimeter μ U s ≠ ∞

/-- A set `s ⊆ E` is a **perimeter `ω`-quasiminimizer** on an open set `Ω ⊆ E` if `0 ≤ ω`, `s` has
locally finite perimeter in `Ω`, and for every ball `closedBall x ρ ⊆ Ω` with `0 < ρ < 1` and every
locally finite perimeter competitor `t` agreeing with `s` almost everywhere on `Ω \ K` for a compact
`K ⊆ ball x ρ`, `P(s; B(x, ρ)) ≤ P(t; B(x, ρ)) + ω ρ ^ n`. -/
def IsPerimeterQuasiminimizerOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ω : ℝ) (Ω : Opens E) (s : Set E) : Prop :=
  0 ≤ ω ∧ HasLocallyFinitePerimeterOn volume Ω s ∧
    ∀ (x : E) (ρ : ℝ), 0 < ρ → ρ < 1 → closedBall x ρ ⊆ Ω →
      ∀ (t : Set E) (K : Set E), HasLocallyFinitePerimeterOn volume Ω t →
        IsCompact K → K ⊆ ball x ρ → volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 →
        TauCeti.perimeter volume ⟨ball x ρ, isOpen_ball⟩ s ≤
          TauCeti.perimeter volume ⟨ball x ρ, isOpen_ball⟩ t +
            ENNReal.ofReal (ω * ρ ^ Module.finrank ℝ E)

/-- A set `E₀ ⊆ E` is a **bounded `C³` domain** if it is open, bounded, has locally finite perimeter
on `⊤`, and every boundary point `x₀ ∈ frontier E₀` admits an open neighborhood `U` and a `C³`
defining function `φ : E → ℝ` with `fderiv ℝ φ x₀ ≠ 0`, `E₀ ∩ U = {x ∈ U | φ x < 0}`, and
`frontier E₀ ∩ U = {x ∈ U | φ x = 0}`. -/
def IsC3BoundedDomain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (E₀ : Set E) : Prop :=
  IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
    ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 3 φ ∧
      fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
      frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0}

/-- Intrinsic tangential `C^{1,α}` regularity on a subset `M ⊆ E`: `v` admits a Fréchet derivative
`dv x` within `M` at every `x ∈ M`, and `v`, `dv`, and the `α`-Hölder difference quotients of `dv`
are uniformly bounded on `M`. -/
def MemC1HolderOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) (α : ℝ) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) : Prop :=
  (∀ x ∈ M, HasFDerivWithinAt v (dv x) M x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ M, |v x| ≤ C ∧ ‖dv x‖ ≤ C) ∧
      ∀ x ∈ M, ∀ y ∈ M, ‖dv x - dv y‖ ≤ C * dist x y ^ α

/-- Intrinsic tangential `C^{1,α}` norm of `(v, dv)` on `M ⊆ E`, given by the sum of the `C⁰`
supremum of `|v|`, the `C⁰` supremum of `‖dv‖`, and the `α`-Hölder seminorm of `dv`. -/
noncomputable def c1HolderNormOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) (α : ℝ) : ℝ :=
  (⨆ x : M, |v x|) + (⨆ x : M, ‖dv x‖) +
    (⨆ p : M × M, ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α)

/-- Normal-graph `C^{1,β}` regularity (`0 < β`) and `C^{1,α}` convergence (`0 < α < β`) of a
sequence `E_seq` toward a set `E₀` along `TauCeti.outerNormal volume ⊤ E₀`. -/
def HasNormalGraphC1HolderConvergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (β : ℝ) (E₀ : Set E) (E_seq : ℕ → Set E) : Prop :=
  0 < β ∧
  ∃ (h₀ : ℕ) (δ : ℝ) (v : ℕ → E → ℝ) (dv : ℕ → E → (E →L[ℝ] ℝ)),
    0 < δ ∧
    (∀ h ≥ h₀, MemC1HolderOn (frontier E₀) β (v h) (dv h) ∧
      ∀ x ∈ frontier E₀, |v h x| < δ) ∧
    (∀ h ≥ h₀,
      frontier (TauCeti.essentialInterior volume (E_seq h)) =
        {x + v h x • TauCeti.outerNormal volume ⊤ E₀ x | x ∈ frontier E₀} ∧
      {y ∈ E₀ | δ ≤ Metric.infDist y (frontier E₀)} ⊆
        TauCeti.essentialInterior volume (E_seq h) ∧
      Disjoint {y ∈ E₀ᶜ | δ ≤ Metric.infDist y (frontier E₀)}
        (TauCeti.essentialInterior volume (E_seq h)) ∧
      (frontier E₀ = ∅ → TauCeti.essentialInterior volume (E_seq h) = E₀) ∧
      ∀ x ∈ frontier E₀, ∀ s ∈ Ioo (-δ) δ,
        x + s • TauCeti.outerNormal volume ⊤ E₀ x ∈
          TauCeti.essentialInterior volume (E_seq h) ↔
          s < v h x) ∧
    ∀ α ∈ Ioo (0 : ℝ) β,
      Tendsto (fun h ↦ c1HolderNormOn (frontier E₀) (v h) (dv h) α) atTop (𝓝 0)

/-- **Tamanini's $C^{1,1/2}$ Perimeter Quasiminimizer Regularity and Convergence Theorem**
(I. Tamanini, *Boundaries of Caccioppoli sets with Hölder-continuous normal vector*,
*J. Reine Angew. Math.* **334** (1982), 27–39, DOI `10.1515/crll.1982.334.27`;
I. Tamanini, *Regularity results for almost minimal oriented hypersurfaces in $\mathbb{R}^N$*,
*Quad. Dip. Mat. Univ. Lecce* **1** (1984), Theorem 1.9;
F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Univ. Press,
2012, Theorems 21.8 and 26.6, DOI `10.1017/CBO9781139108133`):

In any finite-dimensional real inner product space `E` of dimension `2 ≤ Module.finrank ℝ E`, if
`E₀ ⊆ ball 0 R` (`0 < R`) is a nonempty bounded `C³` domain that is an `ω`-perimeter quasiminimizer
(`0 ≤ ω`) on `⊤`, and `(E_seq h)_{h ∈ ℕ}` is a uniformly bounded sequence (`E_seq h ⊆ ball 0 R`) of
`ω`-perimeter quasiminimizers on `⊤` converging to `E₀` in `L¹` (`volume (E_seq h ∆ E₀) → 0`),
then `(E_seq h)` eventually becomes a `C^{1,1/2}` normal graph over `frontier E₀` along
`TauCeti.outerNormal volume ⊤ E₀` converging to `0` in `C^{1,α}` for every `α ∈ (0, 1 / 2)`. -/
@[eval_problem]
theorem tamanini_quasiminimizer_c1Half_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {ω R : ℝ} (hω : 0 ≤ ω) (hR : 0 < R)
    {E₀ : Set E} (hC3 : IsC3BoundedDomain E₀) (hne : E₀.Nonempty) (hE₀_sub : E₀ ⊆ ball 0 R)
    (hE₀_quasi : IsPerimeterQuasiminimizerOn ω ⊤ E₀)
    {E_seq : ℕ → Set E} (hseq_sub : ∀ h, E_seq h ⊆ ball 0 R)
    (hseq_quasi : ∀ h, IsPerimeterQuasiminimizerOn ω ⊤ (E_seq h))
    (hconv : Tendsto (fun h ↦ volume (E_seq h ∆ E₀)) atTop (𝓝 0)) :
    HasNormalGraphC1HolderConvergence (1 / 2) E₀ E_seq := by
  sorry

end LeanEval.Geometry.TamaniniQuasiminimizerRegularity
