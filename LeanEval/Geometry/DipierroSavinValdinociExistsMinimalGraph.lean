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
# Existence and Interior Regularity of 2D Nonlocal Minimal Graphs

This file states the existence and interior `C^{1,α}` regularity theorem for two-dimensional
nonlocal `s`-minimal graphs over a bounded open interval `(a, b) ⊆ ℝ` with arbitrary continuous
exterior datum `v : ℝ → ℝ`.

For any `s ∈ (0, 1)`, `a < b`, and continuous `v : ℝ → ℝ`, there exists `u : ℝ → ℝ` agreeing with
`v` outside `(a, b)` that is `C^1` on `(a, b)` and `C^{1,α}` on every compact subinterval
`[d₁, d₂] ⊆ (a, b)` for all `α ∈ (0, 1)`, such that the subgraph `{(x, y) ∈ ℝ² | y < u(x)}` is
locally `s`-minimal in the vertical strip `(a, b) × ℝ`.

## References

* S. Dipierro, O. Savin, and E. Valdinoci, *Graph properties for nonlocal minimal surfaces*,
  Calc. Var. Partial Differential Equations **55** (2016), Art. 86, Theorem 1.1,
  DOI `10.1007/s00526-016-1020-9`.
* L. Lombardini, *Approximation of sets of finite fractional perimeter by smooth sets and
  comparison of local and global s-minimal surfaces*, Interfaces Free Bound. **20** (2018),
  Theorem 1.9, DOI `10.4171/ifb/402`.
* B. Barrios, A. Figalli, and E. Valdinoci, *Bootstrap regularity for integro-differential
  operators and its application to nonlocal minimal surfaces*, Ann. Sc. Norm. Super. Pisa Cl. Sci.
  (5) **13** (2014), DOI `10.2422/2036-2145.201202_007`.
* X. Cabré and M. Cozzi, *A gradient estimate for nonlocal minimal graphs*, Duke Math. J. **168**
  (2019), DOI `10.1215/00127094-2018-0052`.
-/

namespace LeanEval.Geometry.DipierroSavinValdinociExistsMinimalGraph

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The nonlocal `s`-interaction functional `L(A, B)` between two subsets `A` and `B` of a
finite-dimensional real inner product space `E`:
`L(A, B) = ∫⁻ y in B, ∫⁻ x in A, ‖x - y‖ₑ⁻¹ ^ (dim E + s)`. -/
noncomputable def nonlocalInteraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (A B : Set E) : ℝ≥0∞ :=
  ∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)

/-- The localized fractional `s`-perimeter of `E₀` in `Ω`:
`Per_s(E₀, Ω) = L(E₀ ∩ Ω, E₀ᶜ) + L(E₀ \ Ω, E₀ᶜ ∩ Ω)`. -/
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

/-- Local fractional `s`-minimality on an arbitrary (possibly unbounded) domain `Ω`: `E₀` is
null-measurable and is a fractional `s`-perimeter minimizer in every bounded open subset
`K ⊆ Ω`. -/
def IsFractionalLocallyMinimal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (Ω E₀ : Set E) : Prop :=
  NullMeasurableSet E₀ volume ∧
    ∀ K : Set E, IsOpen K → Bornology.IsBounded K → K ⊆ Ω →
      IsFractionalMinimizerOn s K E₀

/-- A real function `u : ℝ → ℝ` is `C^{1,α}` on `S ⊆ ℝ` if it is `C^1` on `S` and its derivative
`derivWithin u S` is `α`-Hölder continuous on `S`. -/
def IsC1AlphaOn (α : ℝ≥0) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 u S ∧ ∃ C : ℝ≥0, HolderOnWith C α (derivWithin u S) S

/-- **Existence and interior smoothness of 2D nonlocal minimal graphs**
(Dipierro–Savin–Valdinoci 2016, *Calc. Var. Partial Differential Equations* **55**, Art. 86,
Theorem 1.1; Lombardini 2018, *Interfaces Free Bound.* **20**, Theorem 1.9;
Barrios–Figalli–Valdinoci 2014, *Ann. Sc. Norm. Super. Pisa Cl. Sci. (5)* **13**;
Cabré–Cozzi 2019, *Duke Math. J.* **168**):
given `0 < s < 1`, `a < b`, and a continuous exterior datum `v : ℝ → ℝ`, there exists a function
`u : ℝ → ℝ` agreeing with `v` outside `(a, b)`, `C^1` on `(a, b)` and `C^{1,α}` on every compact
subinterval `[d₁, d₂] ⊆ (a, b)` for all `α ∈ (0, 1)`, whose subgraph is locally `s`-minimal in the
vertical strip `(a, b) × ℝ`. -/
@[eval_problem]
theorem dipierro_savin_valdinoci_exists_minimal_graph
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {v : ℝ → ℝ} (hv : Continuous v) :
    ∃ u : ℝ → ℝ, (∀ x ∉ Ioo a b, u x = v x) ∧ ContDiffOn ℝ 1 u (Ioo a b) ∧
      (∀ d₁ d₂ : ℝ, a < d₁ → d₁ < d₂ → d₂ < b →
        ∀ α ∈ Ioo (0 : ℝ≥0) 1, IsC1AlphaOn α u (Icc d₁ d₂)) ∧
      IsFractionalLocallyMinimal s (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} := by
  sorry

end LeanEval.Geometry.DipierroSavinValdinociExistsMinimalGraph
