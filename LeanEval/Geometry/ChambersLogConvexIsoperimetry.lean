/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import TauCeti.Analysis.BoundedVariation.Weighted.Basic
import EvalTools.Markers

/-!
# Chambers's Log-Convex Density Isoperimetric Theorem

This file states Gregory R. Chambers's resolution of the log-convex density conjecture
(*Proof of the Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS) **21** (2019), no. 8,
2301–2332, Theorems 1.1 & 1.2):

In any finite-dimensional real inner product space `E` of dimension `n = dim E ≥ 2` equipped
with a radial log-convex density `x ↦ exp (w ‖x‖)` where `w : ℝ → ℝ` is `C³`, even, and convex
on `ℝ`, origin-centered Euclidean balls `Metric.ball 0 r` (`r > 0`) minimize weighted perimeter
among all measurable subsets of equal weighted volume. Moreover, a competitor attains equality
if and only if it agrees almost everywhere with `Metric.ball 0 r` or with a translated ball
`Metric.ball x₀ r` (`x₀ ≠ 0`) contained in a flat plateau `{x | ‖x‖ ≤ r + ‖x₀‖}` on which `w`
is constant and equal to `w 0`.

## Main result

* `chambers_logConvex_ball_isoperimetry`: centered-ball weighted isoperimetry and full equality
  rigidity for `C³`, even, convex radial log-densities `w : ℝ → ℝ` in dimension `2 ≤ dim E`,
  stated directly in terms of TauCeti's canonical `TauCeti.weightedMeasure` and
  `TauCeti.weightedPerimeter` (`TauCeti.Analysis.BoundedVariation.Weighted.Basic`) with weight
  `W(x) = -w ‖x‖` (so that `exp (-W x) = exp (w ‖x‖)`).

## References

* G. R. Chambers, *Proof of the Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS)
  **21** (2019), no. 8, 2301–2332, Theorems 1.1 & 1.2, DOI `10.4171/jems/885`.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, DOI `10.1017/cbo9781139108133`.
-/

namespace LeanEval.Geometry.ChambersLogConvexIsoperimetry

open MeasureTheory Metric Module Set
open scoped symmDiff

/-- A radial log-density `w : ℝ → ℝ` (inducing the density `x ↦ exp (w ‖x‖)`, i.e. the TauCeti
weight `W(x) = -w ‖x‖`) satisfies **centered-ball weighted isoperimetry** at radius `r` in `E` if
`Metric.ball 0 r` minimizes `TauCeti.weightedPerimeter W ⊤` among all measurable subsets of equal
`TauCeti.weightedMeasure W`, with equality if and only if `s` agrees `TauCeti.weightedMeasure W`-a.e.
with `Metric.ball 0 r` or with an off-center ball `Metric.ball x₀ r` (`x₀ ≠ 0`) contained in a flat
plateau `{x | ‖x‖ ≤ r + ‖x₀‖}` where `w` equals `w 0`. -/
def IsRadialBallIsoperimetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (w : ℝ → ℝ) (r : ℝ) : Prop :=
  let W : E → ℝ := fun x => -w ‖x‖
  ∀ s : Set E, MeasurableSet s →
    TauCeti.weightedMeasure W s = TauCeti.weightedMeasure W (ball (0 : E) r) →
    TauCeti.weightedPerimeter W ⊤ (ball (0 : E) r) ≤ TauCeti.weightedPerimeter W ⊤ s ∧
      (TauCeti.weightedPerimeter W ⊤ s = TauCeti.weightedPerimeter W ⊤ (ball (0 : E) r) ↔
        TauCeti.weightedMeasure W (s ∆ ball (0 : E) r) = 0 ∨
          ∃ x₀ : E, x₀ ≠ 0 ∧ TauCeti.weightedMeasure W (s ∆ ball x₀ r) = 0 ∧
            ∀ t ∈ Icc 0 (r + ‖x₀‖), w t = w 0)

/-- **Chambers's Log-Convex Radial Ball Isoperimetric Theorem** (G. R. Chambers, *Proof of the
Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS) **21** (2019), no. 8, 2301–2332,
Theorems 1.1 & 1.2, DOI `10.4171/jems/885`): in any finite-dimensional real inner product space `E` of dimension
`2 ≤ Module.finrank ℝ E`, if `w : ℝ → ℝ` is `C³`, even, and convex on `ℝ`, then for every radius
`r > 0`, origin-centered balls `Metric.ball 0 r` minimize the weighted perimeter
`TauCeti.weightedPerimeter (fun x => -w ‖x‖) ⊤` among all measurable subsets of equal weighted
measure `TauCeti.weightedMeasure (fun x => -w ‖x‖)`, with equality if and only if the competitor
agrees a.e. with `Metric.ball 0 r` or with an off-center ball `Metric.ball x₀ r` (`x₀ ≠ 0`) inside
a flat plateau `{x | ‖x‖ ≤ r + ‖x₀‖}` where `w` is constant and equal to `w 0`. -/
@[eval_problem]
theorem chambers_logConvex_ball_isoperimetry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (heven : Function.Even w) (hwc : ConvexOn ℝ univ w)
    {r : ℝ} (hr : 0 < r) :
    IsRadialBallIsoperimetric E w r := by
  sorry

end LeanEval.Geometry.ChambersLogConvexIsoperimetry
