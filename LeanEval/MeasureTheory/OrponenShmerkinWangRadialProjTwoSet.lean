import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension
import EvalTools.Markers

/-!
# Orponen–Shmerkin–Wang Higher-Dimensional Two-Set Radial Projection Theorem

This file formalizes the unified higher-dimensional two-set radial projection theorem of
Orponen–Shmerkin–Wang (2024), combined with Marstrand–Mattila orthogonal projection:

For integers $1 \le k < d$ and Borel measurable subsets $X, Y \subseteq \mathbb{R}^d$ with
$X \neq \emptyset$ and $\max(\dim_H X, \dim_H Y) > k$, the spherical radial projections
$\pi^x(Y \setminus \{x\}) = \{\|y - x\|^{-1}(y - x) \mid y \in Y \setminus \{x\}\} \subseteq
S^{d - 1}$ satisfy
$$\sup_{x \in X} \dim_H(\pi^x(Y \setminus \{x\})) \ge
  \min(\dim_H X + \dim_H Y - k,\ \dim_H Y,\ k).$$

Here `EuclideanSpace ℝ (Fin d)` carries the Borel σ-algebra (`BorelSpace`), so `MeasurableSet`
means Borel measurability, and `Metric.sphere 0 1` carries the induced Euclidean subtype metric
(which is bi-Lipschitz equivalent to the geodesic metric on $S^{d - 1}$ and preserves `dimH`).
Since every subset of `EuclideanSpace ℝ (Fin d)` has finite Hausdorff dimension at most `d`,
`(dimH X).toReal` and `(dimH Y).toReal` are exact real numbers in `[0, d]`, and the hypothesis
`(k : ℝ≥0∞) < max (dimH X) (dimH Y)` ensures that
`min ((dimH X).toReal + (dimH Y).toReal - k) (min (dimH Y).toReal k) ≥ 0`.

## References

- T. Orponen, P. Shmerkin, and H. Wang, *Kaufman and Falconer estimates for radial projections
  and a continuum version of Beck's theorem*, Geom. Funct. Anal. 34 (2024), no. 1, 164–201,
  https://doi.org/10.1007/s00039-024-00660-3.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, Cambridge, 1995, ISBN 0-521-46576-1,
  https://doi.org/10.1017/cbo9780511623813, Chapter 9.
-/

namespace LeanEval.MeasureTheory.OrponenShmerkinWangRadialProjTwoSet

open scoped ENNReal

/-- The Euclidean radial projection `π^y(x) = ‖x - y‖⁻¹ • (x - y)` on `EuclideanSpace ℝ (Fin d)`
centered at `y`, mapping every `x ≠ y` onto the unit sphere `Metric.sphere 0 1` (and taking
value `0` at `x = y`). -/
noncomputable def radialProj {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x - y‖⁻¹ • (x - y)

/-- The spherical radial projection image `π^y(E \ {y}) ⊆ S^{d - 1}` of a subset `E` of
`EuclideanSpace ℝ (Fin d)` from center `y`, consisting of all unit directions
`‖x - y‖⁻¹ • (x - y)` for `x ∈ E \ {y}`. -/
def radialProjSet {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    ∃ x ∈ E \ {y}, (u : EuclideanSpace ℝ (Fin d)) = radialProj y x}

/-- **Orponen–Shmerkin–Wang two-set higher-dimensional radial projection theorem**
(T. Orponen, P. Shmerkin, and H. Wang, *Kaufman and Falconer estimates for radial projections and
a continuum version of Beck's theorem*, Geom. Funct. Anal. 34 (2024), no. 1, 164–201,
DOI `10.1007/s00039-024-00660-3`, higher-dimensions section; combined with Marstrand–Mattila
orthogonal projection in P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
Cambridge Studies in Advanced Mathematics 44, Cambridge Univ. Press, 1995, ISBN `0-521-46576-1`,
DOI `10.1017/cbo9780511623813`, Ch. 9).

For integers `1 ≤ k < d` and Borel measurable subsets `X, Y` of `EuclideanSpace ℝ (Fin d)` with
`X` nonempty and `(k : ℝ≥0∞) < max (dimH X) (dimH Y)`, the supremum of the Hausdorff dimensions
of the spherical radial projections `radialProjSet x Y` over centers `x ∈ X` satisfies
`ENNReal.ofReal (min ((dimH X).toReal + (dimH Y).toReal - k) (min (dimH Y).toReal k)) ≤
  ⨆ x ∈ X, dimH (radialProjSet x Y)`. -/
@[eval_problem]
theorem orponen_shmerkin_wang_radialProj_twoSet {d k : ℕ} (hk1 : 1 ≤ k) (hk : k < d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hX_ne : X.Nonempty) (hdim : (k : ℝ≥0∞) < max (dimH X) (dimH Y)) :
    ENNReal.ofReal
        (min ((dimH X).toReal + (dimH Y).toReal - k) (min (dimH Y).toReal k)) ≤
      ⨆ x ∈ X, dimH (radialProjSet x Y) := by
  sorry

end LeanEval.MeasureTheory.OrponenShmerkinWangRadialProjTwoSet
