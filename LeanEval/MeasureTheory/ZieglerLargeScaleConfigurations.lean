import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Thickening
import EvalTools.Markers

/-!
# Ziegler's Large-Scale Euclidean Configuration Theorem

This file formalizes Tamar Ziegler's large-scale Euclidean configuration theorem
(T. Ziegler, *J. Anal. Math.* **99** (2006), no. 1, 249–266, Theorem 1.1): for every dimension
$d \ge 2$, every closed subset $E \subset \mathbb{R}^d$ of positive upper Lebesgue density, and
every finite point configuration $V \subset \mathbb{R}^d$, there exists a threshold scale
$l_0 > 0$ such that for every $l > l_0$ and every $\delta > 0$, the open $\delta$-neighborhood
$E_\delta$ of $E$ contains a subset $S$ Euclidean congruent to $l V$.

## References

- T. Ziegler, *Nilfactors of $\mathbb{R}^m$-actions and configurations in sets of positive upper
  density in $\mathbb{R}^m$*, J. Anal. Math. **99** (2006), no. 1, 249–266,
  https://doi.org/10.1007/bf02789447 (arXiv:math/0505276).
- H. Furstenberg, Y. Katznelson, and B. Weiss, *Ergodic theory and configurations in sets of
  positive density*, Mathematics of Ramsey Theory, Algorithms and Combinatorics **5**, Springer,
  1990, 184–198, https://doi.org/10.1007/978-3-642-72905-8_13.
-/

namespace LeanEval.MeasureTheory.ZieglerLargeScaleConfigurations

open scoped ENNReal

/-- The axis-aligned closed cube `[-R, R]^d` in `ℝ^d`. -/
def closedCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-R) R}

/-- The upper Lebesgue density
`limsup_{R → ∞} volume (E ∩ [-R, R]^d) / (2 * R)^d` of a subset `E ⊆ ℝ^d`. -/
noncomputable def upperLebesgueDensity (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  Filter.limsup
    (fun R : ℝ ↦ MeasureTheory.volume (E ∩ closedCube d R) / ENNReal.ofReal ((2 * R) ^ d))
    Filter.atTop

/-- A subset `E ⊆ ℝ^d` has positive upper Lebesgue density if `upperLebesgueDensity d E > 0`. -/
def HasPositiveUpperLebesgueDensity (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < upperLebesgueDensity d E

/-- Two subsets `A, B ⊆ ℝ^d` are Euclidean congruent if there exists a global isometric equivalence
of `ℝ^d` mapping `A` onto `B`. -/
def IsEuclideanCongruent {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d), f '' A = B

/-- **Ziegler's large-scale Euclidean configuration theorem** (T. Ziegler, *Nilfactors of
$\mathbb{R}^m$-actions and configurations in sets of positive upper density in $\mathbb{R}^m$*,
*J. Anal. Math.* **99** (2006), no. 1, 249–266, Theorem 1.1): for every dimension `d ≥ 2`, every
closed subset `E ⊆ ℝ^d` of positive upper Lebesgue density, and every finite point configuration
`V ⊆ ℝ^d`, there exists a threshold scale `l₀ > 0` such that for every `l > l₀` and every `δ > 0`,
the open `δ`-neighborhood `Metric.thickening δ E` contains a subset `S` Euclidean congruent to
`l • V`. -/
@[eval_problem]
theorem ziegler_large_scale_configurations
    {d : ℕ} (hd : 2 ≤ d) {E : Set (EuclideanSpace ℝ (Fin d))} (hE_closed : IsClosed E)
    (hE_dens : HasPositiveUpperLebesgueDensity d E)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : V.Finite) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
      ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ Metric.thickening δ E ∧
          IsEuclideanCongruent S ((l • ·) '' V) := by
  sorry

end LeanEval.MeasureTheory.ZieglerLargeScaleConfigurations
