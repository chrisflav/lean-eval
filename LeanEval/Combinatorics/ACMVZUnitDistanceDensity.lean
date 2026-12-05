import Mathlib
import EvalTools.Markers

/-!
# The Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki Upper Bound for Planar Unit-Distance-Free Sets

Leo Moser (1966) asked for the supremum `m₁` of the upper density of a Lebesgue measurable subset
`A ⊆ ℝ²` avoiding unit distances (no two points `x, y ∈ A` at Euclidean distance `1`), and Paul
Erdős conjectured that `m₁ < 1 / 4`.

Successive upper bounds came from Moser's 7-vertex spindle (`m₁ ≤ 2 / 7 ≈ 0.2857`), Oliveira and
Vallentin (`0.2684`, 2010), and Keleti, Matolcsi, de Oliveira Filho, and Ruzsa (`0.2588`, 2016).
In 2023/2024, Gergely Ambrus, Adrián Csiszárik, Máté Matolcsi, Dániel Varga, and Pál Zsámboki
proved that every Lebesgue measurable unit-distance-free subset of the plane has upper density at
most `0.2470 = 247 / 1000`, resolving Erdős's conjecture in the affirmative.

## References

* G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga, P. Zsámboki,
  *The density of planar sets avoiding unit distances*,
  Mathematical Programming 207 (2024), 303–327 (published online 2023),
  `doi:10.1007/s10107-023-02012-9`, `arXiv:2207.14179`.
* T. Keleti, M. Matolcsi, F. M. de Oliveira Filho, I. Z. Ruzsa,
  *Better bounds for planar sets avoiding unit distances*,
  Discrete & Computational Geometry 55 (2016), 642–661,
  `doi:10.1007/s00454-015-9751-5`.
* D. G. Larman, C. A. Rogers,
  *The realization of distances within sets in Euclidean space*,
  Mathematika 19 (1972), 1–24,
  `doi:10.1112/s0025579300004903`.
-/

namespace LeanEval.Combinatorics.ACMVZUnitDistanceDensity

open MeasureTheory

/-- A subset `A ⊆ ℝ²` is **unit-distance-free** if no two points of `A` lie at Euclidean
distance `1`. -/
def IsUnitDistFree (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1

/-- The **upper density** of a subset `A ⊆ ℝ²` with respect to centered open Euclidean discs
`B(0, r)`, defined as `limsup_{r → ∞} vol(A ∩ B(0, r)) / vol(B(0, r))`. -/
noncomputable def upperDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup
    (fun r : ℝ =>
      (volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal)
    Filter.atTop

/-- **Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki (2023/2024).**
Every Lebesgue measurable (`NullMeasurableSet · volume`) unit-distance-free subset `A ⊆ ℝ²` has
upper density at most `247 / 1000` (in particular strictly less than `1 / 4`, settling Erdős's
conjecture `m₁ < 1 / 4`). -/
@[eval_problem]
theorem acmvz_unit_distance_density
    (A : Set (EuclideanSpace ℝ (Fin 2)))
    (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) :
    upperDensity A ≤ (247 : ℝ) / 1000 := by
  sorry

end LeanEval.Combinatorics.ACMVZUnitDistanceDensity
