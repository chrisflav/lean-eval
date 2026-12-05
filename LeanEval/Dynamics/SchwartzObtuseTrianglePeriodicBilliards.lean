import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Dynamics.Billiard.PolygonalTable.Trajectory
import EvalTools.Markers

/-!
# Periodic billiard orbits in obtuse triangles up to 100 degrees

Every obtuse Euclidean triangle in the plane whose largest interior angle is at most `100°`
(`5 * π / 9` radians) admits a nonsingular periodic billiard trajectory (R. E. Schwartz, 2009).

This file states the theorem using TauCeti's polygonal billiard table framework
(`TauCeti.PolygonalTable.ofSimplePolygon`, `TauCeti.PolygonalTable.PointsInward`, and
`TauCeti.PolygonalTable.collisionState`) on triangles `T : Affine.Triangle ℝ ℂ`.
-/

namespace LeanEval.Dynamics.SchwartzObtuseTrianglePeriodicBilliards

open TauCeti
open scoped EuclideanGeometry

/-- A planar triangle `T` in `ℂ` is obtuse if one of its interior vertex angles is strictly greater
than `π / 2`. -/
def IsObtuseTriangle (T : Affine.Triangle ℝ ℂ) : Prop :=
  ∃ i : Fin 3, Real.pi / 2 < ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2))

/-- A state `q = (x, v)` of a polygonal billiard table `P` generates a nonsingular periodic
billiard orbit starting from the boundary if `x` lies in the relative interior of a side of `P`,
the outgoing direction `v` points into the interior of `P`, and after some positive number `n` of
collisions avoiding the vertices of `P`, the collision state returns to `q`. -/
def IsPeriodicBoundaryOrbit (P : PolygonalTable) (q : ℂ × Circle) : Prop :=
  q.1 ∈ frontier P.carrier \ P.vertexSet ∧
  P.PointsInward q.1 q.2 ∧
  ∃ n : ℕ, 0 < n ∧
    (∀ k < n, (P.collisionState q (k + 1)).1 ∉ P.vertexSet) ∧
    P.collisionState q n = q

/-- **Schwartz's 100-degree periodic billiard theorem**: every obtuse Euclidean triangle `T` in `ℂ`
whose interior angles are all at most `5 * π / 9` (`100°`) admits a nonsingular periodic billiard
orbit in the polygonal billiard table bounded by `T`. -/
@[eval_problem]
theorem schwartz_obtuse_triangle_hundred_degrees_periodic_billiard
    (T : Affine.Triangle ℝ ℂ) (hobt : IsObtuseTriangle T)
    (hle : ∀ i : Fin 3, ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) ≤ 5 * Real.pi / 9) :
    ∃ q : ℂ × Circle,
      IsPeriodicBoundaryOrbit (PolygonalTable.ofSimplePolygon T.toSimplePolygon) q := by
  sorry

end LeanEval.Dynamics.SchwartzObtuseTrianglePeriodicBilliards
