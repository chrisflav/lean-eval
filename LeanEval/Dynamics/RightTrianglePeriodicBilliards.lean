import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Dynamics.Billiard.PolygonalTable.Trajectory
import EvalTools.Markers

/-!
# Periodic billiard orbits in right triangles

Every right Euclidean triangle in the plane admits nonsingular periodic billiard orbits whose
boundary reflection points are dense in its perimeter.

This file states the theorem using TauCeti's polygonal billiard table framework
(`TauCeti.PolygonalTable.ofSimplePolygon`, `TauCeti.PolygonalTable.PointsInward`, and
`TauCeti.PolygonalTable.collisionState`) on triangles `T : Affine.Triangle ℝ ℂ`.
-/

namespace LeanEval.Dynamics.RightTrianglePeriodicBilliards

open TauCeti
open scoped RealInnerProductSpace

/-- A planar triangle `T` in `ℂ` is a right triangle if at some vertex its two emanating edge
vectors are orthogonal with respect to the real inner product on `ℂ`. -/
def IsRightTriangle (T : Affine.Triangle ℝ ℂ) : Prop :=
  ∃ i : Fin 3, ⟪T.points (i + 1) - T.points i, T.points (i + 2) - T.points i⟫ = 0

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

/-- **Periodic billiard orbits in right triangles**: for every right Euclidean triangle `T` in `ℂ`,
the boundary reflection points of nonsingular periodic billiard orbits of the polygonal billiard
table bounded by `T` are dense in its perimeter. -/
@[eval_problem]
theorem right_triangle_periodic_billiard_orbits_dense
    (T : Affine.Triangle ℝ ℂ) (hright : IsRightTriangle T) :
    closure {x : ℂ | ∃ v : Circle,
      IsPeriodicBoundaryOrbit (PolygonalTable.ofSimplePolygon T.toSimplePolygon) (x, v)} =
      frontier (PolygonalTable.ofSimplePolygon T.toSimplePolygon).carrier := by
  sorry

end LeanEval.Dynamics.RightTrianglePeriodicBilliards
