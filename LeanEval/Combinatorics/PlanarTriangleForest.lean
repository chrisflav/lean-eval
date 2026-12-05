import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import EvalTools.Markers

/-!
# Planar Triangle-Forest Vertex-Partition Theorem

A simple graph `G` is a **triangle-forest** if every simple cycle in `G` has length `3`
(equivalently, `G` contains no simple cycle of length `4` or greater, or every biconnected block of
`G` has at most `3` vertices). A finite simple graph `G` is **Wagner-planar** if neither the
complete graph `K_5` nor the complete bipartite graph `K_{3,3}` is a graph minor of `G`; by
Wagner's theorem (1937), this characterizes finite planar simple graphs.

The **planar triangle-forest vertex-partition theorem** (Thomassen 1995, *J. Combin. Theory Ser. B*
65(2): 305–314, Theorem 4.1; independently re-proved via dominating cycles in cubic planar duals)
states that the vertex set of every finite Wagner-planar simple graph partitions into two disjoint
subsets whose induced subgraphs are both triangle-forests.
-/

namespace LeanEval.Combinatorics.PlanarTriangleForest

open SimpleGraph

/-- A family of vertex subsets `B : W → Set V` is a **minor model** of a simple graph `H` on `W`
in a simple graph `G` on `V` if every branch set `B u` is nonempty and induces a connected subgraph
of `G`, distinct vertices have disjoint branch sets, and every edge `H.Adj u v` is witnessed by at
least one edge of `G` between `B u` and `B v`. -/
def IsMinorModel {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- A simple graph `H` is a **minor** of a simple graph `G` if there exists a connected branch-set
minor model of `H` in `G`. -/
def IsMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- A simple graph `G` is **Wagner-planar** if neither `K_5` (`SimpleGraph.completeGraph (Fin 5)`)
nor `K_{3,3}` (`SimpleGraph.completeBipartiteGraph (Fin 3) (Fin 3)`) is a minor of `G`. By Wagner's
theorem (1937), for finite simple graphs this is equivalent to planarity. -/
def IsWagnerPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (completeGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- A simple graph `G` is a **triangle-forest** if every simple cycle in `G` has length `3`
(equivalently, `G` contains no simple cycle of length at least `4`, or every biconnected block has
at most `3` vertices). -/
def IsTriangleForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length = 3

/-- **Planar triangle-forest vertex-partition theorem**: the vertex set of every finite
Wagner-planar simple graph partitions into two disjoint subsets whose induced subgraphs are
triangle-forests (every simple cycle has length `3`). -/
@[eval_problem]
theorem planar_triangle_forest_partition {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsWagnerPlanar G) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      IsTriangleForest (G.induce V₁) ∧ IsTriangleForest (G.induce V₂) := by
  sorry

end LeanEval.Combinatorics.PlanarTriangleForest
