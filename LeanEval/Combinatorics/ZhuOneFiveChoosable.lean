import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic
import EvalTools.Markers

namespace LeanEval.Combinatorics.ZhuOneFiveChoosable

/-!
# Zhu's `(1, 5)`-Choosability Theorem

Every finite simple graph without isolated edges (connected components isomorphic to `K₂`, often
called a *nice graph*) is total-weight `(1, 5)`-choosable over `ℝ`: for every assignment of a
nonempty finite list of real numbers to each vertex and a finite list of at least `5` real numbers
to each edge, one can choose weights from the respective lists so that adjacent vertices have
distinct total weighted degrees (the sum of the vertex weight and all incident edge weights).

Total-weight `(k, k')`-choosability was introduced by T.-L. Wong and X. Zhu (*J. Graph Theory*
**66** (2011), 198–212), following the edge-weight choosability framework of T. Bartnicki,
J. Grytczuk, and S. Niwczyk (*J. Graph Theory* **60** (2009), 242–256). After L. Cao established
the first universal constant `(1, 17)`, X. Zhu proved that every nice graph is `(1, 5)`-choosable
(*J. Combin. Theory Ser. B* **157** (2022), 524–551).
-/

open SimpleGraph

/-- A *total weighting* of a simple graph `G` with weights in `M` assigns a weight to every vertex
and every edge of `G`. -/
@[ext]
structure TotalWeighting {V : Type*} (G : SimpleGraph V) (M : Type*) where
  /-- The weight assigned to each vertex. -/
  vertex : V → M
  /-- The weight labeling on edges. -/
  edge : G.EdgeLabeling M

/-- The *total weighted degree* of a vertex `v` under a total weighting `ω`: the sum of the weight
of `v` and the weights of all edges incident to `v`. -/
def TotalWeighting.weightedDegree {V M : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [AddCommMonoid M] (ω : TotalWeighting G M) (v : V) : M :=
  ω.vertex v +
    ∑ w ∈ (G.neighborFinset v).attach, ω.edge.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2)

/-- A total weighting `ω` is *vertex-coloring* (or *neighbor-sum distinguishing*) if adjacent
vertices of `G` receive distinct total weighted degrees. -/
def TotalWeighting.IsVertexColoring {V M : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [AddCommMonoid M] (ω : TotalWeighting G M) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v

/-- A total weighting `ω` is *chosen from the lists* `(L_V, L_E)` if every vertex and edge receives
a weight from its assigned finite list. -/
def TotalWeighting.IsFromLists {V M : Type*} {G : SimpleGraph V} (ω : TotalWeighting G M)
    (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) : Prop :=
  (∀ v, ω.vertex v ∈ L_V v) ∧ ∀ e, ω.edge e ∈ L_E e

/-- A finite simple graph `G` admits a *total list weighting* from `(L_V, L_E)` if there exists a
vertex-coloring total weighting chosen from those lists. -/
def HasTotalListWeighting {V M : Type*} (G : SimpleGraph V) [Finite V] [AddCommMonoid M]
    (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ ω : TotalWeighting G M, ω.IsFromLists L_V L_E ∧ ω.IsVertexColoring

/-- A finite simple graph `G` is *total-weight `(a, b)`-choosable* over `M` if every vertex-list
assignment of size at least `a` and edge-list assignment of size at least `b` admits a
vertex-coloring total weighting. -/
def IsTotalListChoosable {V : Type*} (G : SimpleGraph V) [Finite V] (M : Type*) [AddCommMonoid M]
    (a b : ℕ) : Prop :=
  ∀ (L_V : V → Finset M) (L_E : G.edgeSet → Finset M),
    (∀ v, a ≤ (L_V v).card) → (∀ e, b ≤ (L_E e).card) → HasTotalListWeighting G L_V L_E

/-- A simple graph `G` has *no isolated edge* (equivalently, no `K₂` connected component) if no
connected component of `G` is isomorphic to the complete graph `K₂` on `Fin 2`. -/
def HasNoIsolatedEdge {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)))

/-- **Zhu's `(1, 5)`-Choosability Theorem** (X. Zhu, *Every nice graph is `(1, 5)`-choosable*,
*J. Combin. Theory Ser. B* **157** (2022), 524–551): every finite simple graph without isolated
edges is total-weight `(1, 5)`-choosable over `ℝ`. -/
@[eval_problem]
theorem zhu_one_five_choosable {V : Type*} [Finite V] (G : SimpleGraph V)
    (hno : HasNoIsolatedEdge G) :
    IsTotalListChoosable G ℝ 1 5 := by
  sorry

end LeanEval.Combinatorics.ZhuOneFiveChoosable
