import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import EvalTools.Markers

namespace LeanEval.Combinatorics.KeuschOneTwoThree

/-!
# Keusch's 1–2–3 Theorem

Every finite simple graph without isolated edges (connected components isomorphic to `K₂`) admits a
vertex-coloring `3`-edge-weighting: an assignment of weights from `{1, 2, 3}` to the edges such
that adjacent vertices receive distinct sums of incident edge weights.

This was conjectured by M. Karoński, T. Łuczak, and A. Thomason (*J. Combin. Theory Ser. B* **91**
(2004), 151–157) and proved by R. Keusch (*J. Combin. Theory Ser. B* **166** (2024), 183–202).
-/

open SimpleGraph

/-- The *weighted degree* of a vertex `v` under an edge labeling `ω : G.EdgeLabeling M` into an
additive commutative monoid `M`: the sum of the weights of all edges incident to `v`. -/
def weightedDegree {V M : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) (v : V) : M :=
  ∑ w ∈ (G.neighborFinset v).attach, ω.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2)

/-- An edge labeling `ω : G.EdgeLabeling M` is *vertex-coloring* (or *neighbor-sum
distinguishing*) if adjacent vertices of `G` receive distinct weighted degrees. -/
def IsVertexColoring {V M : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → weightedDegree ω u ≠ weightedDegree ω v

/-- An edge labeling `ω : G.EdgeLabeling ℕ` is a *`k`-weighting* if every edge receives a weight
in `{1, ..., k}`. -/
def IsKWeighting {V : Type*} {G : SimpleGraph V} (ω : G.EdgeLabeling ℕ) (k : ℕ) : Prop :=
  ∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ k

/-- A finite simple graph `G` *admits a vertex-coloring `k`-weighting* if there exists an edge
weighting `ω : G.EdgeLabeling ℕ` taking values in `{1, ..., k}` whose induced weighted degrees
form a proper vertex coloring of `G`. -/
def HasVertexColoringWeighting {V : Type*} (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ ω : G.EdgeLabeling ℕ, IsKWeighting ω k ∧ IsVertexColoring ω

/-- A simple graph `G` has *no isolated edge* (equivalently, no `K₂` connected component) if no
connected component of `G` is isomorphic to the complete graph `K₂` on `Fin 2`. -/
def HasNoIsolatedEdge {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)))

/-- **Keusch's 1–2–3 Theorem** (R. Keusch, *A solution to the 1–2–3 conjecture*,
*J. Combin. Theory Ser. B* **166** (2024), 183–202): every finite simple graph without isolated
edges admits a vertex-coloring `3`-edge-weighting. -/
@[eval_problem]
theorem keusch_one_two_three {V : Type*} [Finite V] (G : SimpleGraph V)
    (hno : HasNoIsolatedEdge G) :
    HasVertexColoringWeighting G 3 := by
  sorry

end LeanEval.Combinatorics.KeuschOneTwoThree
