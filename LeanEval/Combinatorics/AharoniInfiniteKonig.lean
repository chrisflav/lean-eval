import Mathlib
import EvalTools.Markers

namespace LeanEval.Combinatorics.AharoniInfiniteKonig

/-!
# Aharoni's Infinite König Duality Theorem

In every bipartite simple graph `G` (of arbitrary cardinality), there exist a matching `M` and a
vertex cover `C` of `G` such that `C` consists of precisely one endpoint chosen from each edge of
`M`.

Conjectured by Paul Erdős and proved by Ron Aharoni (*Journal of the London Mathematical Society*
(2) 29 (1984), no. 1, 1–12, Theorem 1).

The statement requires zero custom definitions beyond Mathlib (`SimpleGraph`,
`SimpleGraph.IsBipartite`, `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.IsMatching`,
`SimpleGraph.IsVertexCover`). For any matching `M : G.Subgraph`, every vertex of `M.verts` is
incident to a unique edge of `M`, so `C ⊆ M.verts` together with
`∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)` expresses that `C` chooses precisely one endpoint from
each edge of `M` and contains no vertices outside `M`.
-/

/-- **Aharoni's infinite König duality theorem** (Aharoni 1984, *J. London Math. Soc.* (2) 29,
no. 1, 1–12, Theorem 1): in every bipartite simple graph `G` (of arbitrary cardinality), there
exist a matching `M` and a vertex cover `C` of `G` such that `C` consists of precisely one
endpoint chosen from each edge of `M`. -/
@[eval_problem]
theorem aharoni_infinite_konig {V : Type*} (G : SimpleGraph V) (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  sorry

end LeanEval.Combinatorics.AharoniInfiniteKonig
