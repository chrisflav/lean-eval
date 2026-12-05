import Mathlib
import EvalTools.Markers

namespace LeanEval.Combinatorics.ThomassenModuloFactor

/-!
# Thomassen's Modulo-`2k` Graph Factor Theorem

For every integer `k ≥ 1`, every `(12 * k - 7)`-edge-connected finite simple graph on an even
number of vertices admits a spanning subgraph in which every vertex has degree congruent to `k`
modulo `2 * k`.

Proved by Carsten Thomassen (2014, *Journal of Combinatorial Theory, Series B* 106, 174–177),
using the modulo-orientation theory of Lovász, Thomassen, Wu, and Zhang (2013, *J. Combin.
Theory Ser. B* 103, 587–598) together with a maximum-cut spanning bipartite subgraph reduction.

The statement requires zero new definitions beyond Mathlib (`SimpleGraph`,
`SimpleGraph.IsEdgeConnected`, `SimpleGraph.neighborSet`, `Nat.card`, `Set.ncard`, `Nat.ModEq`).
-/

/-- **Thomassen's modulo-`2k` factor theorem** (Thomassen 2014, *J. Combin. Theory Ser. B* 106,
174–177): if `k ≥ 1` and `G` is a `(12 * k - 7)`-edge-connected finite simple graph on an even
number of vertices, then `G` has a spanning subgraph `H ≤ G` in which every vertex has degree
congruent to `k` modulo `2 * k`. -/
@[eval_problem]
theorem thomassen_modulo_factor
    {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (Nat.card V))
    (hconn : G.IsEdgeConnected ((12 * k - 7 : ℕ) : ℕ∞)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ k [MOD 2 * k] := by
  sorry

end LeanEval.Combinatorics.ThomassenModuloFactor
