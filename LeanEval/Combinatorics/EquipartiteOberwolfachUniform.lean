import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import EvalTools.Markers

namespace LeanEval.Combinatorics.EquipartiteOberwolfachUniform

/-!
# The Complete Equipartite Uniform Oberwolfach Theorem

Let `K_{y; x} = SimpleGraph.completeEquipartiteGraph y x` denote the complete equipartite graph
with `y` parts of size `x`. A uniform `m`-cycle factorization of a graph `G` (for `3 ≤ m`) is a
partition of the edge set of `G` into spanning subgraphs (`m`-cycle factors), each of which is a
vertex-disjoint union of copies of the `m`-cycle `SimpleGraph.cycleGraph m`.

Combining the odd-order uniform Oberwolfach theorem of Alspach, Schellenberg, Stinson, and Wagner
(*J. Combin. Theory Ser. A* **52** (1989), 20–43, Theorem 1) for `x = 1` with Liu's complete
equipartite uniform Oberwolfach theorem (*J. Combin. Theory Ser. A* **101** (2003), 20–34,
Theorem 1.2) for `x ≥ 2`, the complete equipartite graph `completeEquipartiteGraph y x` (`1 ≤ x`,
`2 ≤ y`) admits a uniform `m`-cycle factorization (`3 ≤ m`) if and only if:
1. `m ∣ x * y` (the cycle length divides the number of vertices),
2. `Even (x * (y - 1))` (the graph is even-regular),
3. `y = 2 → Even m` (bipartite graphs contain no odd cycles), and
4. `(x, y, m) ∉ {(2, 3, 3), (6, 3, 3), (2, 6, 3), (6, 2, 6)}` (the four sporadic non-existence
   exceptions: `K_6 - I` with `C_3`-factors, `K_{6,6,6}` with `C_3`-factors, `K_{12} - I` with
   `C_3`-factors, and `K_{6,6}` with `C_6`-factors).
-/

/-- A graph `F : SimpleGraph V` is a spanning **`H`-factor** of `G : SimpleGraph V` (for a pattern
graph `H : SimpleGraph W`) if `F ≤ G` and `V` admits a nonempty pairwise-disjoint partition `P`
such that every edge of `F` lies inside some block `S ∈ P` and every induced subgraph `F.induce S`
is isomorphic to `H`. Requiring `P.Nonempty` prevents vacuous ghost factors on empty vertex types
when `W` is nonempty. -/
def IsHFactor {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
    (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
    ∀ S ∈ P, Nonempty (F.induce S ≃g H)

/-- A graph `G : SimpleGraph V` admits an **`H`-factorization** if there exists a nonempty
pairwise-disjoint set `S` of spanning `H`-factors of `G` whose supremum is `G`. -/
def HasHFactorization {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ S : Set (SimpleGraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = G ∧
    ∀ F ∈ S, IsHFactor G H F

/-- A graph `G : SimpleGraph V` admits a uniform **`m`-cycle factorization** if `3 ≤ m` and `G`
admits a `(SimpleGraph.cycleGraph m)`-factorization. -/
def HasCycleFactorization {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ HasHFactorization G (SimpleGraph.cycleGraph m)

/-- **Complete Equipartite Uniform Oberwolfach Theorem** (combining B. Alspach,
P. J. Schellenberg, D. R. Stinson, and D. Wagner, *The Oberwolfach problem and factors of uniform
odd length cycles*, J. Combin. Theory Ser. A **52** (1989), no. 1, 20–43, Theorem 1,
DOI `10.1016/0097-3165(89)90059-9`, for `x = 1`, and J. Liu, *The equipartite Oberwolfach problem
with uniform tables*, J. Combin. Theory Ser. A **101** (2003), no. 1, 20–34, Theorem 1.2,
DOI `10.1016/s0097-3165(02)00011-0`, for `2 ≤ x`): for `3 ≤ m`, part size `1 ≤ x`, and part count
`2 ≤ y`, `SimpleGraph.completeEquipartiteGraph y x` (`y` parts of size `x`) admits a uniform
`m`-cycle factorization if and only if `m ∣ x * y`, the vertex degree `x * (y - 1)` is even, `m` is
even whenever `y = 2`, and `(x, y, m)` is none of the four sporadic exceptions `(2, 3, 3)`,
`(6, 3, 3)`, `(2, 6, 3)`, or `(6, 2, 6)`. -/
@[eval_problem]
theorem completeEquipartiteGraph_hasCycleFactorization_iff
    {x y m : ℕ} (hm : 3 ≤ m) (hx : 1 ≤ x) (hy : 2 ≤ y) :
    HasCycleFactorization (SimpleGraph.completeEquipartiteGraph y x) m ↔
      m ∣ x * y ∧ Even (x * (y - 1)) ∧ (y = 2 → Even m) ∧
        (x, y, m) ≠ (2, 3, 3) ∧ (x, y, m) ≠ (6, 3, 3) ∧
          (x, y, m) ≠ (2, 6, 3) ∧ (x, y, m) ≠ (6, 2, 6) := by
  sorry

end LeanEval.Combinatorics.EquipartiteOberwolfachUniform
