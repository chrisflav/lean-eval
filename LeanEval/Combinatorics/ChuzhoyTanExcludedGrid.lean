import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Set.Card
import EvalTools.Markers

/-!
# Chuzhoy–Tan Polynomial Excluded Grid Theorem

The Excluded Grid Theorem of Robertson and Seymour (1986) asserts that there exists a function `f`
such that every finite graph of treewidth at least `f(r)` contains the `r × r` rectangular grid
graph as a minor. Chekuri and Chuzhoy (2016) established the first polynomial bound
`f(r) = O(r^{98} polylog r)`, later improved by Chuzhoy (2015) to `O(r^{19} polylog r)`.

J. Chuzhoy and Z. Tan (*Towards tight(er) bounds for the excluded grid theorem*, *J. Combin. Theory
Ser. B* **146** (2021), 219–265, Theorem 1.1) proved the sharp bound `f(r) = O(r^9 polylog r)`:
there exist universal constants `C ≥ 1` and `d ≥ 1` such that every finite simple graph `G` with
`treewidth G ≥ C * r^9 * (max 1 (Real.log r))^d` (`r ≥ 1`) contains the `r × r` grid graph
`SimpleGraph.boxProd (SimpleGraph.pathGraph r) (SimpleGraph.pathGraph r)` as a minor.
-/

namespace LeanEval.Combinatorics.ChuzhoyTanExcludedGrid

/-- A family of vertex subsets `B : W → Set V` is a *minor model* of `H` in `G` if every branch
set `B u` is nonempty and induces a connected subgraph of `G`, the branch sets are pairwise
disjoint, and every edge of `H` between `u` and `v` is witnessed by at least one edge of `G`
between `B u` and `B v`. -/
def IsMinorModel {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- A simple graph `H` is a *minor* of a simple graph `G` if there exists a connected branch-set
minor model of `H` in `G`. -/
def IsMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- A pair `(T, X)` is a *tree decomposition* of `G` if `T` is a tree, the bags `X` cover all
vertices and all edges of `G`, and for every vertex `v : V` the set `{t : I | v ∈ X t}` of tree
nodes whose bag contains `v` induces a preconnected (hence connected) subgraph of `T`. -/
def IsTreeDecomposition {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) :
    Prop :=
  T.IsTree ∧ (⋃ t, X t) = Set.univ ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
    (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected)

/-- A tree decomposition `(T, X)` of `G` *has width at most `k`* if every bag `X t` is finite of
cardinality at most `k + 1`. -/
def IsTreeDecompositionOfWidthLe {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (k : ℕ) : Prop :=
  IsTreeDecomposition G T X ∧ ∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k + 1

/-- A simple graph `G` *has treewidth at most `k`* if it admits a tree decomposition of width at
most `k` indexed by a finite tree on `Fin m`. -/
def HasTreewidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Set V),
    IsTreeDecompositionOfWidthLe G T X k

/-- The *treewidth* of a finite simple graph `G` on `Fin n` is the least `k : ℕ` such that `G`
admits a tree decomposition of width at most `k`. -/
noncomputable def treewidth {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | HasTreewidthLe G k}

/-- **Chuzhoy–Tan Polynomial Excluded Grid Theorem** (J. Chuzhoy and Z. Tan, *Towards tight(er)
bounds for the excluded grid theorem*, *J. Combin. Theory Ser. B* **146** (2021), 219–265,
Theorem 1.1, doi:10.1016/j.jctb.2020.09.010): there exist absolute constants `C ≥ 1` and `d ≥ 1`
such that every finite simple graph `G` on `Fin n` whose treewidth satisfies
`C * (r : ℝ) ^ 9 * (max 1 (Real.log (r : ℝ))) ^ d ≤ (treewidth G : ℝ)` (`1 ≤ r`) contains the
`r × r` rectangular grid graph
`SimpleGraph.boxProd (SimpleGraph.pathGraph r) (SimpleGraph.pathGraph r)` as a minor. -/
@[eval_problem]
theorem chuzhoy_tan_excluded_grid :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ 1 ≤ d ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ),
        1 ≤ r →
        C * (r : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (r : ℝ))) ^ d ≤ (treewidth G : ℝ) →
        IsMinor (SimpleGraph.boxProd (SimpleGraph.pathGraph r) (SimpleGraph.pathGraph r)) G := by
  sorry

end LeanEval.Combinatorics.ChuzhoyTanExcludedGrid
