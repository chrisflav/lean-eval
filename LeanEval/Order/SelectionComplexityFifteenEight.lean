import Mathlib.Data.Fintype.Card
import Mathlib.Order.Antichain
import Mathlib.Order.Lattice.Nat
import EvalTools.Markers

/-!
# Exact Lower Bound for Selecting the Median of 15 Elements

This module formalizes the exact comparison lower bound $V_8(15) \ge 27$ for selecting the median
(8th smallest element) of 15 elements in the pairwise comparison model, established by J. Dörrer,
K. Gendle, J. Betz, J. von Smercek, A. Steding, and F. Stober (*23rd International Symposium on
Experimental Algorithms (SEA 2025)*, LIPIcs vol. 338, pp. 16:1–16:15, Table 3).
-/

namespace LeanEval.Order.SelectionComplexityFifteenEight

universe u

/-- A bijection `e : Fin n ≃ α` is a linear extension of a partial order `P` on `α` if
`P.le (e i) (e j)` implies `i ≤ j` for all `i, j : Fin n`. -/
def IsLinearExtension {α : Type u} {n : ℕ} (P : PartialOrder α) (e : Fin n ≃ α) : Prop :=
  ∀ ⦃i j : Fin n⦄, P.le (e i) (e j) → i ≤ j

/-- A finite binary pairwise-comparison decision tree over `α`. -/
inductive ComparisonTree (α : Type u) : Type u where
  /-- Output leaf returning `val`. -/
  | leaf (val : α) : ComparisonTree α
  /-- Internal comparison query comparing `lhs` against `rhs`. -/
  | node (lhs rhs : α) (ltBranch gtBranch : ComparisonTree α) : ComparisonTree α
  deriving DecidableEq, Repr

namespace ComparisonTree

/-- Evaluates a comparison tree `T` under a Boolean comparison oracle `lt : α → α → Bool`. -/
def eval {α : Type u} : ComparisonTree α → (α → α → Bool) → α
  | .leaf val, _ => val
  | .node lhs rhs l r, lt => if lt lhs rhs then l.eval lt else r.eval lt

/-- The worst-case comparison depth (height) of a comparison tree `T`. -/
def depth {α : Type u} : ComparisonTree α → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

/-- A comparison tree `T` selects the `i`-th smallest element (`1 ≤ i ≤ |α|`) on the finite
poset `(α, P)` if for every linear extension `e : Fin |α| ≃ α` of `P`, evaluating `T` with the
strict-order oracle `fun x y ↦ decide (e.symm x < e.symm y)` returns `e ⟨i - 1, _⟩`. -/
def SelectsRank {α : Type u} [Fintype α] (P : PartialOrder α) (i : ℕ)
    (T : ComparisonTree α) : Prop :=
  ∃ hi : 1 ≤ i ∧ i ≤ Fintype.card α,
    ∀ e : Fin (Fintype.card α) ≃ α, IsLinearExtension P e →
      T.eval (fun x y ↦ decide (e.symm x < e.symm y)) = e ⟨i - 1, by omega⟩

end ComparisonTree

/-- The worst-case comparison complexity `V_i(P)` of selecting the `i`-th smallest element on a
finite partially ordered set `(α, P)`, defined as the minimum depth of a comparison tree selecting
rank `i` on `(α, P)`. -/
noncomputable def posetSelectionComplexity {α : Type u} [Fintype α] (P : PartialOrder α) (i : ℕ) :
    ℕ :=
  sInf {d : ℕ | ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.depth ≤ d}

/-- **Dörrer et al. (SEA 2025) lower bound for $V_8(15)$** (J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober, *23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1–16:15, Table 3): on every finite 15-element partially
ordered set `(α, P)` whose carrier is an antichain, selecting the median (8th smallest element)
requires at least 27 pairwise comparisons in the worst case (`27 ≤ V_8(P)`). -/
@[eval_problem]
theorem doerrer_et_al_posetSelectionComplexity_fifteen_eight {α : Type u} [Fintype α]
    (P : PartialOrder α) (hanti : IsAntichain P.le Set.univ) (hcard : Fintype.card α = 15) :
    27 ≤ posetSelectionComplexity P 8 := by
  sorry

end LeanEval.Order.SelectionComplexityFifteenEight
