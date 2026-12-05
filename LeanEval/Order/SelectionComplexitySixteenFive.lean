import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Antichain
import Mathlib.Order.Lattice.Nat
import EvalTools.Markers

/-!
# Dörrer et al. (SEA 2025) Lower Bound for $V_5(16)$

This file formalizes the exact comparison-complexity lower bound $V_5(16) \ge 26$ for selecting
the 5th smallest element among 16 unstructured elements, established by J. Dörrer, K. Gendle,
J. Betz, J. von Smercek, A. Steding, and F. Stober (*23rd International Symposium on Experimental
Algorithms (SEA 2025)*, LIPIcs vol. 338, pp. 16:1--16:15, 2025, Table 3).

We state the theorem in Knuth's poset selection-complexity framework via finite binary
pairwise-comparison decision trees (`ComparisonTree`), linear extensions (`IsLinearExtension`),
rank selection (`ComparisonTree.SelectsRank`), and worst-case comparison complexity
`posetSelectionComplexity`: on any finite 16-element partially ordered set `(α, P)` whose carrier
is an antichain, every comparison tree selecting the 5th smallest element has worst-case depth at
least `26`.
-/

namespace LeanEval.Order.SelectionComplexitySixteenFive

universe u

/-- Given types `α` and `P` equipped with binary relations `≤`, a bijection `e : α ≃ P` is a
linear extension of `P` indexed by `α` if for all `i, j : α`, `e i ≤ e j` implies `i ≤ j`. -/
def IsLinearExtension {α P : Type*} [LE α] [LE P] (e : α ≃ P) : Prop :=
  ∀ ⦃i j : α⦄, e i ≤ e j → i ≤ j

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

/-- Worst-case height (maximum root-to-leaf path length) of a comparison tree `T`. -/
def depth {α : Type u} : ComparisonTree α → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

/-- `T` selects the `i`-th smallest element (`1 ≤ i ≤ Fintype.card α`) on `(α, P)`. -/
def SelectsRank {α : Type u} [Fintype α] (P : PartialOrder α) (i : ℕ)
    (T : ComparisonTree α) : Prop :=
  ∃ hi : 1 ≤ i ∧ i ≤ Fintype.card α,
    ∀ e : Fin (Fintype.card α) ≃ α, @IsLinearExtension _ _ _ P.toLE e →
      T.eval (fun x y ↦ decide (e.symm x < e.symm y)) = e ⟨i - 1, by omega⟩

end ComparisonTree

/-- Worst-case comparison complexity $V_i(P)$ of selecting the `i`-th smallest element on a finite
partially ordered set `(α, P)`, defined as the minimum depth of a comparison tree selecting rank
`i` on `(α, P)`. -/
noncomputable def posetSelectionComplexity {α : Type u} [Fintype α]
    (P : PartialOrder α) (i : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.depth ≤ d}

/-- **Dörrer et al. (SEA 2025) lower bound for $V_5(16)$** (J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober, *23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1--16:15, Table 3): on every finite 16-element partially
ordered set `(α, P)` whose carrier is an antichain, selecting the 5th smallest element requires at
least `26` comparisons in the worst case ($26 \le V_5(P)$). -/
@[eval_problem]
theorem doerrer_et_al_posetSelectionComplexity_sixteen_five {α : Type u} [Fintype α]
    (P : PartialOrder α) (hanti : IsAntichain P.le Set.univ) (hcard : Fintype.card α = 16) :
    26 ≤ posetSelectionComplexity P 5 := by
  sorry

end LeanEval.Order.SelectionComplexitySixteenFive
