import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.List.FinRange
import EvalTools.Markers

/-!
# Chudnovsky–Scott–Seymour Shortest Odd Hole Theorem

An *odd hole* in a simple graph `G` is an induced cycle of odd length at least `5`, i.e., a graph
embedding `SimpleGraph.cycleGraph m ↪g G` for an odd integer `m ≥ 5`.

Chudnovsky, Scott, and Seymour (*ACM Transactions on Algorithms* 17 (2021), no. 2, Art. 13, 1–21)
proved that finding a shortest odd hole in a finite simple graph can be solved in polynomial time
(specifically, in `O(|V(G)|^14)` time). Equivalently, under polynomial-time self-reducibility, the
decision language `oddHoleLeLanguage` of pairs `(G, k)` such that `G` contains an odd hole of
length at most `k` belongs to the deterministic polynomial-time class `P`, formalized here via
Mathlib's multi-stack Turing machine model `Turing.TM2ComputableInPolyTime`.
-/

namespace LeanEval.Combinatorics.ShortestOddHole

/-- Finite simple graphs on `Fin n`, bundled with their vertex count `n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Canonical row-major `n × n` adjacency-matrix bit-string encoding of a finite simple graph
`I = ⟨n, G⟩ : FinGraph`. -/
noncomputable def encodeFinGraph (I : FinGraph) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

/-- Disjoint-sum list encoding of pairs `(a, b) : α × β`, tagging symbols of `ea a` with `Sum.inl`
followed by symbols of `eb b` with `Sum.inr` (matching `Computability.encodingProd`). -/
def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

/-- Deterministic polynomial-time decision class (`P`) relative to a list encoding `ea` in Mathlib's
multi-stack Turing machine model (`Turing.FinTM2`): a language `L : Set α` belongs to `InP ea` if
it admits a Boolean indicator computable in polynomial time. -/
def InP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
    Nonempty (Turing.TM2ComputableInPolyTime ea Computability.encodeBool d)

/-- Decision language of pairs `(I, k) : FinGraph × ℕ` such that the finite simple graph `I.2`
contains an odd hole (an induced cycle of odd length at least `5`) of length at most `k`. -/
def oddHoleLeLanguage : Set (FinGraph × ℕ) :=
  {p : FinGraph × ℕ | ∃ m ≤ p.2, Odd m ∧ 5 ≤ m ∧ Nonempty (SimpleGraph.cycleGraph m ↪g p.1.2)}

/-- **Chudnovsky–Scott–Seymour Shortest Odd Hole Theorem** (M. Chudnovsky, A. Scott, and
P. Seymour, *ACM Trans. Algorithms* 17 (2021), no. 2, Art. 13, 1–21): under the canonical product
encoding pairing the row-major adjacency matrix `encodeFinGraph` with `Computability.unaryEncodeNat`,
deciding whether a finite simple graph contains an odd hole of length at most `k` belongs to `P`. -/
@[eval_problem]
theorem chudnovskyScottSeymour_inP_oddHoleLeLanguage :
    InP (encodeProdList encodeFinGraph Computability.unaryEncodeNat) oddHoleLeLanguage := by
  sorry

end LeanEval.Combinatorics.ShortestOddHole
