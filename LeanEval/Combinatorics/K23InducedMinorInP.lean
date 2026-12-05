import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.List.FinRange
import EvalTools.Markers

/-!
# Polynomial-Time Detection of $K_{2,3}$ as an Induced Minor

A simple graph `H` is an *induced minor* of a simple graph `G` if `H` can be obtained from `G` by
deleting vertices and contracting edges—equivalently, if `G` admits pairwise disjoint, nonempty,
connected vertex subsets (`branch sets`) indexed by the vertices of `H` such that two distinct
vertices of `H` are adjacent if and only if at least one edge of `G` connects their branch sets.

While deciding whether a fixed graph `H` is an induced minor of an input graph `G` is
$\mathrm{NP}$-complete for many small graphs `H` (Fellows–Kratochvíl–Middendorf–Pfeiffer, 1995),
Dallard, Dumas, Hilaire, Milanič, Perez, and Trotignon (IWOCA 2024; full version with Bousquet in
*Journal of Computer and System Sciences* 157 (2026), 103738) proved that deciding whether a finite
simple graph contains the complete bipartite graph $K_{2,3}$ as an induced minor—equivalently,
deciding whether every minimal separator has independence number at most `2`—belongs to $\mathrm{P}$.
-/

namespace LeanEval.Combinatorics.K23InducedMinorInP

/-- A family of vertex subsets `B : W → Set V` is an *induced minor model* of `H` in `G` if
every branch set `B u` is nonempty and induces a connected subgraph of `G`, the branch sets are
pairwise disjoint, and for all distinct `u ≠ v`, `H.Adj u v` holds if and only if some edge of `G`
connects `B u` to `B v`. -/
def IsInducedMinorModel {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    Prop :=
  (∀ u, (B u).Nonempty) ∧
    (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, u ≠ v → (H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

/-- A simple graph `H` is an *induced minor* of `G` if there exists an induced minor model of `H`
in `G`. -/
def IsInducedMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsInducedMinorModel H G B

/-- The type of finite simple graphs on canonical vertex sets `Fin n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Canonical row-major $n \times n$ adjacency-matrix bit-string encoding of a finite simple graph
`I = ⟨n, G⟩ : FinGraph`. -/
noncomputable def encodeFinGraph (I : FinGraph) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

/-- Deterministic polynomial-time computability ($\mathrm{FP}_{e_\alpha, e_\beta}$): a map
`f : α → β` is computable in polynomial time relative to `(ea, eb)` if there exists a multi-stack
Turing machine (`Turing.FinTM2`) computing `f` within a polynomial step bound. -/
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- Deterministic polynomial-time decision class ($\mathrm{P}_{e_\alpha}$): a language `L : Set α`
belongs to $\mathrm{P}$ relative to `ea` if it admits a polynomial-time computable Boolean
indicator. -/
def InP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolyTime ea Computability.encodeBool d

/-- Decision language of finite simple graphs containing $K_{2,3}$ as an induced minor. -/
def k23InducedMinorLanguage : Set FinGraph :=
  {I : FinGraph | IsInducedMinor (completeBipartiteGraph (Fin 2) (Fin 3)) I.2}

/-- **Dallard–Dumas–Hilaire–Milanič–Perez–Trotignon $K_{2,3}$-Induced-Minor Detection Theorem**
(C. Dallard, M. Dumas, C. Hilaire, M. Milanič, A. Perez, and N. Trotignon, *IWOCA 2024*, LNCS
14764, pp. 151–164; N. Bousquet, C. Dallard, M. Dumas, C. Hilaire, M. Milanič, A. Perez, and
N. Trotignon, *J. Comput. System Sci.* 157 (2026), 103738): under the canonical row-major
adjacency-matrix encoding `encodeFinGraph` on `FinGraph`, deciding whether a finite simple graph
contains $K_{2,3}$ as an induced minor belongs to deterministic polynomial time (`InP`). -/
@[eval_problem]
theorem dallard_k23_induced_minor_in_p :
    InP encodeFinGraph k23InducedMinorLanguage := by
  sorry

end LeanEval.Combinatorics.K23InducedMinorInP
