import Mathlib
import EvalTools.Markers

namespace LeanEval.GroupTheory.DiekertLohreyGraphProductEquations

/-!
# Diekert–Lohrey Theorem: Decidability of Equations with Recognisable Constraints over Graph Products of Finite Groups

Given a finite simple graph `Γ` on a vertex type `V` and a family of finite vertex groups
`G : V → Type*`, the graph product `GraphProduct Γ G` is the quotient of the free product
`Monoid.CoprodI G` by all commutators between elements of adjacent vertex groups.

A subset `L` of a group `H` is *recognisable* with respect to a generating family
`P : Group.Generators H ι` if the preimage language `{w : List (ι × Bool) | P.wordProd w ∈ L}`
is regular (`Language.IsRegular`).

Diekert and Lohrey (2008) proved that for any finite graph product of finite groups, the
satisfiability problem for finite systems of equations with constants and recognisable variable
constraints is decidable (`ComputablePred`).
-/

open scoped commutatorElement

/-- Inter-vertex commutator relators in the free product `Monoid.CoprodI G` along edges of `Γ`. -/
def GraphProduct.relators {V : Type*} (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    Set (Monoid.CoprodI G) :=
  {x | ∃ (u v : V) (g : G u) (k : G v),
    Γ.Adj u v ∧ x = ⁅Monoid.CoprodI.of g, Monoid.CoprodI.of k⁆}

/-- The graph product of vertex groups `G` over a simple graph `Γ`: the quotient of the free
product `Monoid.CoprodI G` by the normal closure of all commutators of elements from adjacent
vertex groups. -/
def GraphProduct {V : Type*} (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] : Type _ :=
  Monoid.CoprodI G ⧸ Subgroup.normalClosure (GraphProduct.relators Γ G)
deriving Group, Inhabited

/-- A subset `L : Set H` of a group `H` is *recognisable* with respect to a generating family
`P : Group.Generators H ι` if the preimage language `{w : List (ι × Bool) | P.wordProd w ∈ L}`
of signed words evaluating into `L` is regular (`Language.IsRegular`). -/
def IsRecognisable {H ι : Type*} [Group H] (P : Group.Generators H ι) (L : Set H) : Prop :=
  Language.IsRegular {w : List (ι × Bool) | P.wordProd w ∈ L}

/-- **Diekert–Lohrey Decidability Theorem for Equations over Graph Products of Finite Groups**
(V. Diekert and M. Lohrey, *Word equations over graph products*, Internat. J. Algebra Comput. 18
(2008), no. 3, 493–533):
For any finite simple graph `Γ` on `V`, any family `G : V → Type*` of finite vertex groups, any
finite `Primcodable` generating family `P : Group.Generators (GraphProduct Γ G) ι`, and any finite
collection `L : Fin m → Set (GraphProduct Γ G)` of recognisable subsets, the satisfiability problem
for finite systems of equations with constants from `P` and variable constraints from `L` is
decidable (`ComputablePred`). -/
@[eval_problem]
theorem diekertLohrey_computablePred_exists_solution_recognisable
    {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators (GraphProduct Γ G) ι)
    {m : ℕ} (L : Fin m → Set (GraphProduct Γ G))
    (hL : ∀ j : Fin m, IsRecognisable P (L j)) :
    ComputablePred fun c : List (List ((ι ⊕ ℕ) × Bool)) × List (ℕ × Fin m) ↦
      ∃ σ : ℕ → GraphProduct Γ G,
        (∀ w ∈ c.1, FreeGroup.lift (Sum.elim P.val σ) (FreeGroup.mk w) = 1) ∧
        (∀ p ∈ c.2, σ p.1 ∈ L p.2) := by
  sorry

end LeanEval.GroupTheory.DiekertLohreyGraphProductEquations
