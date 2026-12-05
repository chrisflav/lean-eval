import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.SpecificGroups.Alternating
import EvalTools.Markers

/-!
# Jones's primitive-cycle theorem

Gareth A. Jones (*Primitive permutation groups containing a cycle*, Bull. Aust. Math. Soc. 89(1),
2014, Corollary 1.3) proved that every finite primitive permutation group `G ≤ Equiv.Perm α`
containing a nontrivial cycle `γ` with at least `3` fixed points (equivalently,
`γ.support.card + 3 ≤ Fintype.card α`) contains the alternating group `alternatingGroup α`.

This removes the primality restriction on the cycle length from Jordan's 1873 prime-cycle theorem
(Wielandt, *Finite Permutation Groups*, Theorem 13.9), using the classification of finite simple
groups via the classification of finite `2`-transitive permutation groups.

Both hypotheses are sharp:
- Weakening `+ 3` to `+ 2` fails for `PGL₂(5)` acting on `ℙ¹(𝔽₅)` (degree `6`), which is
  `2`-transitive (hence primitive), contains a `4`-cycle fixing `2` points, and does not contain
  `A₆`.
- Dropping primitivity fails for the imprimitive wreath product `S₂ ≀ S₃ ≤ S₆`, which acts
  transitively on `6` points, contains a transposition fixing `4` points, and does not contain
  `A₆`.
-/

namespace LeanEval.GroupTheory.JonesPrimitiveCycle

/-- **Jones's primitive-cycle theorem** (G. A. Jones, *Primitive permutation groups containing a
cycle*, Bull. Aust. Math. Soc. 89(1), 2014, Corollary 1.3): every finite primitive permutation
group `G ≤ Equiv.Perm α` containing a nontrivial cycle `γ` with
`γ.support.card + 3 ≤ Fintype.card α` contains `alternatingGroup α`. -/
@[eval_problem]
theorem jones_primitive_cycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 3 ≤ Fintype.card α) :
    alternatingGroup α ≤ G := by
  sorry

end LeanEval.GroupTheory.JonesPrimitiveCycle
