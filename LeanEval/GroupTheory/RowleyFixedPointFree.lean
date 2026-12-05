import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Solvable
import EvalTools.Markers

namespace LeanEval.GroupTheory.RowleyFixedPointFree

/-!
# Rowley's fixed-point-free automorphism theorem

Every finite group `G` admitting a fixed-point-free automorphism `α : MulAut G`
(meaning `∀ g : G, α g = g → g = 1`, expressed via Mathlib's
`MonoidHom.FixedPointFree`) is solvable.

Proved by Peter Rowley in 1995 (*Finite groups admitting a fixed-point-free
automorphism group*, J. Algebra **174** (1995), 724–727) using the
Classification of Finite Simple Groups. Unlike Thompson's 1959 theorem for
prime-order automorphisms (which yields nilpotency), no restriction on the
order of `α` or coprimality with `|G|` is assumed. The finiteness hypothesis
`[Finite G]` is essential: swapping the two generators of the free group on two
letters gives a fixed-point-free involutive automorphism of a non-solvable
infinite group.

The statement requires zero custom definitions beyond Mathlib's `MulAut`,
`MonoidHom.FixedPointFree`, `Group.IsSolvable`, and `Finite`.
-/

/-- **Rowley's fixed-point-free automorphism theorem.** Every finite group `G`
admitting a fixed-point-free automorphism `α : MulAut G` is solvable. -/
@[eval_problem]
theorem isSolvable_of_fixedPointFree_mulAut {G : Type*} [Group G] [Finite G]
    (α : MulAut G) (hα : MonoidHom.FixedPointFree α) : Group.IsSolvable G := by
  sorry

end LeanEval.GroupTheory.RowleyFixedPointFree
