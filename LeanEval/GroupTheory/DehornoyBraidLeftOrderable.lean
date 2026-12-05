import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import EvalTools.Markers

namespace LeanEval.GroupTheory.DehornoyBraidLeftOrderable

/-!
# Dehornoy's left-orderability theorem for braid groups

A group `G` is **left-orderable** if it admits a linear order that is invariant under left
multiplication (`b₁ < b₂ → a * b₁ < a * b₂`). Patrick Dehornoy proved in 1994 that Artin's braid
group `B_n` on `n` strands is left-orderable for every `n : ℕ`. In particular, `B_n` is
torsion-free, even though `B_n` fails to be bi-orderable for `n ≥ 3`.

The Artin braid group on `n` strands is taken directly from the Tau Ceti project:

* `TauCeti.BraidGroup n` is defined as the Artin–Tits group of the Coxeter matrix of type `A_{n-1}`
  (`PresentedGroup` on `Fin (n - 1)` subject to the distant commutation and adjacent braid
  relations).

`IsLeftOrderable` is defined locally using Mathlib's `LinearOrder` and `MulLeftStrictMono`.

## References

* P. Dehornoy, *Braid groups and left distributive operations*, Trans. Amer. Math. Soc. 345
  (1994), no. 1, 115–150 (DOI: `10.1090/S0002-9947-1994-1214782-4`).
* P. Dehornoy, with I. Dynnikov, D. Rolfsen, and B. Wiest, *Ordering Braids*, Mathematical Surveys
  and Monographs 148, American Mathematical Society, 2008 (ISBN: `978-0-8218-4431-1`).
-/

/-- A group `G` is **left-orderable** if it admits a linear order with strictly monotone left
multiplication (`b₁ < b₂ → a * b₁ < a * b₂`). -/
def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT

/-- **Dehornoy's left-orderability theorem** (Dehornoy 1994): for every `n : ℕ`, Artin's braid
group `TauCeti.BraidGroup n` on `n` strands admits a left-invariant linear order. -/
@[eval_problem]
theorem dehornoy_braid_left_orderable (n : ℕ) :
    IsLeftOrderable (TauCeti.BraidGroup n) := by
  sorry

end LeanEval.GroupTheory.DehornoyBraidLeftOrderable
