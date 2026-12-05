import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.PrimeCounting
import EvalTools.Markers

/-!
# The Murty–Srinivasan Criterion for Artin's Primitive Root Conjecture

This module states the Murty–Srinivasan sufficient condition for Artin's primitive root
conjecture: if `a : ℤ` satisfies `a ≠ -1` and `¬ IsSquare a`, and the order-reciprocal
summatory function
\[
  S_a(x) := \sum_{\substack{p < x \\ p \nmid a}} \frac{1}{\mathrm{ord}_p(a)}
\]
satisfies $S_a(x) = O(x^{1/4})$ as $x \to \infty$, then `a` is a primitive root modulo
infinitely many prime numbers.

## References

- M. Ram Murty and S. Srinivasan (1987), *Some remarks on Artin's conjecture*,
  Canad. Math. Bull. 30, no. 1, 80–85, Theorem 4.
  <https://doi.org/10.4153/cmb-1987-012-5>
- Pieter Moree (2012), *Artin's primitive root conjecture – a survey*,
  Integers 12, no. 6, 1305–1416.
  <https://doi.org/10.1515/integers-2012-0043>
-/

namespace LeanEval.NumberTheory.MurtySrinivasanArtinPrimitiveRoot

open Asymptotics

/-- An integer `a : ℤ` is an *Artin primitive-root base* if `a mod p` has multiplicative order
`p - 1` in `ZMod p` (equivalently, generates `(ZMod p)ˣ`) for infinitely many prime numbers `p`. -/
def IsArtinPrimitiveRoot (a : ℤ) : Prop :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}.Infinite

/-- The Murty–Srinivasan order-reciprocal sum
`S_a(x) = ∑_{p < x, p ∤ a} 1 / ord_p(a)` over prime numbers `p < x` not dividing `a`. -/
noncomputable def artinOrderRecipSum (a : ℤ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
    1 / (orderOf (a : ZMod p) : ℝ)

/-- **Murty–Srinivasan Criterion** (M. R. Murty and S. Srinivasan, *Some remarks on Artin's
conjecture*, Canad. Math. Bull. 30 (1987), no. 1, 80–85, Theorem 4): if `a : ℤ` satisfies
`a ≠ -1` and `¬ IsSquare a`, and the order-reciprocal sum satisfies
`∑_{p < x, p ∤ a} 1 / ord_p(a) = O(x ^ (1 / 4))` as `x → ∞`, then `a` is a primitive root
modulo infinitely many prime numbers. -/
@[eval_problem]
theorem murty_srinivasan_artin_primitive_root (a : ℤ) (ha₁ : a ≠ -1) (ha₂ : ¬ IsSquare a)
    (hS : (fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) :
    IsArtinPrimitiveRoot a := by
  sorry

end LeanEval.NumberTheory.MurtySrinivasanArtinPrimitiveRoot
