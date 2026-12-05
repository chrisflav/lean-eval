import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
import EvalTools.Markers

/-!
# Classification of Completely Multiplicative $\pm 1$ Functions of Length $3$ (Hudson's Conjecture)

This module formalizes the statement of Theorem 2.4 of Klurman, Mangerel, and Teräväinen
(*Proc. London Math. Soc.* **133** (2026), no. 3, arXiv:2304.05344), which resolves the 1974
conjecture of R. H. Hudson.

Over any commutative ring `R` with `2 ≠ 0`, every completely multiplicative arithmetic function
`f : ArithmeticFunction R` taking values in `{1, -1}` on positive integers that attains `+1` on
three consecutive positive integers and omits `+1` on four consecutive positive integers belongs to
one of thirteen prime-value families:
1. For some odd prime `q ∈ {5, 7, 11, 13, 53}` and `ε ∈ {1, -1}`, `f q = ε` and
   `f p = (jacobiSym (p : ℤ) q : R)` for all primes `p ≠ q` (10 functions);
2. For some `ε ∈ {1, -1}`, `f 2 = ε` and `f p = (ZMod.χ₄ (p : ZMod 4) : R)` for all odd primes `p`
   (2 functions);
3. `f 2 = -1` and `f p = 1` for all odd primes `p` (1 function).

Because `f` is completely multiplicative, its values at primes uniquely determine `f` on all
natural numbers (`ArithmeticFunction.IsCompletelyMultiplicative.eq_iff_eq_on_primes`).

## References

- O. Klurman, A. P. Mangerel, and J. Teräväinen, *On Elliott's conjecture and applications*,
  *Proc. London Math. Soc.* **133** (2026), no. 3, doi:10.1112/plms.70205 (arXiv:2304.05344),
  Theorem 2.4.
- R. H. Hudson, *Totally multiplicative sequences with values $\pm 1$ which exclude four
  consecutive values of $1$*, *J. Reine Angew. Math.* **271** (1974), 218–220,
  doi:10.1515/crll.1974.271.218.
-/

namespace LeanEval.NumberTheory.HudsonConjecture

open ArithmeticFunction

/-- **Klurman–Mangerel–Teräväinen Classification of Length-3 Functions (Hudson's Conjecture)**
(O. Klurman, A. P. Mangerel, and J. Teräväinen, *On Elliott's conjecture and applications*,
*Proc. London Math. Soc.* **133** (2026), no. 3, Theorem 2.4; conjectured by R. H. Hudson,
*J. Reine Angew. Math.* **271** (1974), 218–220):

Over any commutative ring `R` with `2 ≠ 0`, every completely multiplicative arithmetic function
`f : ArithmeticFunction R` taking values in `{1, -1}` on positive integers that attains `+1` on
three consecutive positive integers and omits `+1` on four consecutive positive integers belongs to
one of thirteen prime-value families:
1. For some odd prime `q ∈ {5, 7, 11, 13, 53}` and `ε ∈ {1, -1}`, `f q = ε` and
   `f p = (jacobiSym (p : ℤ) q : R)` for all primes `p ≠ q` (10 functions);
2. For some `ε ∈ {1, -1}`, `f 2 = ε` and `f p = (ZMod.χ₄ (p : ZMod 4) : R)` for all odd primes `p`
   (2 functions);
3. `f 2 = -1` and `f p = 1` for all odd primes `p` (1 function). -/
@[eval_problem]
theorem eq_hudson_family_of_length_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hcm : f.IsCompletelyMultiplicative)
    (hpm : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1)
    (hrun3 : ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1)
    (hno4 : ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) :
    (∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = q then ε else (jacobiSym (p : ℤ) q : R)) ∨
    (∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ∨
    (∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1) := by
  sorry

end LeanEval.NumberTheory.HudsonConjecture
