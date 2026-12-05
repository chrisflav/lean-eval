import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import EvalTools.Markers

/-!
# Bounded Gaps Between Primes in Number Fields

This module formalizes Theorem 1.1 of Castillo, Hall, Lemke Oliver, Pollack, and Thompson (2015),
which extends the Maynard–Tao multidimensional sieve theorem on bounded gaps between primes from
`ℤ` to the ring of integers `𝓞 K` of an arbitrary algebraic number field `K`.

## Main definitions

* `LeanEval.NumberTheory.NumberFieldBoundedPrimeGaps.IsIdealAdmissible`: a finite subset
  `H ⊆ 𝓞 K` is *ideal-admissible* if its image in `𝓞 K ⧸ P` omits at least one residue class for
  every prime ideal `P` of `𝓞 K`.

## Main results

* `LeanEval.NumberTheory.NumberFieldBoundedPrimeGaps.bounded_prime_gaps_number_field`: for every
  algebraic number field `K` and integer `m ≥ 2`, there exists `k₀ : ℕ` (depending on `m` and `K`)
  such that for every ideal-admissible finite subset `H ⊆ 𝓞 K` with `k₀ ≤ H.card`, there are
  infinitely many `α : 𝓞 K` for which at least `m` of the translates `α + h` (`h ∈ H`) are prime
  elements of `𝓞 K` (equivalently, generate nonzero principal prime ideals of `𝓞 K`).

## References

* A. Castillo, C. Hall, R. J. Lemke Oliver, P. Pollack, and L. Thompson, *Bounded gaps between
  primes in number fields and function fields*, Proc. Amer. Math. Soc. **143** (2015), no. 7,
  2841–2856, Theorem 1.1, DOI `10.1090/S0002-9939-2015-12554-3`.
* J. G. Hinz, *A generalization of Bombieri's prime number theorem to algebraic number fields*,
  Acta Arith. **51** (1988), no. 2, 173–193, DOI `10.4064/aa-51-2-173-193`.
* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) **181** (2015), no. 1, 383–413,
  DOI `10.4007/annals.2015.181.1.7`.
-/

open scoped NumberField

namespace LeanEval.NumberTheory.NumberFieldBoundedPrimeGaps

/-- A finite subset `H ⊆ 𝓞 K` is *ideal-admissible* if for every prime ideal `P` of `𝓞 K`,
the reduction of `H` modulo `P` omits at least one residue class in `𝓞 K ⧸ P`. -/
def IsIdealAdmissible {K : Type*} [Field K] (H : Finset (𝓞 K)) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → Ideal.Quotient.mk P '' (H : Set (𝓞 K)) ≠ Set.univ

/-- **Bounded Gaps Between Primes in Number Fields** (Castillo–Hall–Lemke Oliver–Pollack–Thompson
2015, Theorem 1.1): for every algebraic number field `K` and integer `m ≥ 2`, there exists
`k₀ : ℕ` (depending on `m` and `K`) such that for every ideal-admissible finite subset `H ⊆ 𝓞 K`
with `k₀ ≤ H.card`, there exist infinitely many `α : 𝓞 K` such that at least `m` elements `h ∈ H`
satisfy `Prime (α + h)` in `𝓞 K` (equivalently, `α + h` generates a nonzero principal prime ideal
of `𝓞 K`). -/
@[eval_problem]
theorem bounded_prime_gaps_number_field
    (K : Type*) [Field K] [NumberField K] (m : ℕ) (hm : 2 ≤ m) :
    ∃ k₀ : ℕ, ∀ (H : Finset (𝓞 K)), k₀ ≤ H.card → IsIdealAdmissible H →
      {α : 𝓞 K | m ≤ {h ∈ (H : Set (𝓞 K)) | Prime (α + h)}.ncard}.Infinite := by
  sorry

end LeanEval.NumberTheory.NumberFieldBoundedPrimeGaps
