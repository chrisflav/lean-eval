import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import EvalTools.Markers

/-!
# Simultaneous Squarefree-Semiprime Values of Admissible Triples of Linear Forms

This module formalizes the Goldston–Graham–Pintz–Yıldırım theorem on simultaneous `E₂(C)`-values
of admissible triples of integer linear forms. Specifically, for any admissible triple of linear
forms `L_i(n) = a_i * n + b_i` (`i ∈ Fin 3`) with positive slopes `a_i > 0`, nonnegative integer
intercepts `b_i`, and nonzero discriminant `E(a, b) ≠ 0`, and for every prime-factor lower bound
`C : ℕ`, at least two of the three forms simultaneously take squarefree-semiprime values with both
prime factors exceeding `C` for infinitely many positive integers `n`.

In particular, specializing to the admissible triple `(n + 1, n + 3, n + 7)` yields bounded gaps
of size at most `6` between squarefree semiprimes with arbitrarily large prime factors.

## Main definitions

* `LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes.e2Set`: the set `E₂(C)` of products of two
  distinct primes both strictly exceeding `C`.
* `LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes.linearFormDiscriminant`: the discriminant
  `E(a, b) = (∏ i, a i) * ∏_{i < j} (a i * b j - a j * b i)` of a `g`-tuple of linear forms.
* `LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes.linearFormSolutionCount`: the local
  congruence solution count `ρ_{a,b}(m)` modulo `m`.
* `LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes.IsAdmissibleLinearFormTuple`: admissibility
  of a `g`-tuple of integer linear forms (`ρ_{a,b}(p) < p` for every prime `p`).

## Main results

* `LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes.exists_infinite_pair_e2Set_of_admissible_triple`:
  Goldston–Graham–Pintz–Yıldırım theorem for admissible triples of linear forms.

## References

* D. A. Goldston, S. W. Graham, J. Pintz, and C. Y. Yıldırım, *Small gaps between products of two
  primes*, Proc. Lond. Math. Soc. (3) **98** (2009), no. 3, 741–774, Theorem 3,
  DOI `10.1112/plms/pdn046`.
* D. A. Goldston, S. W. Graham, J. Pintz, and C. Y. Yıldırım, *Small gaps between primes or almost
  primes*, Trans. Amer. Math. Soc. **361** (2009), no. 10, 5285–5330,
  DOI `10.1090/S0002-9947-09-04788-6`.
* D. A. Goldston, S. W. Graham, J. Pintz, and C. Y. Yıldırım, *Small gaps between almost primes,
  the parity problem, and some conjectures of Erdős on consecutive integers*, Int. Math. Res. Not.
  IMRN **2011**, no. 7, 1439–1450, Theorem 2.1, DOI `10.1093/imrn/rnq124`.
-/

namespace LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes

/-- The set `E₂(C)` of squarefree semiprimes `m = p₁ * p₂` whose two distinct prime factors both
strictly exceed `C`. -/
def e2Set (C : ℕ) : Set ℕ :=
  {m : ℕ | ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ C < p₁ ∧ C < p₂ ∧ m = p₁ * p₂}

/-- The discriminant `E(a, b) = (∏ i, a i) * ∏_{i < j} (a i * b j - a j * b i)` of a `g`-tuple
of integer linear forms `L_i(n) = a_i * n + b_i`. -/
def linearFormDiscriminant (g : ℕ) (a b : Fin g → ℤ) : ℤ :=
  (∏ i, a i) * ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)

/-- The number `ρ_{a,b}(m)` of residue classes `n ∈ {0, ..., m - 1}` modulo `m` for which
`m ∣ ∏ i, (a i * n + b i)`. -/
def linearFormSolutionCount (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * (n : ℤ) + b i)) % (m : ℤ) = 0).card

/-- A `g`-tuple of integer linear forms `L_i(n) = a_i * n + b_i` is *admissible* if for every prime
`p`, the number of congruence solutions `ρ_{a,b}(p)` modulo `p` is strictly less than `p`. -/
def IsAdmissibleLinearFormTuple (g : ℕ) (a b : Fin g → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → linearFormSolutionCount g a b p < p

/-- **Goldston–Graham–Pintz–Yıldırım Theorem on Admissible Triples of Linear Forms**: for any
admissible triple of linear forms `L_i(n) = a_i * n + b_i` (`i : Fin 3`) with positive slopes
`a_i > 0`, nonnegative integer intercepts `b_i : ℕ`, and nonzero discriminant `E(a, b) ≠ 0`, and
for every prime-factor threshold `C : ℕ`, there exist indices `i < j` such that `a i * n + b i`
and `a j * n + b j` simultaneously lie in `e2Set C` for infinitely many positive integers `n`. -/
@[eval_problem]
theorem exists_infinite_pair_e2Set_of_admissible_triple
    (a b : Fin 3 → ℕ) (ha : ∀ i, 0 < a i)
    (hdisc : linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ≠ 0)
    (hadm : IsAdmissibleLinearFormTuple 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)))
    (C : ℕ) :
    ∃ i j : Fin 3, i < j ∧
      {n : ℕ | 0 < n ∧ a i * n + b i ∈ e2Set C ∧ a j * n + b j ∈ e2Set C}.Infinite := by
  sorry

end LeanEval.NumberTheory.GGPYAdmissibleTripleSemiprimes
