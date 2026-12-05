import EvalTools.Markers
import Mathlib.Algebra.Polynomial.Basic
import TauCeti.Algebra.Ring.QPochhammer.Basic

namespace LeanEval.NumberTheory.WangFirstBorwein

/-!
# Chen Wang's Theorem on the First Borwein Conjecture

This module states Chen Wang's main theorem (*Adv. Math.* **394** (2022), 108028, proving
Conjecture 1.1) resolving Peter Borwein's First Conjecture (1990): for every natural number `n`,
in the expansion of the Borwein quotient polynomial
$$B_{n, 3}(q) = \prod_{j=1}^n (1 - q^{3j-2})(1 - q^{3j-1})
  = \frac{(q; q)_{3n}}{(q^3; q^3)_n}
  = A_n(q^3) - q B_n(q^3) - q^2 C_n(q^3),$$
the polynomials $A_n, B_n, C_n \in \mathbb{Z}[q]$ all have nonnegative coefficients. Equivalently,
for all $n, m \in \mathbb{N}$, the coefficient of $X^{3m}$ in `borweinPoly ℤ n 3` is nonnegative
while the coefficients of $X^{3m+1}$ and $X^{3m+2}$ are nonpositive.

## References

* C. Wang, *An analytic proof of the Borwein Conjecture*, Adv. Math. **394** (2022), 108028,
  54 pp. (proving Conjecture 1.1), DOI `10.1016/j.aim.2021.108028`.
* G. E. Andrews, *On a Conjecture of Peter Borwein*, J. Symbolic Comput. **20** (1995), 487–501,
  DOI `10.1006/jsco.1995.1061`.
* S. O. Warnaar, *The generalized Borwein conjecture. II. Refined q-trinomial coefficients*,
  Discrete Math. **272** (2003), 215–258, DOI `10.1016/S0012-365X(03)00047-5`.
-/

open Polynomial

/-- The Borwein quotient polynomial
`B_{n, k}(X) = ∏ j ∈ Finset.Ico 1 k, (X ^ j; X ^ k)_n ∈ R[X]`.
For `k = 3`, this is `∏_{j=1}^n (1 - X ^ (3 * j - 2)) * (1 - X ^ (3 * j - 1))`, which equals
the polynomial quotient `(X; X)_{3 * n} / (X ^ 3; X ^ 3)_n`. -/
noncomputable def borweinPoly (R : Type*) [CommRing R] (n k : ℕ) : R[X] :=
  ∏ j ∈ Finset.Ico 1 k,
    TauCeti.qPochhammer (X ^ j : R[X]) (X ^ k : R[X]) n

/-- **Chen Wang's First Borwein Theorem** (C. Wang, *An analytic proof of the Borwein Conjecture*,
Adv. Math. **394** (2022), 108028, proving Conjecture 1.1; DOI `10.1016/j.aim.2021.108028`):
for every natural number `n` and every `m : ℕ`, the `(3 * m)`-th coefficient of
`borweinPoly ℤ n 3 = ∏_{j=1}^n (1 - X ^ (3 * j - 2)) * (1 - X ^ (3 * j - 1))` is nonnegative,
while its `(3 * m + 1)`-st and `(3 * m + 2)`-nd coefficients are nonpositive. -/
@[eval_problem]
theorem wang_first_borwein (n m : ℕ) :
    0 ≤ (borweinPoly ℤ n 3).coeff (3 * m) ∧
      (borweinPoly ℤ n 3).coeff (3 * m + 1) ≤ 0 ∧
      (borweinPoly ℤ n 3).coeff (3 * m + 2) ≤ 0 := by
  sorry

end LeanEval.NumberTheory.WangFirstBorwein
