import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.RingTheory.Coprime.Basic
import EvalTools.Markers

namespace LeanEval.NumberTheory.GeneralizedFermatTwoFourN

/-!
# Generalized Fermat equation of signature `(2, 4, n)`

The generalized Fermat equation `a ^ 2 + b ^ 4 = c ^ n` has no solutions in nonzero coprime
integers `a, b` and integer `c` for any exponent `n ≥ 4`.

## References

* M. A. Bennett, J. S. Ellenberg, and N. C. Ng, *The Diophantine equation `A⁴ + 2^δ B² = Cⁿ`*,
  Int. J. Number Theory **6** (2010), no. 2, 311–338, Theorem 1.1,
  DOI `10.1142/S1793042110002971`.
* J. S. Ellenberg, *Galois representations attached to `ℚ`-curves and the generalized Fermat
  equation `A⁴ + B² = Cᵖ`*, Amer. J. Math. **126** (2004), no. 4, 763–787,
  DOI `10.1353/ajm.2004.0029`.
* N. Bruin, *The Diophantine equations `x² ± y⁴ = ±z⁶` and `x² + y⁸ = z³`*,
  Compositio Math. **118** (1999), no. 3, 305–321, DOI `10.1023/A:1001529706709`.
* N. Bruin, *Chabauty methods using elliptic curves*,
  J. Reine Angew. Math. **562** (2003), 27–49, DOI `10.1515/crll.2003.076`.
-/

/-- **Generalized Fermat equation of signature `(2, 4, n)`** (Bennett–Ellenberg–Ng, Theorem 1.1):
for every natural number `n ≥ 4`, all nonzero coprime integers `a, b : ℤ`, and every integer
`c : ℤ`, one has `a ^ 2 + b ^ 4 ≠ c ^ n`. -/
@[eval_problem]
theorem sq_add_pow_four_ne_pow {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n := by
  sorry

end LeanEval.NumberTheory.GeneralizedFermatTwoFourN
