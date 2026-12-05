import Mathlib.Data.Nat.Fib.Basic
import TauCeti.NumberTheory.LucasSequence.Basic
import EvalTools.Markers

namespace LeanEval.NumberTheory.FibonacciLucasProductPerfectPower

/-!
# Perfect-power bounds for Fibonacci–Lucas products

Let `F_a = Nat.fib a` denote the `a`-th Fibonacci number (`F_0 = 0`, `F_1 = 1`,
`F_{n + 2} = F_{n + 1} + F_n`) and `L_b = TauCeti.lucasV (1 : ℤ) (-1) b` denote the `b`-th
companion Lucas number (`L_0 = 2`, `L_1 = 1`, `L_{n + 2} = L_{n + 1} + L_n`).

If `a > 0`, `j > 1`, and the product `F_a · L_b` is a `j`-th power `y ^ j` of an integer `y`, then
`a ≤ 24` and `b ≤ 12`. Both upper bounds are simultaneously sharp, attained at
`F_24 · L_12 = 46368 · 322 = 14930496 = 3864 ^ 2 = F_36 + F_12`.

In particular, specializing to `b = 1` (`L_1 = 1`) and `a = 1` (`F_1 = 1`) reduces the
classification of all perfect powers in the Fibonacci and companion Lucas sequences
(Bugeaud–Mignotte–Siksek 2006, Theorems 1 and 2) to a finite check on `a ≤ 24` and `b ≤ 12`.

## References

* F. Luca and V. Patel, *On perfect powers that are sums of two Fibonacci numbers*,
  J. Number Theory **189** (2018), 90–96, Theorem 1, DOI `10.1016/j.jnt.2018.02.003`.
* Y. Bugeaud, M. Mignotte, and S. Siksek, *Classical and modular approaches to exponential
  Diophantine equations I. Fibonacci and Lucas perfect powers*,
  Ann. of Math. **163** (2006), no. 3, 969–1018, Theorems 1 and 2,
  DOI `10.4007/annals.2006.163.969`.
* Y. Bugeaud, M. Mignotte, and S. Siksek, *Sur les nombres de Fibonacci de la forme `q^k y^p`*,
  C. R. Math. Acad. Sci. Paris **339** (2004), no. 5, 327–330,
  DOI `10.1016/j.crma.2004.06.007`.
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, DOI `10.1515/crll.2001.080`.
-/

/-- **Fibonacci–Lucas product perfect-power bound** (Luca–Patel 2018, Theorem 1;
Bugeaud–Mignotte–Siksek 2004, 2006): if `0 < a`, `1 < j`, and
`(Nat.fib a : ℤ) * TauCeti.lucasV (1 : ℤ) (-1) b = y ^ j`, then `a ≤ 24` and `b ≤ 12`. -/
@[eval_problem]
theorem fib_mul_lucasV_eq_pow_bounds {a b j : ℕ} {y : ℤ}
    (ha : 0 < a) (hj : 1 < j)
    (h : (Nat.fib a : ℤ) * TauCeti.lucasV (1 : ℤ) (-1) b = y ^ j) :
    a ≤ 24 ∧ b ≤ 12 := by
  sorry

end LeanEval.NumberTheory.FibonacciLucasProductPerfectPower
