import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Defs
import EvalTools.Markers

namespace LeanEval.NumberTheory.BennettSiksekPrimePowerGap

/-!
# Prime-power gaps between squares and perfect powers (`x^2 + q^α = y^k`)

This module states the classification by Michael A. Bennett and Samir Siksek (2023) of all
positive integer solutions to the generalized Lebesgue–Nagell equation
`x ^ 2 + q ^ α = y ^ k` for primes `q < 100` with `q ∤ x` (equivalently `gcd(x, y) = 1`),
`α ≥ 1`, and `k ≥ 3`.

There are exactly `58` quadruples `(q, α, y, k)` solving this equation (attaining `38` distinct
perfect-power values `y ^ k`), listed explicitly in `bennettSiksekTable`.

## References

* M. A. Bennett and S. Siksek, *Differences between perfect powers: prime power gaps*,
  Algebra & Number Theory **17** (2023), no. 10, 1789–1846, Theorem 1,
  DOI `10.2140/ant.2023.17.1789`.
* J. H. E. Cohn, *The diophantine equation `x^2 + C = y^n`*,
  Acta Arith. **65** (1993), no. 4, 367–381, DOI `10.4064/aa-65-4-367-381`.
* Y. Bugeaud, M. Mignotte, and S. Siksek, *Classical and modular approaches to exponential
  Diophantine equations II. The Lebesgue–Nagell equation*,
  Compos. Math. **142** (2006), no. 1, 31–62, DOI `10.1112/S0010437X05001739`.
-/

/-- The explicit `58`-element finite set of quadruples `(q, α, y, k) : ℕ × ℕ × ℕ × ℕ` for which
`x ^ 2 + q ^ α = y ^ k` admits a solution in positive integers `x, y ≥ 1` with `q < 100` prime,
`q ∤ x`, `α ≥ 1`, and `k ≥ 3` (Bennett–Siksek 2023, Theorem 1). -/
def bennettSiksekTable : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(2, 1, 3, 3), (2, 2, 5, 3), (2, 5, 3, 4),
   (3, 4, 13, 3), (3, 5, 7, 3),
   (7, 1, 2, 3), (7, 1, 2, 4), (7, 1, 2, 5), (7, 1, 2, 7), (7, 1, 2, 15),
   (7, 1, 8, 5), (7, 1, 32, 3), (7, 2, 5, 4), (7, 2, 65, 3), (7, 3, 2, 9), (7, 3, 8, 3),
   (11, 1, 3, 3), (11, 1, 15, 3), (11, 2, 5, 3), (11, 3, 443, 3),
   (13, 1, 17, 3),
   (17, 1, 3, 4),
   (19, 1, 7, 3), (19, 1, 55, 5),
   (23, 1, 2, 5), (23, 1, 2, 11), (23, 1, 3, 3), (23, 3, 71, 3), (23, 3, 78, 4),
   (29, 2, 5, 7),
   (31, 1, 2, 5), (31, 1, 2, 8), (31, 1, 4, 4),
   (41, 2, 5, 5), (41, 2, 29, 4),
   (47, 1, 2, 7), (47, 1, 3, 5), (47, 1, 6, 3), (47, 1, 12, 3), (47, 1, 63, 3),
   (47, 2, 17, 3), (47, 3, 74, 3),
   (53, 1, 3, 6), (53, 1, 9, 3), (53, 1, 29, 3),
   (61, 1, 5, 3),
   (67, 1, 23, 3),
   (71, 1, 2, 9), (71, 1, 3, 7), (71, 1, 6, 4), (71, 1, 8, 3),
   (79, 1, 2, 7), (79, 1, 20, 3),
   (83, 1, 3, 9), (83, 1, 27, 3),
   (89, 1, 5, 3),
   (97, 1, 7, 4), (97, 2, 12545, 3)}

/-- **Bennett–Siksek prime-power gap theorem** (Michael A. Bennett and Samir Siksek,
*Differences between perfect powers: prime power gaps*, Algebra & Number Theory **17** (2023),
no. 10, 1789–1846, Theorem 1; DOI `10.2140/ant.2023.17.1789`): if positive integers `x, y ≥ 1`,
a prime `q < 100` with `q ∤ x`, and exponents `α ≥ 1` and `k ≥ 3` satisfy
`x ^ 2 + q ^ α = y ^ k`, then `(q, α, y, k)` belongs to `bennettSiksekTable`. -/
@[eval_problem]
theorem bennett_siksek_prime_power_gap
    {x y q α k : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hq : q.Prime) (hq100 : q < 100)
    (hα : 1 ≤ α) (hk : 3 ≤ k) (hndvd : ¬ q ∣ x) (heq : x ^ 2 + q ^ α = y ^ k) :
    (q, α, y, k) ∈ bennettSiksekTable := by
  sorry

end LeanEval.NumberTheory.BennettSiksekPrimePowerGap
