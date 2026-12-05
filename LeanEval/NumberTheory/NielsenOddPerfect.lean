import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import EvalTools.Markers

/-!
# Nielsen's Prime-Factor Lower Bound for Odd Perfect Numbers

Every odd perfect number $n \in \mathbb{N}$ has at least $10$ distinct prime factors:
\[
  10 \le \omega(n) = \lvert n.\mathrm{primeFactors} \rvert.
\]

Both hypotheses are essential: even perfect numbers such as $6 = 2 \cdot 3$ and
$28 = 2^2 \cdot 7$ have only $2$ distinct prime factors, and odd abundant numbers such as
$945 = 3^3 \cdot 5 \cdot 7$ (with $\sigma_1(945) = 1920 > 1890 = 2 \cdot 945$) have only
$3$ distinct prime factors.

## References

- Pace P. Nielsen (2015), *Odd perfect numbers, Diophantine equations, and upper bounds*,
  *Math. Comp.* **84**, no. 295, 2549–2567 (DOI: `10.1090/S0025-5718-2015-02941-X`).
- Pace P. Nielsen (2007), *Odd perfect numbers have at least nine distinct prime factors*,
  *Math. Comp.* **76**, no. 260, 2109–2126 (DOI: `10.1090/S0025-5718-07-01990-4`).
- Peter Hagis, Jr. (1980), *Outline of a proof that every odd perfect number has at least eight
  prime factors*, *Math. Comp.* **35**, no. 151, 1027–1032
  (DOI: `10.1090/S0025-5718-1980-0572873-9`).
-/

namespace LeanEval.NumberTheory.NielsenOddPerfect

/-- **Nielsen's odd perfect prime-factor theorem** (Nielsen 2015, *Math. Comp.* **84**, no. 295,
2549–2567): every odd perfect number $n \in \mathbb{N}$ has at least $10$ distinct prime factors,
i.e. $10 \le \lvert n.\mathrm{primeFactors} \rvert$. -/
@[eval_problem]
theorem nielsen_odd_perfect_prime_factors {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    10 ≤ n.primeFactors.card := by
  sorry

end LeanEval.NumberTheory.NielsenOddPerfect
