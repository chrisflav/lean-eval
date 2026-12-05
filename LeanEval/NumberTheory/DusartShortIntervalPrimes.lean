import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import EvalTools.Markers

namespace LeanEval.NumberTheory.DusartShortIntervalPrimes

/-!
# Dusart's Explicit Short-Interval Prime Theorem

For every real number $x \ge 396\,738$, there exists a prime $p \in \mathbb{N}$ in the short
closed interval
\[
  \left[x,\; x \left(1 + \frac{1}{25 (\log x)^2}\right)\right].
\]

This threshold is sharp among integers: at $x = 396\,737$, the consecutive primes straddling $x$
are $396\,733$ and $396\,833$, while
$396\,737 \cdot \bigl(1 + \frac{1}{25 (\log 396\,737)^2}\bigr) \approx 396\,832.50 < 396\,833$.

## References

- Pierre Dusart (2010), *Estimates of Some Functions Over Primes without R.H.*,
  arXiv:1002.0442, Proposition 6.8.
- Pierre Dusart (2018), *Explicit estimates of some functions over primes*,
  Ramanujan J. 45, no. 1, 227–251 (DOI: 10.1007/s11139-016-9839-4), Corollary 5.5
  (establishes a prime in $\bigl(x, x\bigl(1 + \frac{1}{5000 (\log x)^2}\bigr)\bigr]$ for all
  $x \ge 468\,991\,632$).
- Tomás Oliveira e Silva, Siegfried Herzog, and Silvio Pardi (2014), *Empirical verification of
  the even Goldbach conjecture and computation of prime gaps up to $4 \cdot 10^{18}$*,
  Math. Comp. 83, no. 288, 2033–2060 (DOI: 10.1090/S0025-5718-2013-02787-1).
- Jeff Young and Aaron Potler (1989), *First occurrence prime gaps*,
  Math. Comp. 52, no. 185, 221–224 (DOI: 10.1090/S0025-5718-1989-0947470-1), Table 1.
-/

/-- **Dusart's explicit short-interval prime theorem**: for every real number $x \ge 396\,738$,
there exists a prime $p \in \mathbb{N}$ satisfying
$x \le p \le x \left(1 + \frac{1}{25 (\log x)^2}\right)$. -/
@[eval_problem]
theorem dusart_exists_prime_Icc {x : ℝ} (hx : 396738 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2)) := by
  sorry

end LeanEval.NumberTheory.DusartShortIntervalPrimes
