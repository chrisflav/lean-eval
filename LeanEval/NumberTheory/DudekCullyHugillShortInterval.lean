import Mathlib.NumberTheory.Chebyshev
import EvalTools.Markers

/-!
# Dudek–Cully-Hugill explicit short-interval Chebyshev bound

For every real number $x \ge \exp(3 \exp(32.892))$, Chebyshev's first prime-counting function
$\vartheta(x) = \sum_{p \le x} \log p$ satisfies
$$
  \vartheta(x) < \vartheta(x + 3 x^{2/3}).
$$

Since $\log p > 0$ for every prime $p$, this strict inequality is equivalent to the existence of
at least one prime $p \in (x, x + 3 x^{2/3}]$. Substituting $x = u^3$ immediately implies that
there is a prime between consecutive cubes $u^3$ and $(u + 1)^3$ for all
$u \ge \exp(\exp(32.892))$.

## References

* Adrian W. Dudek (2016), *An explicit result for primes between cubes*,
  Funct. Approx. Comment. Math. 55, no. 2, 177–197,
  DOI: 10.7169/facm/2016.55.2.3.
* Michaela Cully-Hugill (2023), *Primes between consecutive powers*,
  J. Number Theory 247, 100–117,
  DOI: 10.1016/j.jnt.2022.12.002, Section 4.
-/

namespace LeanEval.NumberTheory.DudekCullyHugillShortInterval

/-- **Dudek–Cully-Hugill explicit short-interval Chebyshev bound**: for every real number
$x \ge \exp(3 \exp(32.892))$, Chebyshev's first prime-counting function satisfies
$$
  \vartheta(x) < \vartheta\bigl(x + 3 x^{2/3}\bigr).
$$

References: Adrian W. Dudek (2016), *An explicit result for primes between cubes*,
Funct. Approx. Comment. Math. 55, no. 2, 177–197 (DOI 10.7169/facm/2016.55.2.3); Michaela
Cully-Hugill (2023), *Primes between consecutive powers*, J. Number Theory 247, 100–117
(DOI 10.1016/j.jnt.2022.12.002), Section 4. -/
@[eval_problem]
theorem cullyHugill_dudek_theta_lt_add_two_thirds {x : ℝ}
    (hx : Real.exp (3 * Real.exp (32892 / 1000 : ℝ)) ≤ x) :
    Chebyshev.theta x < Chebyshev.theta (x + 3 * x ^ ((2 : ℝ) / 3)) := by
  sorry

end LeanEval.NumberTheory.DudekCullyHugillShortInterval
