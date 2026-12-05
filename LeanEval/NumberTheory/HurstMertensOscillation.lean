import Mathlib.Analysis.Real.Sqrt
import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import EvalTools.Markers

/-!
# Hurst's Oscillation Bounds for the Mertens Function

For the Mertens function $M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`TauCeti.moebiusSum`),
Mertens (1897) conjectured that $|M(x)| < \sqrt{x}$ for all $x > 1$. Odlyzko and te Riele (1985)
disproved the conjecture unconditionally by showing that $\limsup_{x \to \infty} M(x) / \sqrt{x} > 1.06$
and $\liminf_{x \to \infty} M(x) / \sqrt{x} < -1.009$.

Greg Hurst (2018, Theorem 1.1) improved these unconditional asymptotic oscillation bounds to
$$
  \limsup_{x \to \infty} \frac{M(x)}{\sqrt{x}} > 1.826054
  \qquad\text{and}\qquad
  \liminf_{x \to \infty} \frac{M(x)}{\sqrt{x}} < -1.837625.
$$
In particular, for every real threshold $X$, there exist arbitrarily large positive reals $x \ge X$
achieving $M(x) / \sqrt{x} \ge 1.826054$ and $M(x) / \sqrt{x} \le -1.837625$, respectively.

## References

- Greg Hurst (2018), *Computations of the Mertens function and improved bounds on the Mertens
  conjecture*, Math. Comp. 87, no. 310, 1013–1028 (DOI: 10.1090/mcom/3275), Theorem 1.1.
- Andrew M. Odlyzko and Herman J. J. te Riele (1985), *Disproof of the Mertens conjecture*,
  J. Reine Angew. Math. 357, 138–160 (DOI: 10.1515/crll.1985.357.138).
-/

namespace LeanEval.NumberTheory.HurstMertensOscillation

/-- **Hurst's asymptotic oscillation bounds for the Mertens function** (Hurst 2018, Theorem 1.1):
for every $X \in \mathbb{R}$, there exist positive real numbers $x \ge X$ satisfying
$M(x) / \sqrt{x} \ge 1.826054$ and $M(x) / \sqrt{x} \le -1.837625$, respectively, where
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ is `TauCeti.moebiusSum x`. -/
@[eval_problem]
theorem hurst_mertens_oscillation_bounds :
    (∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 0 < x ∧
      (1826054 / 10 ^ 6 : ℝ) ≤ TauCeti.moebiusSum x / Real.sqrt x) ∧
    (∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 0 < x ∧
      TauCeti.moebiusSum x / Real.sqrt x ≤ -(1837625 / 10 ^ 6 : ℝ)) := by
  sorry

end LeanEval.NumberTheory.HurstMertensOscillation
