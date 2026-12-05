import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.RiemannZeta
import EvalTools.Markers

/-!
# Bourgain's Subconvexity Bound for the Riemann Zeta Function

This module states Bourgain's decoupling subconvexity bound for the Riemann zeta function on the
critical line $\mathrm{Re}(s) = 1/2$: for every $\varepsilon > 0$, there exists $C > 0$ such that
for all $t \in \mathbb{R}$,
$$
  \left\|\zeta\left(\frac{1}{2} + it\right)\right\| \le C\,(1 + |t|)^{13/84 + \varepsilon}.
$$

## References

* J. Bourgain, *Decoupling, exponential sums and the Riemann zeta function*,
  J. Amer. Math. Soc. **30** (2017), no. 1, 205–224, Theorem 5,
  <https://doi.org/10.1090/jams/860>.
-/

namespace LeanEval.NumberTheory.BourgainZetaSubconvexity

/-- **Bourgain's decoupling subconvexity bound for the Riemann zeta function**:
for every $\varepsilon > 0$, there exists a constant $C > 0$ such that for all $t \in \mathbb{R}$,
$$
  \left\|\zeta\left(\frac{1}{2} + it\right)\right\| \le C\,(1 + |t|)^{13/84 + \varepsilon}.
$$

Reference: J. Bourgain, *Decoupling, exponential sums and the Riemann zeta function*,
J. Amer. Math. Soc. 30 (2017), no. 1, 205–224, Theorem 5 (`doi:10.1090/jams/860`). -/
@[eval_problem]
theorem bourgain_criticalLine_subconvexity (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((13 : ℝ) / 84 + ε) := by
  sorry

end LeanEval.NumberTheory.BourgainZetaSubconvexity
