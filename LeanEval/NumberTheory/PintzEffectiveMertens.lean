import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.LSeries.ZetaZeros
import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import EvalTools.Markers

/-!
# Pintz's Effective Mertens Criterion

For the Mertens function $M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`TauCeti.moebiusSum`),
Mertens (1897) conjectured that $|M(x)| < \sqrt{x}$ for all $x > 1$. Odlyzko and te Riele (1985)
disproved this conjecture ineffectively, showing $\limsup_{x \to \infty} M(x) / \sqrt{x} > 1.06$
and $\liminf_{x \to \infty} M(x) / \sqrt{x} < -1.009$.

János Pintz (1987) gave the first effective disproof of Mertens's conjecture by proving a
Gaussian-smoothed explicit criterion relating $M(x) / \sqrt{x}$ to the finite oscillatory sum over
the upper-half-plane nontrivial zeros $\rho = \beta + i\gamma$ ($0 < \gamma < 14000$) of the
Riemann zeta function:
$$
  h_P(y) = 2 \sum_{0 < \gamma < 14000}
    \frac{e^{-1.5 \times 10^{-6}\,\gamma^2}}{\|\rho \zeta'(\rho)\|}
    \cos\!\bigl(\gamma y - \arg(\rho \zeta'(\rho))\bigr).
$$
For every $y \in [e^7, e^{50000}]$ satisfying $|h_P(y)| > 1 + e^{-40}$, there exists
$x \in \bigl(1, \exp(y + 2\sqrt{1.5 \times 10^{-6}\,y})\bigr)$ such that
$|M(x) / \sqrt{x}| > |h_P(y)| - e^{-40} > 1$, yielding an explicit upper bound on the smallest
counterexample to Mertens's conjecture (and in particular $x < \exp(y + \sqrt{y})$).

## References

- János Pintz (1987), *An effective disproof of the Mertens conjecture*, Astérisque 147–148,
  325–333 (zbMATH 0623.10031), Lemma 4 and Theorem.
- Andrew M. Odlyzko and Herman J. J. te Riele (1985), *Disproof of the Mertens conjecture*,
  J. Reine Angew. Math. 357, 138–160 (DOI: 10.1515/crll.1985.357.138).
-/

namespace LeanEval.NumberTheory.PintzEffectiveMertens

/-- The set of nontrivial zeros $\rho$ of the Riemann zeta function in the open critical strip
$0 < \operatorname{Re}(\rho) < 1$ with imaginary part $0 < \operatorname{Im}(\rho) < T$. -/
def riemannZetaUpperZerosBelow (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T ∧ riemannZeta ρ = 0}

/-- For every real height cutoff $T$, there are only finitely many nontrivial zeros of $\zeta(s)$
in the open critical strip with $0 < \operatorname{Im}(\rho) < T$. -/
theorem finite_riemannZetaUpperZerosBelow (T : ℝ) :
    (riemannZetaUpperZerosBelow T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + max 0 T)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨hre0, hre1, him0, himT, hζ⟩
  refine ⟨?_, hζ⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have habs_re : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, hre1.le⟩
  have habs_im : |ρ.im| ≤ max 0 T :=
    abs_le.mpr ⟨by linarith [le_max_left 0 T], himT.le.trans (le_max_right 0 T)⟩
  exact (Complex.norm_le_abs_re_add_abs_im ρ).trans (add_le_add habs_re habs_im)

/-- The finite set of nontrivial zeros $\rho$ of $\zeta(s)$ in the open critical strip with
$0 < \operatorname{Im}(\rho) < T$. -/
noncomputable def riemannZetaUpperZerosFinset (T : ℝ) : Finset ℂ :=
  (finite_riemannZetaUpperZerosBelow T).toFinset

/-- Pintz's Gaussian-damped zeta-zero sum
$$
  h_P(y) = 2 \sum_{0 < \gamma < 14000}
    \frac{e^{-1.5 \times 10^{-6}\,\gamma^2}}{\|\rho \zeta'(\rho)\|}
    \cos\!\bigl(\gamma y - \arg(\rho \zeta'(\rho))\bigr),
$$
where the sum runs over the nontrivial zeros $\rho$ of $\zeta(s)$ in the open critical strip
$0 < \operatorname{Re}(\rho) < 1$ with $0 < \gamma = \operatorname{Im}(\rho) < 14000$. -/
noncomputable def pintzSum (y : ℝ) : ℝ :=
  2 * ∑ ρ ∈ riemannZetaUpperZerosFinset 14000,
    ‖ρ * deriv riemannZeta ρ‖⁻¹ * Real.exp (-(3 / (2 * 10 ^ 6) : ℝ) * ρ.im ^ 2) *
      Real.cos (ρ.im * y - Complex.arg (ρ * deriv riemannZeta ρ))

/-- **Pintz's Effective Mertens Criterion** (János Pintz, *An effective disproof of the Mertens
conjecture*, Astérisque 147–148 (1987), 325–333, Lemma 4 and Theorem):
for every $y \in [e^7, e^{50000}]$ satisfying $1 + e^{-40} < |h_P(y)|$, there exists
$x \in \bigl(1, \exp(y + 2\sqrt{1.5 \times 10^{-6}\,y})\bigr)$ such that
$|h_P(y)| - e^{-40} < |M(x) / \sqrt{x}|$, where $M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$
is `TauCeti.moebiusSum x`. -/
@[eval_problem]
theorem pintz_effective_mertens (y : ℝ)
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 50000))
    (hsum : 1 + Real.exp (-40) < |pintzSum y|) :
    ∃ x ∈ Set.Ioo 1 (Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y))),
      |pintzSum y| - Real.exp (-40) < |TauCeti.moebiusSum x / Real.sqrt x| := by
  sorry

end LeanEval.NumberTheory.PintzEffectiveMertens
