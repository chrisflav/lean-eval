import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.ZetaZeros
import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import EvalTools.Markers

/-!
# Saouter–te Riele's Refined Effective Mertens Criterion

For the Mertens function $M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`TauCeti.moebiusSum`)
and its normalized quotient $q(x) = M(x) / \sqrt{x}$, Mertens (1897) conjectured that $|q(x)| < 1$
for all $x > 1$. Odlyzko and te Riele (1985) disproved the conjecture non-constructively, and
Pintz (1987) gave the first effective disproof by introducing a Gaussian-damped finite sum over the
nontrivial zeros of the Riemann zeta function $\zeta(s)$ up to height $T = 14000$.

Yannick Saouter and Herman te Riele (2014, Theorem 1) refined Pintz's analytic estimates using
damping parameter $k = 3 \times 10^{-9}$ and height cutoff $T = 74000$. Defining the
Gaussian-damped zeta-zero sum
$$
  h_{\mathrm{StR}}(y) = 2 \sum_{0 < \gamma < 74000}
    \frac{e^{-3 \cdot 10^{-9} \gamma^2}}{\|\rho \zeta'(\rho)\|}
    \cos\bigl(\gamma y - \arg(\rho \zeta'(\rho))\bigr)
$$
over the upper-half-plane nontrivial zeros $\rho$ of $\zeta(s)$ ($0 < \operatorname{Re}(\rho) < 1$,
$0 < \gamma = \operatorname{Im}(\rho) < 74000$), they proved that for every
$y \in [e^7, e^{100}]$ satisfying
$$
  1 + 6 \times 10^{-8} < |h_{\mathrm{StR}}(y)| \le \frac{11}{10},
$$
there exists $x \in \bigl(1, \exp\bigl(y + 2\sqrt{3 \times 10^{-9}\,y}\bigr)\bigr)$ such that
$$
  |h_{\mathrm{StR}}(y)| - 6 \times 10^{-8} < \left|\frac{M(x)}{\sqrt{x}}\right|.
$$
In particular, any such $y$ yields an explicit upper bound
$\exp\bigl(y + 2\sqrt{3 \times 10^{-9}\,y}\bigr)$ on the smallest counterexample to Mertens's
conjecture.

## References

- Yannick Saouter and Herman te Riele (2014), *Improved results on the Mertens conjecture*,
  Math. Comp. 83, no. 285, 421–433 (DOI: 10.1090/S0025-5718-2013-02716-0), Theorem 1.
- János Pintz (1987), *An effective disproof of the Mertens conjecture*, Astérisque 147–148,
  325–333.
-/

namespace LeanEval.NumberTheory.SaouterTeRieleEffectiveMertens

/-- The set of nontrivial zeros `ρ` of `riemannZeta` in the open critical strip `0 < Re ρ < 1`
with imaginary part `0 < Im ρ < T`. -/
def upperZetaZerosBelow (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T ∧ riemannZeta ρ = 0}

/-- For every real height cutoff `T`, there are only finitely many nontrivial zeros of
`riemannZeta` in the open critical strip with `0 < Im ρ < T`. -/
theorem finite_upperZetaZerosBelow (T : ℝ) : (upperZetaZerosBelow T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + max 0 T)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨hre0, hre1, him0, himT, hζ⟩
  refine ⟨?_, hζ⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have habs_re : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, hre1.le⟩
  have habs_im : |ρ.im| ≤ max 0 T :=
    abs_le.mpr ⟨by linarith [le_max_left 0 T], himT.le.trans (le_max_right 0 T)⟩
  exact (Complex.norm_le_abs_re_add_abs_im ρ).trans (add_le_add habs_re habs_im)

/-- The finite set of nontrivial zeros of `riemannZeta` in the open critical strip with
`0 < Im ρ < T`. -/
noncomputable def upperZetaZerosFinset (T : ℝ) : Finset ℂ :=
  (finite_upperZetaZerosBelow T).toFinset

/-- The Gaussian-damped oscillatory sum over upper-half-plane nontrivial zeros of `riemannZeta`
of height `< T`:
$$
  h_{T,k}(y) = 2 \sum_{0 < \gamma < T}
    \frac{e^{-k \gamma^2}}{\|\rho \zeta'(\rho)\|}
    \cos\bigl(\gamma y - \arg(\rho \zeta'(\rho))\bigr),
$$
where $\gamma = \operatorname{Im}(\rho)$. -/
noncomputable def mertensGaussianSum (T k y : ℝ) : ℝ :=
  2 * ∑ ρ ∈ upperZetaZerosFinset T,
    ‖ρ * deriv riemannZeta ρ‖⁻¹ * Real.exp (-k * ρ.im ^ 2) *
      Real.cos (ρ.im * y - Complex.arg (ρ * deriv riemannZeta ρ))

/-- Saouter and te Riele's Gaussian-damped zeta-zero sum ($T = 74000$, $k = 3 \times 10^{-9}$):
$$
  h_{\mathrm{StR}}(y) = 2 \sum_{0 < \gamma < 74000}
    \frac{e^{-3 \cdot 10^{-9} \gamma^2}}{\|\rho \zeta'(\rho)\|}
    \cos\bigl(\gamma y - \arg(\rho \zeta'(\rho))\bigr).
$$ -/
noncomputable def saouterTeRieleSum (y : ℝ) : ℝ :=
  mertensGaussianSum 74000 (3 / 10 ^ 9) y

/-- **Saouter–te Riele's refined effective Mertens criterion** (Saouter–te Riele 2014, Theorem 1):
for every $y \in [e^7, e^{100}]$ satisfying $1 + 6 \times 10^{-8} < |h_{\mathrm{StR}}(y)| \le
\frac{11}{10}$, there exists $x \in \bigl(1, \exp\bigl(y + 2\sqrt{3 \times 10^{-9}\,y}\bigr)\bigr)$
such that $|h_{\mathrm{StR}}(y)| - 6 \times 10^{-8} < |M(x) / \sqrt{x}|$, where
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ is `TauCeti.moebiusSum x`. -/
@[eval_problem]
theorem saouter_te_riele_effective_mertens {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 100))
    (hlo : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y|)
    (hhi : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ)) :
    ∃ x ∈ Set.Ioo 1 (Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y))),
      |saouterTeRieleSum y| - (6 / 10 ^ 8 : ℝ) < |TauCeti.moebiusSum x / Real.sqrt x| := by
  sorry

end LeanEval.NumberTheory.SaouterTeRieleEffectiveMertens
