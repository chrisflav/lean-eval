import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
import EvalTools.Markers

/-!
# Levin–Lubinsky Bulk Universality for Varying Exponential Weights

This file states the Levin–Lubinsky / Totik bulk universality theorem and diagonal
Christoffel–Darboux asymptotics for continuous varying exponential orthogonal polynomial
weights $w_n(x) = \mathrm{e}^{-n V(x)}$ on $\mathbb{R}$ under $C^2$ admissible confining
potentials $V : \mathbb{R} \to \mathbb{R}$:

* E. Levin and D. S. Lubinsky, *Universality limits in the bulk for varying measures*,
  Adv. Math. **219** (2008), no. 3, 743–779 (Theorem 1.1 & Lemma 3.3),
  DOI `10.1016/j.aim.2008.06.010`.
* V. Totik, *Asymptotics for Christoffel functions with varying weights*,
  Adv. in Appl. Math. **25** (2000), no. 4, 322–351 (Theorem 1.1),
  DOI `10.1006/aama.2000.0698`.
* E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*,
  Grundlehren der mathematischen Wissenschaften **316**, Springer, Berlin, 1997
  (Theorems I.1.3 & III.2.1), DOI `10.1007/978-3-662-03329-6`.
* P. Deift, T. Kriecherbauer, and K. T.-R. McLaughlin, *New results on the equilibrium measure
  for logarithmic potentials in the presence of an external field*,
  J. Approx. Theory **95** (1998), no. 3, 388–475 (Theorem 1.34),
  DOI `10.1006/jath.1997.3229`.
-/

namespace LeanEval.Analysis.LevinLubinskyBulkUniversality

open Filter MeasureTheory Polynomial Set
open scoped BigOperators ContDiff ENNReal Polynomial Real Topology

noncomputable section

/-- The extended positive logarithmic kernel $K_+(z, w) \in [0, \infty]$: $+\infty$ at $z = w$,
and $\log^+(\|z - w\|^{-1}) = (-\log\|z - w\|)_+$ for $z \neq w$. -/
def extLogPosKernel (z w : ℂ) : ℝ≥0∞ :=
  if z = w then ⊤ else ENNReal.ofReal (log⁺ ‖z - w‖⁻¹)

/-- Extended $[-\infty, +\infty]$-valued logarithmic potential of a Borel measure $\mu$ on
$\mathbb{C}$:
$U_*^\mu(z) = \int_{\mathbb{C}} K_+(z, w)\,d\mu(w) - \int_{\mathbb{C}} \log^+\|z - w\|\,d\mu(w)$. -/
def extLogPotentialℂ (μ : Measure ℂ) (z : ℂ) : EReal :=
  ((∫⁻ w, extLogPosKernel z w ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ : ℝ≥0∞) : EReal)

/-- Extended logarithmic potential $U_*^\nu(z)$ of a real Borel measure $\nu$, defined via
pushforward along `Complex.ofReal : ℝ → ℂ`. -/
def extLogPotential (ν : Measure ℝ) (z : ℂ) : EReal :=
  extLogPotentialℂ (ν.map Complex.ofReal) z

/-- A Borel measure `μ` on `ℝ` is a (regular) *external-field equilibrium measure* for `V : ℝ → ℝ`
if `μ` is a compactly supported probability measure with finite positive logarithmic energy and
admits a Robin constant `ℓ : ℝ` such that `2 U_*^μ(x) + V(x) ≥ ℓ` everywhere on `ℝ` and
`2 U_*^μ(x) + V(x) = ℓ` on `μ.support`. -/
def IsExternalFieldEquilibrium (V : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
    (∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂(μ.prod μ) < ⊤) ∧
    ∃ ℓ : ℝ,
      (∀ x : ℝ, (ℓ : EReal) ≤
        extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal)) ∧
      (∀ x ∈ μ.support,
        extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal) = (ℓ : EReal))

/-- The `n`-th monic orthogonal polynomial constructed by Gram–Schmidt orthogonalization of the
monomial basis `{X^n}` on `s : Set ℝ` with respect to the weight `w : ℝ → ℝ`. -/
def gramSchmidtMonicPoly (s : Set ℝ) (w : ℝ → ℝ) : ℕ → ℝ[X] :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    X ^ n - ∑ j ∈ (Finset.range n).attach,
      C ((∫ x in s, x ^ n * (rec j.1 (Finset.mem_range.mp j.2)).eval x * w x) /
        (∫ x in s, ((rec j.1 (Finset.mem_range.mp j.2)).eval x) ^ 2 * w x)) *
      rec j.1 (Finset.mem_range.mp j.2)

/-- The `n`-th Gram–Schmidt squared norm `∫ x in s, (P_n(x))^2 * w(x)`. -/
def gramSchmidtNormSq (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in s, ((gramSchmidtMonicPoly s w n).eval x) ^ 2 * w x

/-- The `n`-th Christoffel–Darboux reproducing kernel
`K_n(z, y) = ∑_{j=0}^{n-1} P_j(z) P_j(y) / h_j`. -/
def christoffelDarbouxKernel (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (P j).eval z * (P j).eval y / h j

/-- A real external field `V : ℝ → ℝ` is an *admissible confining potential* if `V` is continuous
and satisfies the superlogarithmic growth condition `V(x) / log(1 + x^2) → +∞` as `|x| → ∞`. -/
def IsAdmissibleConfiningPotential (V : ℝ → ℝ) : Prop :=
  Continuous V ∧ Tendsto (fun x : ℝ ↦ V x / Real.log (1 + x ^ 2)) (cocompact ℝ) atTop

/-- The `n`-th varying exponential weight `w_n(x) = exp (-n * V(x))` associated with an external
potential `V : ℝ → ℝ`. -/
def varyingExpWeight (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * V x)

/-- The `n`-th weighted varying Christoffel–Darboux kernel
`k_n(x, y) = √(w_n(x) w_n(y)) ∑_{j=0}^{n-1} P_j^{(n)}(x) P_j^{(n)}(y) / h_j^{(n)}`. -/
def varyingExpKernel (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.sqrt (varyingExpWeight V n x * varyingExpWeight V n y) *
    christoffelDarbouxKernel
      (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n))
      (gramSchmidtNormSq Set.univ (varyingExpWeight V n)) n x y

/-- Dyson's sine kernel `K_sin(x, y) = sinc (π (x - y))`. -/
def sineKernel (x y : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x - y))

/-- **Levin–Lubinsky / Totik bulk universality and diagonal Christoffel–Darboux asymptotics**
for continuous varying exponential weights $w_n(x) = \mathrm{e}^{-n V(x)}$ under $C^2$ admissible
confining potentials: there exists a continuous nonnegative density $\kappa_V : \mathbb{R} \to
\mathbb{R}$ whose weighted Lebesgue measure satisfies `IsExternalFieldEquilibrium V`, such that
$(n + 1)^{-1} \mathsf{k}_{n+1}(x, x) \to \kappa_V(x)$ uniformly on compact subsets of
$\{x \mid \kappa_V(x) > 0\}$, the global diagonal Christoffel–Darboux bound
$\mathsf{k}_n(x, x) \le C_{\mathrm{diag}} n$ holds for all $n \ge 1$ and $x \in \mathbb{R}$, and
around every bulk point $\kappa_V(x^*) > 0$ the rescaled kernel converges locally uniformly on
$\mathbb{R} \times \mathbb{R}$ to `sineKernel`. -/
@[eval_problem]
theorem levinLubinsky_bulk_universality {V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_c2 : ContDiff ℝ 2 V) :
    ∃ κ_V : ℝ → ℝ,
      Continuous κ_V ∧
      (∀ x : ℝ, 0 ≤ κ_V x) ∧
      IsExternalFieldEquilibrium V
        (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ∧
      (∀ {K : Set ℝ}, IsCompact K → (∀ x ∈ K, 0 < κ_V x) →
        TendstoUniformlyOn
          (fun (n : ℕ) (x : ℝ) ↦ ((n + 1 : ℝ))⁻¹ * varyingExpKernel V (n + 1) x x)
          κ_V Filter.atTop K) ∧
      (∃ C_diag > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
        varyingExpKernel V n x x ≤ C_diag * (n : ℝ)) ∧
      (∀ {xStar : ℝ}, 0 < κ_V xStar → ∀ {K : Set (ℝ × ℝ)}, IsCompact K →
        TendstoUniformlyOn
          (fun (n : ℕ) (p : ℝ × ℝ) ↦
            (κ_V xStar * (n + 1 : ℝ))⁻¹ *
              varyingExpKernel V (n + 1)
                (xStar + p.1 / (κ_V xStar * (n + 1 : ℝ)))
                (xStar + p.2 / (κ_V xStar * (n + 1 : ℝ))))
          (Function.uncurry sineKernel) Filter.atTop K) := by
  sorry

end

end LeanEval.Analysis.LevinLubinskyBulkUniversality
