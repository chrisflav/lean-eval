import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.NumberTheory.DiophantineApproximation.SimultaneousExponent
import EvalTools.Markers

namespace LeanEval.NumberTheory.KimLiaoUniformInhomogeneousDimension

/-!
# Kim–Liao Hausdorff Dimension Formula for Uniform Inhomogeneous Irrational Rotations

For an irrational number $\alpha \in [0, 1)$ and $\tau > 0$, the set of Dirichlet uniformly
well-approximated numbers (uniform inhomogeneous approximation set) is
$$\mathcal{U}_\tau[\alpha] = \bigl\{\gamma \in [0, 1) : \forall^{\infty} Q \in \mathbb{N},\;
  \exists\, 1 \le q \le Q,\; \|q\alpha - \gamma\|_{\mathbb{Z}} < Q^{-\tau}\bigr\}.$$

Let $w(\alpha) = \sup\{w \ge 0 : \exists^{\infty} q \ge 1,\; \|q\alpha\|_{\mathbb{Z}} \le q^{-w}\}$
be the Diophantine approximation exponent of $\alpha$ (`TauCeti.simultaneousExponent ![α]`, which
equals $\mu(\alpha) - 1$ where $\mu(\alpha)$ is the irrationality exponent). D. H. Kim and L. Liao
(*Dirichlet uniformly well-approximated numbers*, *Int. Math. Res. Not. IMRN* **2019** (2019),
no. 24, 7691–7732, Theorem 1) determined the exact Hausdorff dimension of $\mathcal{U}_\tau[\alpha]$
for every irrational $\alpha \in [0, 1)$ with $w(\alpha) > 1$ across all four open regimes of
$\tau > 0$:
- $\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha]) = 1$ for $0 < \tau < 1 / w(\alpha)$;
- $\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha]) = 0$ for $\tau > w(\alpha)$;
- explicit `liminf` formulas along the subcritical and supercritical subsequences of continued
  fraction convergent denominators of $\alpha$ on $1 / w(\alpha) < \tau < 1$ and
  $1 < \tau < w(\alpha)$, respectively.

The nearest-integer distance `TauCeti.distInt` and simultaneous exponent
`TauCeti.simultaneousExponent` are imported from `TauCeti`.
-/

/-- One-sided uniform inhomogeneous rotation approximation set
$\mathcal{U}_\tau[\alpha] \subseteq [0, 1)$, consisting of $\gamma \in [0, 1)$ such that for all
sufficiently large $Q \in \mathbb{N}$ there exists $1 \le q \le Q$ with
$\|q\alpha - \gamma\|_{\mathbb{Z}} < Q^{-\tau}$. -/
def uniformInhomApproxSet (α τ : ℝ) : Set ℝ :=
  {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℕ,
    1 ≤ q ∧ q ≤ Q ∧ TauCeti.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ)}

/-- Set $\{q_j(\alpha) : j \ge 1,\ q_j(\alpha)\,\|q_j(\alpha)\alpha\|_{\mathbb{Z}}^\tau < 1\}$ of
subcritical Kim–Liao convergent denominators for $1 / w(\alpha) < \tau < 1$. -/
def kimLiaoSubseqSetSub (α τ : ℝ) : Set ℕ :=
  {n : ℕ | (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
    (n : ℝ) * TauCeti.distInt ((n : ℝ) * α) ^ τ < 1}

/-- Set $\{q_j(\alpha) : j \ge 1,\ q_j(\alpha)^\tau \|q_j(\alpha)\alpha\|_{\mathbb{Z}} < 2\}$ of
supercritical Kim–Liao convergent denominators for $1 < \tau < w(\alpha)$. -/
def kimLiaoSubseqSetSup (α τ : ℝ) : Set ℕ :=
  {n : ℕ | (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
    (n : ℝ) ^ τ * TauCeti.distInt ((n : ℝ) * α) < 2}

/-- Strictly increasing enumeration $(n_k)_{k \ge 0}$ of `kimLiaoSubseqSetSub α τ`. -/
noncomputable def kimLiaoSubseqSub (α τ : ℝ) (k : ℕ) : ℕ :=
  Nat.nth (· ∈ kimLiaoSubseqSetSub α τ) k

/-- Strictly increasing enumeration $(n_k)_{k \ge 0}$ of `kimLiaoSubseqSetSup α τ`. -/
noncomputable def kimLiaoSubseqSup (α τ : ℝ) (k : ℕ) : ℕ :=
  Nat.nth (· ∈ kimLiaoSubseqSetSup α τ) k

/-- **Kim–Liao Hausdorff dimension theorem for uniform inhomogeneous irrational rotations**
(D. H. Kim and L. Liao, *Dirichlet uniformly well-approximated numbers*, *Int. Math. Res. Not. IMRN*
**2019** (2019), no. 24, 7691–7732, Theorem 1, DOI: `10.1093/imrn/rny015`): for every irrational
$\alpha \in [0, 1)$ with $w(\alpha) > 1$ and every $\tau > 0$,
$\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha])$ equals $1$ for $\tau < 1 / w(\alpha)$, $0$ for
$\tau > w(\alpha)$, and the respective continued-fraction `liminf` formulas on the subcritical
interval $1 / w(\alpha) < \tau < 1$ and supercritical interval $1 < \tau < w(\alpha)$. -/
@[eval_problem]
theorem kim_liao_dimH_uniformInhomApproxSet {α τ : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hw : 1 < TauCeti.simultaneousExponent ![α]) (hτ : 0 < τ) :
    (ENNReal.ofReal τ < (TauCeti.simultaneousExponent ![α])⁻¹ →
      dimH (uniformInhomApproxSet α τ) = 1) ∧
    ((TauCeti.simultaneousExponent ![α])⁻¹ < ENNReal.ofReal τ → τ < 1 →
      dimH (uniformInhomApproxSet α τ) =
        Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
          (Real.log ((kimLiaoSubseqSub α τ k : ℝ) ^ (1 + 1 / τ) *
              ∏ j ∈ Finset.range k,
                (kimLiaoSubseqSub α τ j : ℝ) ^ (1 / τ) *
                  TauCeti.distInt ((kimLiaoSubseqSub α τ j : ℝ) * α)) /
            Real.log ((kimLiaoSubseqSub α τ k : ℝ) *
              (TauCeti.distInt ((kimLiaoSubseqSub α τ k : ℝ) * α))⁻¹)))
          Filter.atTop) ∧
    (1 < τ → ENNReal.ofReal τ < TauCeti.simultaneousExponent ![α] →
      dimH (uniformInhomApproxSet α τ) =
        Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
          (-Real.log (∏ j ∈ Finset.range k,
              (kimLiaoSubseqSup α τ j : ℝ) *
                TauCeti.distInt ((kimLiaoSubseqSup α τ j : ℝ) * α) ^ (1 / τ)) /
            Real.log ((kimLiaoSubseqSup α τ k : ℝ) *
              (TauCeti.distInt ((kimLiaoSubseqSup α τ k : ℝ) * α))⁻¹)))
          Filter.atTop) ∧
    (TauCeti.simultaneousExponent ![α] < ENNReal.ofReal τ →
      dimH (uniformInhomApproxSet α τ) = 0) := by
  sorry

end LeanEval.NumberTheory.KimLiaoUniformInhomogeneousDimension
