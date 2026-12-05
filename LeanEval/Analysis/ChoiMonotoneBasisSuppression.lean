import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import EvalTools.Markers

/-!
# Choi's Monotone Basis Suppression Theorem in $L^p(\mu)$

K. P. Choi (1992, *Trans. Amer. Math. Soc.* **330**, 509–529) determined the sharp suppression
unconditional constant $C_p$ ($1 < p < \infty$) for martingale transforms with multipliers in
$[0, 1]$ and proved that every monotone unconditional Schauder basis of real $L^p(0, 1)$ has
exact suppression constant $C_p$, characterized via Burkholder's biconcave Bellman majorant
method. Combined with the contractive-projection structure theorems of Andô (1966), Dor (1975),
and Aldous (1979) and Carathéodory's measure-algebra isomorphism theorem (Halmos 1950, §41
Theorem C), the sharp upper bound holds on every real $L^p(\mu)$ space and is attained with
equality by every monotone unconditional Schauder basis on every atomless measure space with
separable $L^p(\mu)$ and a positive finite-measure set.

## Main definitions

- `IsMonotone`: monotonicity predicate `∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1` for an
  `ℕ`-indexed unconditional Schauder basis `b`.
- `IsChoiBiconcaveMajorant`: existence of a separately concave majorant $U \colon \mathbb{R}^2 \to
  \mathbb{R}$ with $U(0, 0) \le 0$ and $|u|^r - c^r |u + w|^r \le U(u, w)$ for all $u, w$.
- `choiBellmanConstant`: the infimum of all $c \ge 0$ admitting a Burkholder–Choi biconcave
  majorant at $r^* = \max(r, r / (r - 1))$ for $r > 1$ (and $0$ for $r \le 1$).

## References

* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Theorems 1.1 and 1.2.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* T. Andô, *Contractive projections in $L_p$ spaces*, Pacific J. Math. **17** (1966), 391–405,
  doi:10.2140/pjm.1966.17.391.
* L. E. Dor, *On projections in $L_1$*, Ann. of Math. (2) **102** (1975), 463–474,
  doi:10.2307/1971039.
* D. J. Aldous, *Unconditional bases and martingales in $L_p(F)$*, Math. Proc. Cambridge Philos.
  Soc. **85** (1979), 117–123, doi:10.1017/S0305004100055547.
* P. R. Halmos, *Measure Theory*, Graduate Texts in Mathematics 18, Springer, 1950,
  doi:10.1007/978-1-4684-9440-2, §41 Theorem C.
-/

open MeasureTheory
open scoped ENNReal

namespace LeanEval.Analysis.ChoiMonotoneBasisSuppression

/-- An `ℕ`-indexed unconditional Schauder basis `b` of a normed `𝕜`-vector space `X` is
**monotone** if every initial-segment coordinate projection `b.proj (Finset.range n)` is a
contraction (`‖b.proj (Finset.range n)‖ ≤ 1`). -/
def IsMonotone {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1

/-- A constant `c` admits a **Burkholder–Choi biconcave majorant** at exponent `r` if there exists
`U : ℝ × ℝ → ℝ` with `U (0, 0) ≤ 0`, separately concave in each coordinate, and satisfying
`|u| ^ r - c ^ r * |u + w| ^ r ≤ U (u, w)` for all `u, w : ℝ`. -/
def IsChoiBiconcaveMajorant (r c : ℝ) : Prop :=
  ∃ U : ℝ × ℝ → ℝ,
    U (0, 0) ≤ 0 ∧
    (∀ u w : ℝ, |u| ^ r - c ^ r * |u + w| ^ r ≤ U (u, w)) ∧
    (∀ w : ℝ, ConcaveOn ℝ Set.univ (fun u ↦ U (u, w))) ∧
    (∀ u : ℝ, ConcaveOn ℝ Set.univ (fun w ↦ U (u, w)))

/-- The Burkholder–Choi Bellman constant at exponent `r`: for `1 < r`, the infimum of all `c ≥ 0`
admitting a biconcave majorant at `max r (r / (r - 1))`, and `0` for `r ≤ 1`. -/
noncomputable def choiBellmanConstant (r : ℝ) : ℝ :=
  if 1 < r then
    sInf { c : ℝ | 0 ≤ c ∧ IsChoiBiconcaveMajorant (max r (r / (r - 1))) c }
  else 0

/-- **Choi's monotone basis suppression theorem on general real $L^p(\mu)$ spaces (1992)**:
for every exponent $1 < p < \infty$, every measurable space $(\Omega, \mathcal{F})$ in any universe,
and every nonzero measure $\mu$ on $\Omega$:
1. Every monotone unconditional Schauder basis `b` of real $L^p(\mu)$ has suppression constant at
   most the Burkholder–Choi biconcave Bellman constant `choiBellmanConstant p.toReal`.
2. Whenever $L^p(\mu)$ is separable, $\mu$ is atomless, and $\Omega$ has a measurable set of
   positive finite measure, $L^p(\mu)$ admits a monotone unconditional Schauder basis (via
   Carathéodory's measure-algebra isomorphism to $[0, 1]$ and the Haar system) and every monotone
   unconditional Schauder basis `b` of $L^p(\mu)$ attains exact suppression constant
   `(b.nnNormProjBound : ℝ) = choiBellmanConstant p.toReal`.

References:
* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Theorems 1.1 and 1.2.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* T. Andô, *Contractive projections in $L_p$ spaces*, Pacific J. Math. **17** (1966), 391–405,
  doi:10.2140/pjm.1966.17.391.
* L. E. Dor, *On projections in $L_1$*, Ann. of Math. (2) **102** (1975), 463–474,
  doi:10.2307/1971039.
* D. J. Aldous, *Unconditional bases and martingales in $L_p(F)$*, Math. Proc. Cambridge Philos.
  Soc. **85** (1979), 117–123, doi:10.1017/S0305004100055547.
* P. R. Halmos, *Measure Theory*, Graduate Texts in Mathematics 18, Springer, 1950,
  doi:10.1007/978-1-4684-9440-2, §41 Theorem C. -/
@[eval_problem]
theorem choi_monotone_basis_suppression_Lp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [NeZero μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    (∀ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ), IsMonotone b →
      (b.nnNormProjBound : ℝ) ≤ choiBellmanConstant p.toReal) ∧
    (TopologicalSpace.SeparableSpace (Lp ℝ p μ) →
      (∃ s : Set Ω, MeasurableSet s ∧ 0 < μ s ∧ μ s < ⊤) →
      NoAtoms μ →
      (∃ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ), IsMonotone b) ∧
      ∀ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ), IsMonotone b →
        (b.nnNormProjBound : ℝ) = choiBellmanConstant p.toReal) := by
  sorry

end LeanEval.Analysis.ChoiMonotoneBasisSuppression
