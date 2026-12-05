import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import EvalTools.Markers

namespace LeanEval.Probability.BentkusConvexBerryEsseen

/-!
# Bentkus's multivariate Berry–Esseen theorem over convex sets

For mutually independent centered `L³` random vectors `X 0, ..., X (n - 1)` in `ℝ^p` (`1 ≤ p`)
whose sum has positive-definite covariance matrix `S`, every measurable convex set `A ⊆ ℝ^p`
satisfies the multivariate Berry–Esseen bound

`|P(∑ i, X_i ∈ A) - N(0, S)(A)| ≤ 400 · p^(1/4) · ∑ i, E[‖S^(-1/2) X_i‖^3]`.

Originally established with explicit constant `400` by V. Bentkus (2003, i.i.d. case; 2005,
independent non-identically distributed Lyapunov bound), and sharpened to `42 p^(1/4) + 16` by
M. Raič (2019).
-/

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

/-- **Bentkus's multivariate Berry–Esseen theorem over convex sets** (Bentkus 2003, 2005;
Raič 2019): for mutually independent centered `L³` random vectors `X 0, ..., X (n - 1)` in
`EuclideanSpace ℝ (Fin p)` (`1 ≤ p`) whose sum has positive-definite covariance matrix `S`,
every measurable convex set `A ⊆ ℝ^p` satisfies
`|P(∑ i, X_i ∈ A) - N(0, S)(A)| ≤ 400 · p^(1/4) · ∑ i, E[‖S^(-1/2) X_i‖^3]`. -/
@[eval_problem]
theorem bentkus_convex_berryEsseen
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (h_indep : iIndepFun X P)
    (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin p, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    {A : Set (EuclideanSpace ℝ (Fin p))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) :
    |P.real {ω | (∑ i, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| ≤
      400 * (p : ℝ) ^ ((1 : ℝ) / 4) *
        ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  sorry

end LeanEval.Probability.BentkusConvexBerryEsseen
