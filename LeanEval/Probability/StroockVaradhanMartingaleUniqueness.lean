import EvalTools.Markers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Stroock–Varadhan Uniqueness for the Multidimensional Martingale Problem

This file formalizes the Stroock–Varadhan uniqueness theorem for the multidimensional
martingale problem associated with a uniformly elliptic second-order diffusion generator
with bounded Borel measurable drift `b : (Fin n → ℝ) → Fin n → ℝ` and bounded, symmetric,
entrywise continuous, uniformly elliptic diffusion matrix
`A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`
(D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with continuous coefficients, I & II*,
Comm. Pure Appl. Math. **22** (1969), 345–400 & 479–530; *Multidimensional Diffusion Processes*,
Grundlehren math. Wiss. **233**, Springer-Verlag, 1979, Theorem 7.2.1, Corollary 6.2.4,
Theorem 6.3.2).

## Main definitions

* `coordPartial`: coordinate partial derivative `∂_i F(x)` on `ι → ℝ` via `lineDeriv`.
* `multivariateDiffusionGenerator`: the second-order differential operator
  `(L_{b, A} f)(x) = ∑ i, b_i(x) ∂_i f(x) + (1 / 2) ∑ i, ∑ j, A_{ij}(x) ∂_i ∂_j f(x)`.
* `CompactSupportC2Domain`: the test-function space `C^2_c(E)`.
* `continuousPathOf`: canonical continuous-path representative in `C(ℝ≥0, E)` of a process
  `X : ℝ≥0 → Ω → E`.
* `IsUniformlyEllipticBoundedDiffusion`: bounded measurable drift and bounded, continuous,
  symmetric, uniformly elliptic diffusion matrix.
* `dynkinProcess`, `IsMartingaleProblemSolution`: the Dynkin compensated process and the
  Stroock–Varadhan martingale problem on a filtered probability space.

## Main statement

* `stroock_varadhan_martingale_problem_uniqueness`: any two adapted, almost surely continuous
  solutions of the martingale problem for `(multivariateDiffusionGenerator b A, C^2_c(ℝ^n))`
  with uniformly elliptic bounded coefficients `(b, A)` and equal initial distributions have
  the same continuous-path law in `C(ℝ≥0, Fin n → ℝ)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LeanEval.Probability.StroockVaradhanMartingaleUniqueness

/-- Coordinate partial derivative `∂_i F(x)` on `ι → ℝ`, defined as the directional derivative
along the `i`-th standard basis vector `Pi.single i 1`. -/
def coordPartial {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  lineDeriv ℝ F x (Pi.single i 1)

/-- Second-order multivariate diffusion generator on `ι → ℝ` with drift `b` and diffusion matrix
`A`: `(L_{b, A} f)(x) = ∑ i, b_i(x) ∂_i f(x) + (1 / 2) ∑ i, ∑ j, A_{ij}(x) ∂_i ∂_j f(x)`. -/
def multivariateDiffusionGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, b x i * coordPartial i f x +
    (1 / 2 : ℝ) * ∑ i, ∑ j, A x i j * coordPartial i (coordPartial j f) x

/-- The set `C^2_c(E)` of twice continuously differentiable real-valued functions on a real normed
space `E` with compact support. -/
def CompactSupportC2Domain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E → ℝ) :=
  {f | ContDiff ℝ 2 f ∧ HasCompactSupport f}

/-- Canonical continuous-path representative of a stochastic process `X : ℝ≥0 → Ω → E`: at every
`ω` whose sample path `t ↦ X t ω` is continuous it returns that path in `C(ℝ≥0, E)`, defaulting
to the constant trajectory at `X 0 ω` otherwise. -/
def continuousPathOf {Ω E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E) (ω : Ω) :
    C(ℝ≥0, E) :=
  @dite _ (Continuous (fun t ↦ X t ω)) (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ X t ω, h⟩)
    (fun _ ↦ ContinuousMap.const ℝ≥0 (X 0 ω))

/-- Uniformly elliptic bounded diffusion coefficients `(b, A)` on `ι → ℝ`:
1. `b : (ι → ℝ) → ι → ℝ` is Borel measurable and uniformly bounded,
2. `A : (ι → ℝ) → Matrix ι ι ℝ` is entrywise continuous, symmetric, and uniformly bounded, and
3. `A` satisfies a uniform lower ellipticity bound `λ ∑ i, ξ_i^2 ≤ ∑ i, ∑ j, A(x)_{ij} ξ_i ξ_j`
   for some `λ > 0`. -/
def IsUniformlyEllipticBoundedDiffusion {ι : Type*} [Fintype ι]
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  Measurable b ∧
    (∃ C_b : ℝ, ∀ x i, |b x i| ≤ C_b) ∧
    (∀ i j, Continuous (fun x ↦ A x i j)) ∧
    (∀ x, (A x).IsSymm) ∧
    (∃ C_A : ℝ, ∀ x i j, |A x i j| ≤ C_A) ∧
    ∃ lam : ℝ, 0 < lam ∧
      ∀ x (ξ : ι → ℝ), lam * ∑ i : ι, (ξ i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, A x i j * ξ i * ξ j

/-- For an operator `L : (E → ℝ) → E → ℝ`, a process `X : ℝ≥0 → Ω → E`, and an observable
`f : E → ℝ`, the Dynkin compensated process is
`M_t^f(ω) = f(X_t(ω)) - f(X_0(ω)) - ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)`. -/
def dynkinProcess {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E)
    (f : E → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)

/-- A process `X : ℝ≥0 → Ω → E` solves the Stroock–Varadhan martingale problem for `(L, 𝒟)`
relative to `ℱ` under `P` if for every `f ∈ 𝒟`, for each `t : ℝ≥0` and `P`-almost every `ω`,
the trajectory `s ↦ L f (X s.toNNReal ω)` is interval-integrable on `[0, t]`, and
`dynkinProcess L X f` is an `ℱ`-martingale under `P`. -/
def IsMartingaleProblemSolution {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 →
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ L f (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
      Martingale (dynkinProcess L X f) ℱ P

/-- **Stroock–Varadhan Uniqueness Theorem for the Multidimensional Martingale Problem**:
let `b : (Fin n → ℝ) → Fin n → ℝ` be Borel measurable and uniformly bounded, and let
`A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ` be entrywise continuous, symmetric, uniformly
bounded, and uniformly elliptic (`IsUniformlyEllipticBoundedDiffusion b A`). If two filtered
probability spaces `(Ω₁, ℱ₁, P₁)` and `(Ω₂, ℱ₂, P₂)` carry adapted, almost surely continuous
processes `X₁, X₂` solving `IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)`
over `CompactSupportC2Domain (Fin n → ℝ)` with equal initial distributions
`P₁.map (X₁ 0) = P₂.map (X₂ 0)`, then `X₁` and `X₂` have the same continuous-path law:
`P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂)`. -/
@[eval_problem]
theorem stroock_varadhan_martingale_problem_uniqueness
    {n : ℕ} {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {b : (Fin n → ℝ) → Fin n → ℝ} {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hcoeff : IsUniformlyEllipticBoundedDiffusion b A)
    {X₁ : ℝ≥0 → Ω₁ → (Fin n → ℝ)} {X₂ : ℝ≥0 → Ω₂ → (Fin n → ℝ)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (had₁ : Adapted ℱ₁ X₁) (had₂ : Adapted ℱ₂ X₂)
    (hcont₁ : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ X₁ t ω))
    (hcont₂ : ∀ᵐ ω ∂P₂, Continuous (fun t ↦ X₂ t ω))
    (hinit : P₁.map (X₁ 0) = P₂.map (X₂ 0))
    (hsol₁ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (CompactSupportC2Domain (Fin n → ℝ)) ℱ₁ X₁ P₁)
    (hsol₂ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (CompactSupportC2Domain (Fin n → ℝ)) ℱ₂ X₂ P₂) :
    P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂) := by
  sorry

end LeanEval.Probability.StroockVaradhanMartingaleUniqueness
