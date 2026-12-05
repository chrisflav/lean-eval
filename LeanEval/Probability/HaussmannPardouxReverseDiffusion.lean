import EvalTools.Markers
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.BrownianMotion.Vector.Basic

/-!
# Haussmann–Pardoux Diffusion Time Reversal and Girsanov Relative-Entropy Stability

This file formalizes the time-reversal theorem for multidimensional additive-noise Itô diffusions
together with forward and reverse Kullback–Leibler divergence stability under approximate score
functions and perturbed initial distributions (U. G. Haussmann and E. Pardoux, *Time Reversal of
Diffusions*, Ann. Probab. **14**(4) (1986), 1188–1205; B. D. O. Anderson, *Reverse-time diffusion
equation models*, Stochastic Process. Appl. **12**(3) (1982), 313–326; P. Cattiaux, G. Conforti,
I. Gentil, and C. Léonard, *Time reversal of diffusion processes under a finite entropy condition*,
Ann. Inst. Henri Poincaré Probab. Stat. **59**(4) (2023), 1844–1881).

## Main definitions

* `IsFilteredBrownianVector`: a coordinate vector Brownian motion
  (`TauCeti.Probability.IsBrownianVector`) adapted to a filtration `ℱ` whose joint increments over
  `[s, t]` are independent of `ℱ s`.
* `logDensityScore`: the spatial logarithmic density score `∇_x log p(t, x)` on
  `EuclideanSpace ℝ (Fin d)`.
* `girsanovScorePenalty`: the path-space Girsanov score-mismatch relative-entropy penalty
  `ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in 0..T, b t ^ 2)`.
* `IsForwardAdditiveSDE`: a pathwise-continuous adapted realization on `[0, T]` of the forward
  additive-noise Itô SDE `dX_t = a(X_t, t) dt + b(t) dB_t`, using TauCeti's `IsItoIntegral`.
* `IsReverseAdditiveSDE`: a pathwise-continuous adapted realization on `[0, T]` of the approximate
  reverse-time additive-noise Itô SDE
  `dY_τ = (-a(Y_τ, T - τ) + b(T - τ)^2 sHat(T - τ, Y_τ)) dτ + b(T - τ) dW'_τ` on `[0, T - ε]` for
  every `ε ∈ (0, T)`, with initial law `ν₀`.
* `IsHaussmannPardouxRegular`: uniform ellipticity, global spatial Lipschitz drift, positive `C¹`
  marginal Lebesgue densities on `(0, T] × ℝ^d`, and uniform-on-`[ε, T]` linear growth and local
  Lipschitz regularity of `logDensityScore p`.

## Main statement

* `haussmann_pardoux_reverse_diffusion`: existence of a weak reverse SDE realization `Y` started
  from `ν₀` whose terminal law `P_R.map (Y T)` is mutually absolutely continuous with
  `P_F.map (X 0)` and satisfies both forward and reverse Kullback–Leibler divergence bounds with
  additive Girsanov penalty `girsanovScorePenalty b T δ`.
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace LeanEval.Probability.HaussmannPardouxReverseDiffusion

/-- `IsFilteredBrownianVector ℱ W P` states that `W : ι → ℝ≥0 → Ω → ℝ` is a coordinate vector
Brownian motion (`TauCeti.Probability.IsBrownianVector W P`) adapted to the filtration `ℱ` whose
joint increment vector `ω ↦ (i ↦ W i t ω - W i s ω)` for `s ≤ t` is independent of `ℱ s`. -/
structure IsFilteredBrownianVector {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop
    extends IsBrownianVector W P where
  /-- Each coordinate process `W i` is adapted to `ℱ`. -/
  adapted : ∀ i, Adapted ℱ (W i)
  /-- For `s ≤ t`, the joint increment vector `ω ↦ (i ↦ W i t ω - W i s ω)` is independent of
  `ℱ s`. -/
  indep_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance) (ℱ s) P

/-- Spatial logarithmic density score `∇_x (log p(t, ·))(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def logDensityScore {d : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun z ↦ Real.log (p t z)) x

/-- Path-space Girsanov score-mismatch relative-entropy penalty
`ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in 0..T, b t ^ 2)` on `[0, T]`. -/
def girsanovScorePenalty (b : ℝ → ℝ) (T δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2)

/-- Realization on `[0, T]` of the `d`-dimensional additive-noise forward Itô SDE
`dX_t = a(X_t, t) dt + b(t) dB_t` driven by `B`, with almost-surely continuous sample paths and
square-integrable initial state `X 0`. -/
structure IsForwardAdditiveSDE {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (B : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The initial state `X 0` belongs to `L²(P)`. -/
  memLp_init : MemLp (X 0) 2 P
  /-- At every nonnegative time `t ≤ T`, `X t` is strongly `ℱ t`-measurable. -/
  adapted_on : ∀ t : ℝ≥0, (t : ℝ) ≤ T → StronglyMeasurable[ℱ t] (X t)
  /-- Almost every sample path of `X` is continuous on `[0, T]`. -/
  continuousOn_ae : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)
  /-- Pathwise Lebesgue integrability of each drift coordinate `s ↦ a(X_s, s)_i` on `[0, t]`. -/
  drift_integrable_ae : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin d,
    ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ a (X s ω) s i) volume 0 t
  /-- Coordinatewise Itô integral identity on `[0, T]`, expressed via `IsItoIntegral`. -/
  integral_eq : ∀ i : Fin d, ∃ I : ℝ≥0 → Ω → ℝ,
    IsItoIntegral ℱ P (B i) (fun s _ ↦ (Set.Icc 0 T).indicator b (s : ℝ)) I ∧
    ∀ t : ℝ≥0, (t : ℝ) ∈ Set.Icc (0 : ℝ) T → ∀ᵐ ω ∂P,
      X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), a (X s ω) s i) + I t ω

/-- Realization on `[0, T]` of the approximate reverse-time additive-noise Itô SDE
`dY_τ = (-a(Y_τ, T - τ) + b(T - τ)^2 sHat(T - τ, Y_τ)) dτ + b(T - τ) dW'_τ` on `[0, T - ε]` for
every `ε ∈ (0, T)`, with continuous sample paths on the closed interval `[0, T]` and initial law
`ν₀`. -/
structure IsReverseAdditiveSDE {d : ℕ} {Ω' : Type u} [mΩ' : MeasurableSpace Ω']
    (ℱ' : Filtration ℝ≥0 mΩ') (P' : Measure Ω')
    (W' : Fin d → ℝ≥0 → Ω' → ℝ) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ → ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The initial marginal `P'.map (Y 0)` equals `ν₀`. -/
  init_law : P'.map (Y 0) = ν₀
  /-- The initial state `Y 0` belongs to `L²(P')`. -/
  memLp_init : MemLp (Y 0) 2 P'
  /-- At every nonnegative time `τ ≤ T`, `Y τ` is strongly `ℱ' τ`-measurable. -/
  adapted_on : ∀ τ : ℝ≥0, (τ : ℝ) ≤ T → StronglyMeasurable[ℱ' τ] (Y τ)
  /-- Almost every sample path of `Y` extends continuously to the closed interval `[0, T]`. -/
  continuousOn_ae : ∀ᵐ ω' ∂P', ContinuousOn (fun τ ↦ Y τ ω') (Set.Icc 0 T)
  /-- Pathwise Lebesgue integrability of the reverse drift on `[0, T - ε]` for every
  `ε ∈ (0, T)`. -/
  drift_integrable_ae : ∀ ε ∈ Set.Ioo (0 : ℝ) T, ∀ τ ∈ Set.Icc (0 : ℝ) (T - ε), ∀ i : Fin d,
    ∀ᵐ ω' ∂P', IntervalIntegrable
      (fun u ↦ -a (Y u ω') (T - u) i + b (T - u) ^ 2 * sHat (T - u) (Y u ω') i) volume 0 τ
  /-- Coordinatewise reverse Itô integral identity on `[0, T - ε]` for every `ε ∈ (0, T)`,
  expressed via `IsItoIntegral`. -/
  integral_eq : ∀ i : Fin d, ∃ I : ℝ≥0 → Ω' → ℝ,
    IsItoIntegral ℱ' P' (W' i) (fun u _ ↦ (Set.Icc 0 T).indicator b (T - (u : ℝ))) I ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ≥0, (τ : ℝ) ∈ Set.Icc (0 : ℝ) (T - ε) →
      ∀ᵐ ω' ∂P',
        Y τ ω' i = Y 0 ω' i +
          (∫ u in (0 : ℝ)..(τ : ℝ),
            (-a (Y u ω') (T - u) i + b (T - u) ^ 2 * sHat (T - u) (Y u ω') i)) + I τ ω'

/-- Haussmann–Pardoux regularity conditions on `[0, T]` for an additive-noise diffusion `X` with
drift `a`, uniformly elliptic diffusion coefficient `b`, and positive `C¹` marginal Lebesgue
densities `p` on `(0, T] × ℝ^d` whose score `logDensityScore p` has linear growth and is locally
Lipschitz on closed balls uniformly on `[ε, T]` for every `ε ∈ (0, T)`. -/
structure IsHaussmannPardouxRegular {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (P_F : Measure Ω) (T bMin bMax L_a : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Strictly positive terminal horizon `T > 0`. -/
  horizon_pos : 0 < T
  /-- Uniform ellipticity lower bound `bMin > 0`. -/
  ellipticity_pos : 0 < bMin
  /-- Nonnegative spatial Lipschitz and origin bound `L_a ≥ 0` on the drift `a`. -/
  lipschitz_nonneg : 0 ≤ L_a
  /-- Joint Borel measurability of `(x, t) ↦ a x t`. -/
  drift_measurable : Measurable (Function.uncurry a)
  /-- Uniform spatial `L_a`-Lipschitz continuity of `a(·, t)` on `[0, T]`. -/
  drift_lipschitz : ∀ t ∈ Set.Icc 0 T, ∀ x y, ‖a x t - a y t‖ ≤ L_a * ‖x - y‖
  /-- Uniform bound `‖a 0 t‖ ≤ L_a` at the origin on `[0, T]`. -/
  drift_zero_le : ∀ t ∈ Set.Icc 0 T, ‖a 0 t‖ ≤ L_a
  /-- Continuity of the scalar diffusion coefficient `b` on `[0, T]`. -/
  diffusion_continuousOn : ContinuousOn b (Set.Icc 0 T)
  /-- Uniform two-sided bounds `bMin ≤ |b t| ≤ bMax` on `[0, T]`. -/
  diffusion_bounds : ∀ t ∈ Set.Icc 0 T, bMin ≤ |b t| ∧ |b t| ≤ bMax
  /-- At every positive time `t ∈ (0, T]`, `P_F.map (X t)` has Lebesgue density `p t`. -/
  marginal_hasDensity : ∀ t ∈ Set.Ioc 0 T,
    P_F.map (X t) = Measure.withDensity volume (fun x ↦ ENNReal.ofReal (p t x))
  /-- Strict positivity `p t x > 0` everywhere on `(0, T] × ℝ^d`. -/
  density_pos : ∀ t ∈ Set.Ioc 0 T, ∀ x, 0 < p t x
  /-- Joint `C¹` regularity of `(t, x) ↦ p t x` on `(0, T] × ℝ^d`. -/
  density_contDiffOn : ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioc 0 T ×ˢ Set.univ)
  /-- Spatial differentiability of `x ↦ p t x` on `ℝ^d` for every `t ∈ (0, T]`. -/
  density_differentiable : ∀ t ∈ Set.Ioc 0 T, Differentiable ℝ (p t)
  /-- Uniform linear growth of `logDensityScore p` on `[ε, T] × ℝ^d` for every `ε ∈ (0, T)`. -/
  score_linear_growth : ∀ ε ∈ Set.Ioo 0 T, ∃ K ≥ 0, ∀ t ∈ Set.Icc ε T, ∀ x,
    ‖logDensityScore p t x‖ ≤ K * (1 + ‖x‖)
  /-- Local Lipschitz continuity of `logDensityScore p` on closed balls uniformly on `[ε, T]`. -/
  score_loc_lipschitz : ∀ ε ∈ Set.Ioo 0 T, ∀ R > 0, ∃ L_R ≥ 0, ∀ t ∈ Set.Icc ε T,
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖logDensityScore p t x - logDensityScore p t y‖ ≤ L_R * ‖x - y‖

/-- **Haussmann–Pardoux Diffusion Time Reversal and Girsanov Relative-Entropy Stability**:
given a forward additive-noise SDE realization `X` on `[0, T]` satisfying
`IsHaussmannPardouxRegular` with positive `C¹` marginal densities `p`, a continuous approximate
score `sHat` on `(0, T] × ℝ^d` satisfying `‖sHat t x - logDensityScore p t x‖ ≤ δ` (`δ ≥ 0`), and
a square-integrable initial probability measure `ν₀` mutually absolutely continuous with
`P_F.map (X T)`, there exist a filtered probability space `(Ω', mΩ', P_R, ℱ')` in universe `u`, a
filtered coordinate Brownian motion `W'`, and a reverse SDE realization `Y` on `[0, T]` started
from `ν₀` whose terminal law `P_R.map (Y T)` is mutually absolutely continuous with `P_F.map (X 0)`
and obeys both forward and reverse Kullback–Leibler divergence bounds with Girsanov penalty
`(1 / 2) * δ ^ 2 * ∫ t in 0..T, b t ^ 2`. -/
@[eval_problem]
theorem haussmann_pardoux_reverse_diffusion {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P_F : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianVector ℱ B P_F)
    {T bMin bMax L_a : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {b : ℝ → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hReg : IsHaussmannPardouxRegular P_F T bMin bMax L_a a b X p)
    (hFwd : IsForwardAdditiveSDE ℱ P_F B T a b X)
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsHat_cont : ContinuousOn (Function.uncurry sHat) (Set.Ioc 0 T ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsHat_err : ∀ t ∈ Set.Ioc 0 T, ∀ x, ‖sHat t x - logDensityScore p t x‖ ≤ δ)
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν₀]
    (hν₀_memLp : MemLp id 2 ν₀)
    (hν₀_ac : ν₀ ≪ P_F.map (X T)) (hXT_ac : P_F.map (X T) ≪ ν₀) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin d → ℝ≥0 → Ω' → ℝ)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)),
      IsFilteredBrownianVector ℱ' W' P_R ∧
      IsReverseAdditiveSDE ℱ' P_R W' T a b sHat ν₀ Y ∧
      (P_R.map (Y T) ≪ P_F.map (X 0) ∧ P_F.map (X 0) ≪ P_R.map (Y T)) ∧
      InformationTheory.klDiv (P_R.map (Y T)) (P_F.map (X 0)) ≤
        InformationTheory.klDiv ν₀ (P_F.map (X T)) + girsanovScorePenalty b T δ ∧
      InformationTheory.klDiv (P_F.map (X 0)) (P_R.map (Y T)) ≤
        InformationTheory.klDiv (P_F.map (X T)) ν₀ + girsanovScorePenalty b T δ := by
  sorry

end LeanEval.Probability.HaussmannPardouxReverseDiffusion
