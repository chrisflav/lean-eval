import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PDE.HeatKernel.Basic
import EvalTools.Markers

/-!
# Dongyi Wei's $8\pi$ Critical-Mass Dichotomy for the 2D Patlak–Keller–Segel Equation

This file states Dongyi Wei's sharp critical-mass $8\pi$ global well-posedness versus finite-time
blow-up dichotomy for the two-dimensional parabolic–elliptic Patlak–Keller–Segel chemotaxis
system on `ℝ²`:
$$\partial_t n = \Delta n - \nabla \cdot (n \nabla c), \qquad (-\Delta) c = n.$$

Using the canonical heat kernel `TauCeti.heatKernel` from `TauCeti.Analysis.PDE.HeatKernel.Basic`,
we define the planar Newtonian chemotactic drift kernel, the chemoattractant gradient convolution,
the integrated-by-parts divergence-heat operator, and maximal nonnegative weak-$L^1$ / Kato-class
mild solutions on `[0, T_star)`. The challenge theorem `wei_twod_pks_dichotomy` asserts that for
every nonnegative `n₀ ∈ L¹(ℝ²)` (without second-moment or entropy assumptions), there exists a
unique maximal nonnegative mild solution `(T_star, n)` conserving total `L¹` mass, and
`T_star = ∞` if and only if `∫ x, n₀ x ≤ 8 * π`.

## References

* Dongyi Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
  *J. Funct. Anal.* **274** (2018), no. 2, 388–401, DOI: `10.1016/j.jfa.2017.10.019`.
-/

namespace LeanEval.Analysis.WeiPatlakKellerSegelDichotomy

open MeasureTheory Real Set TauCeti
open scoped Convolution ENNReal

/-- Planar Newtonian gradient kernel `-(2 * π * ‖x‖ ^ 2)⁻¹ • x` on `EuclideanSpace ℝ (Fin 2)`
satisfying `∇(-(2π)⁻¹ log ‖x‖) = planarDriftKernel x` away from `0` (and `0` at `0`). -/
noncomputable def planarDriftKernel (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(2 * π * ‖x‖ ^ 2)⁻¹) • x

/-- Chemoattractant gradient `∇c(x) = -(2π)⁻¹ ∫ ((x - y) / ‖x - y‖²) u(y) dy` associated to
`(-Δ) c = u` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def chemotacticGrad (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∫ y : EuclideanSpace ℝ (Fin 2), u y • planarDriftKernel (x - y)

/-- Integrated-by-parts divergence-heat operator `e^{τΔ} (div F)(x)`:
`∫ y, fderiv ℝ (heatKernel τ) (x - y) (F y)` for `τ > 0`. -/
noncomputable def heatDivConvolution (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (heatKernel τ) (x - y) (F y)

/-- Weak-$L^1$ ($\sigma(L^1, L^\infty)$) continuity on `[0, T)` on `EuclideanSpace ℝ (Fin 2)`:
`n t ∈ L¹` for every `t ∈ [0, T)` and `t ↦ ∫ x, n t x * φ x` is continuous on `[0, T)` for
every `φ ∈ L^\infty`. -/
def IsWeaklyContinuousL1On (T : ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ Set.Ico 0 T, Integrable (n t)) ∧
  ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp φ ∞ volume →
    ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x * φ x) (Set.Ico 0 T)

/-- Finite-horizon mild solution of the 2D Patlak–Keller–Segel system with initial datum `n₀`
on `[0, T)` (`T > 0`):
* `n ∈ C_w([0, T), L¹(ℝ²))` with `n 0 =ᵐ[volume] n₀`;
* `n t ∈ L^{4/3}(ℝ²)` for `t ∈ (0, T)` with `sup_{t ∈ (0, T)} t^{1/4} ‖n t‖_{L^{4/3}} < ∞`;
* a.e. well-defined chemotactic drift `∇c(s) = chemotacticGrad (n s)`, integrable flux
  `n s • chemotacticGrad (n s)`, and Duhamel formula on `(0, T)`. -/
def IsTwoDPKSMildSolutionOn (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T ∧
  IsWeaklyContinuousL1On T n ∧
  n 0 =ᵐ[volume] n₀ ∧
  (∀ t ∈ Set.Ioo 0 T, MemLp (n t) ((4 : ℝ≥0∞) / 3) volume) ∧
  (∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Ioo 0 T, t ^ (1 / 4 : ℝ) * (eLpNorm (n t) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C) ∧
  (∀ s ∈ Set.Ioo 0 T,
    (∀ᵐ y ∂volume, Integrable fun z : EuclideanSpace ℝ (Fin 2) ↦
      n s z • planarDriftKernel (y - z)) ∧
    Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦ n s y • chemotacticGrad (n s) y) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ᵐ x ∂volume,
    IntegrableOn
      (fun s ↦ heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)
      (Set.Ioo 0 t) ∧
    n t x = (heatKernel t ⋆ n₀) x -
      ∫ s in Set.Ioo 0 t,
        heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)

/-- Nonnegative finite-horizon mild solution of 2D Patlak–Keller–Segel on `[0, T)`. -/
def IsNonnegTwoDPKSMildSolutionOn (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsTwoDPKSMildSolutionOn n₀ T n ∧ ∀ t ∈ Set.Ico 0 T, 0 ≤ᵐ[volume] n t

/-- Nonnegative mild solution of 2D Patlak–Keller–Segel on `[0, T_star)` with `0 < T_star ≤ ∞`. -/
def IsNonnegTwoDPKSMildSolutionUpTo (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T_star ∧
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star → IsNonnegTwoDPKSMildSolutionOn n₀ T n

/-- Maximal nonnegative mild solution `(T_star, n)` for initial datum `n₀`: `n` is a nonnegative
mild solution up to `T_star`, and every nonnegative mild solution `(T', n')` satisfies `T' ≤ T_star`
and `n' t =ᵐ[volume] n t` for all `0 ≤ t < T'`. -/
def IsMaximalTwoDPKSMildSolution (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n ∧
  ∀ (T' : ℝ≥0∞) (n' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
    IsNonnegTwoDPKSMildSolutionUpTo n₀ T' n' →
      T' ≤ T_star ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T' → n' t =ᵐ[volume] n t

/-- **Dongyi Wei's 2D Patlak–Keller–Segel critical-mass dichotomy**
(D. Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
*J. Funct. Anal.* **274** (2018), no. 2, 388–401, p. 390):

For every integrable, a.e. nonnegative initial density `n₀ : EuclideanSpace ℝ (Fin 2) → ℝ`,
there exists a unique maximal nonnegative mild solution `(T_star, n)` in the weak-$L^1$ / Kato
class `[0, T_star)` (`0 < T_star ≤ ∞`), conserving the total `L¹` mass for all `0 ≤ t < T_star`,
such that `T_star = ∞` if and only if `∫ x, n₀ x ≤ 8 * π`. -/
@[eval_problem]
theorem wei_twod_pks_dichotomy
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) :
    ∃ (T_star : ℝ≥0∞) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMaximalTwoDPKSMildSolution n₀ T_star n ∧
      (T_star = ⊤ ↔ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤ 8 * π) ∧
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_star →
        ∫ x : EuclideanSpace ℝ (Fin 2), n t x = ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  sorry

end LeanEval.Analysis.WeiPatlakKellerSegelDichotomy
