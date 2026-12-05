import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic
import EvalTools.Markers

/-!
# Blanchet–Dolbeault–Perthame Subcritical Global Existence for 2D Patlak–Keller–Segel

This file formalizes the subcritical (`M < 8π`) global existence theorem of Blanchet, Dolbeault,
and Perthame (2006) for the two-dimensional parabolic–elliptic Patlak–Keller–Segel chemotaxis
system on `ℝ²`:
`∂_t ρ = Δ ρ - ∇ · (ρ ∇ c)`, `(-Δ) c = ρ`,
with `∇ c(t, x) = -(2π)⁻¹ ∫_{ℝ²} ((x - y) / ‖x - y‖²) ρ(t, y) dy`.

For every nonnegative initial density `ρ₀ ∈ L¹(ℝ²)` with subcritical mass `M = ∫ ρ₀ < 8π`, finite
second moment `∫ ‖x‖² ρ₀(x) dx < ∞`, and finite entropy `∫ ρ₀(x) |log ρ₀(x)| dx < ∞`, there exists
a global-in-time nonnegative Kato-class mild solution `ρ` on `[0, ∞)` that conserves total mass,
satisfies the exact virial second-moment evolution
`∫ ‖x‖² ρ(t, x) dx = ∫ ‖x‖² ρ₀(x) dx + 4 M (1 - M / (8π)) t`,
preserves finite entropy, and dissipates the logarithmic free energy
`ℱ[ρ] = ∫ ρ log ρ + (4π)⁻¹ ∬ ρ(x) ρ(y) log ‖x - y‖ dy dx`.
-/

namespace LeanEval.Analysis.BlanchetDolbeaultPerthameSubcriticalGlobal

open MeasureTheory Real Set TauCeti
open scoped Convolution ENNReal

/-- Planar Newtonian gradient kernel `-(2 * π * ‖x‖ ^ 2)⁻¹ • x` on `EuclideanSpace ℝ (Fin 2)`
satisfying `∇(-(2π)⁻¹ log ‖x‖) = planarDriftKernel x` away from `0` (and `0` at `0`). -/
noncomputable def planarDriftKernel (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(2 * Real.pi * ‖x‖ ^ 2)⁻¹) • x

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

/-- Weak-`L¹` (`σ(L¹, L^∞)`) continuity on `[0, T)` on `EuclideanSpace ℝ (Fin 2)`:
`n t ∈ L¹` for every `t ∈ [0, T)` and `t ↦ ∫ x, n t x * φ x` is continuous on `[0, T)` for
every `φ ∈ L^∞`. -/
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
    ∀ t ∈ Set.Ioo 0 T,
      t ^ (1 / 4 : ℝ) * (eLpNorm (n t) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C) ∧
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

/-- Nonnegative mild solution of 2D Patlak–Keller–Segel on `[0, T_star)` with
`0 < T_star ≤ ∞`. -/
def IsNonnegTwoDPKSMildSolutionUpTo (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T_star ∧
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star → IsNonnegTwoDPKSMildSolutionOn n₀ T n

/-- 2D Patlak–Keller–Segel logarithmic free energy
`ℱ[ρ] = ∫_{ℝ²} ρ(x) log ρ(x) dx + (4π)⁻¹ ∫_{ℝ²} ∫_{ℝ²} ρ(x) ρ(y) log ‖x - y‖ dy dx`. -/
noncomputable def kellerSegelFreeEnergy (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin 2), ρ x * Real.log (ρ x)) +
    (1 / (4 * Real.pi)) *
      ∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
        ρ x * ρ y * Real.log ‖x - y‖

/-- Second spatial moment `I[ρ] = ∫_{ℝ²} ‖x‖² ρ(x) dx` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def kellerSegelSecondMoment (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ρ x

/-- 2D Keller–Segel virial rate `4 M (1 - M / (8π))` governing
`(d/dt) ∫_{ℝ²} ‖x‖² ρ(t, x) dx`. -/
noncomputable def kellerSegelVirialRate (M : ℝ) : ℝ :=
  4 * M * (1 - M / (8 * Real.pi))

/-- **Blanchet–Dolbeault–Perthame Subcritical `M < 8π` Global Free-Energy Solution**
(A. Blanchet, J. Dolbeault, and B. Perthame, *Two-dimensional Keller-Segel model: Optimal critical
mass and qualitative properties of the solutions*, *Electron. J. Differential Equations* **2006**
(2006), no. 44, 1–32, Theorem 1.1, p. 3). -/
@[eval_problem]
theorem blanchet_dolbeault_perthame_subcritical_global
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀_int : Integrable ρ₀ volume)
    (hρ₀_nn : 0 ≤ᵐ[volume] ρ₀)
    (hρ₀_mass : ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x < 8 * Real.pi)
    (hρ₀_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ₀ x) volume)
    (hρ₀_ent : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ₀ x * Real.log (ρ₀ x)) volume) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsNonnegTwoDPKSMildSolutionUpTo ρ₀ ⊤ ρ ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x : EuclideanSpace ℝ (Fin 2), ρ t x = ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ t x) volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ t x * Real.log (ρ t x)) volume ∧
        kellerSegelSecondMoment (ρ t) =
          kellerSegelSecondMoment ρ₀ +
            kellerSegelVirialRate (∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) * t ∧
        kellerSegelFreeEnergy (ρ t) ≤ kellerSegelFreeEnergy ρ₀) := by
  sorry

end LeanEval.Analysis.BlanchetDolbeaultPerthameSubcriticalGlobal
