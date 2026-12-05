import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import EvalTools.Markers

namespace LeanEval.Analysis.PlanarMarkusYamabe

/-!
# The Planar Markus–Yamabe Global Stability Theorem (Feßler–Glutsyuk–Gutiérrez)

Conjectured by L. Markus and H. Yamabe (*Osaka Math. J.* **12** (1960), 305–317) and proved
independently in dimension two by A. A. Glutsyuk (*Uspekhi Mat. Nauk* **49** (1994), no. 3,
179–180; *Funktsional. Anal. i Prilozhen.* **29** (1995), no. 4, 17–30), R. Feßler (*Ann. Polon.
Math.* **62** (1995), no. 1, 45–74), and C. Gutiérrez (*Ann. Inst. H. Poincaré Anal. Non
Linéaire* **12** (1995), no. 6, 627–671):

If `E` is a two-dimensional real normed vector space, `f : E → E` is `C¹` with an equilibrium
`f x_star = 0`, and the Fréchet derivative `fderiv ℝ f x` is Hurwitz stable (all complex roots of
its characteristic polynomial have strictly negative real part) at every `x : E`, then every
initial state `x₀ : E` admits a global forward ODE solution on `[0, ∞)` and `x_star` is globally
asymptotically stable for `f`.
-/

open Filter Set Topology

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear endomorphism on a finite-dimensional real normed space is **Hurwitz
stable** if every complex root of its characteristic polynomial has strictly negative real part. -/
def IsHurwitzStable [FiniteDimensional ℝ E] (A : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0

/-- A curve `x : ℝ → E` is a **local forward ODE solution** of `x' = f x` on `[0, T]` with initial
value `x₀` if `0 ≤ T`, `x 0 = x₀`, and `x` is an integral curve of `f` on `[0, T]`. -/
def IsLocalForwardODESol (f : E → E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  0 ≤ T ∧ x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ y ↦ f y) (Icc 0 T)

/-- A curve `x : ℝ → E` is a **global forward ODE solution** of `x' = f x` on `[0, ∞)` with
initial value `x₀` if `x 0 = x₀` and `x` is an integral curve of `f` on `[0, ∞)`. -/
def IsGlobalForwardODESol (f : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ y ↦ f y) (Ici 0)

/-- An equilibrium `x_star` (`f x_star = 0`) of an autonomous vector field `f : E → E` is
**Lyapunov stable** if for every `ε > 0` there exists `δ > 0` such that every local forward ODE
solution on `[0, T]` (`T ≥ 0`) starting within `δ` of `x_star` remains within `ε` of `x_star` on
`[0, T]`. -/
def IsLyapunovStable (f : E → E) (x_star : E) : Prop :=
  f x_star = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol f (x 0) T x → ‖x 0 - x_star‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x_star‖ < ε

/-- An equilibrium `x_star` of an autonomous vector field `f : E → E` is **globally asymptotically
stable** if it is Lyapunov stable and every global forward ODE solution on `[0, ∞)` converges to
`x_star` as `t → +∞`. -/
def IsGloballyAsymptoticallyStable (f : E → E) (x_star : E) : Prop :=
  IsLyapunovStable f x_star ∧ ∀ x : ℝ → E,
    IsGlobalForwardODESol f (x 0) x → Tendsto x atTop (𝓝 x_star)

end Definitions

/-- **Planar Markus–Yamabe Global Stability Theorem** (A. A. Glutsyuk, 1994/1995; R. Feßler, 1995;
C. Gutiérrez, 1995): if `E` is a two-dimensional real normed space, `f : E → E` is `C¹` with an
equilibrium `f x_star = 0`, and `fderiv ℝ f x` is Hurwitz stable at every `x : E`, then every
initial state `x₀ : E` admits a global forward ODE solution on `[0, ∞)` and `x_star` is globally
asymptotically stable for `f`. -/
@[eval_problem]
theorem fessler_gutierrez_glutsyuk_markus_yamabe_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, IsHurwitzStable (fderiv ℝ f x)) :
    (∀ x₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f x₀ x) ∧
      IsGloballyAsymptoticallyStable f x_star := by
  sorry

end LeanEval.Analysis.PlanarMarkusYamabe
