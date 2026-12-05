import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import EvalTools.Markers

/-!
# Forstnerič's Non-Critical Runge Approximation Theorem on Open Riemann Surfaces

On an open (connected, noncompact, Hausdorff, second-countable) Riemann surface `X`, a compact
subset `K ⊆ X` is holomorphically convex (Runge) if and only if `X \ K` has no relatively compact
connected components (`holes K = ∅`). Forstnerič's non-critical Runge approximation theorem
(Forstnerič 2003, *Acta Math.* 191, 143–189, Theorem 2.1, specialized to complex dimension `1`)
asserts that every holomorphic function `f : X → ℂ` without critical points on an open
neighborhood of such a compact set `K` can be uniformly approximated on `K` within any `ε > 0`
by a globally non-critical holomorphic function `F : X → ℂ`.

In the special case `K = ∅`, this recovers the Gunning–Narasimhan theorem (1967): every open
Riemann surface admits a holomorphic immersion into `ℂ`.
-/

open scoped Manifold

namespace LeanEval.Analysis.ForstnericNoncriticalRunge

/-- The **holes** of a subset `E` of a topological space `X`: the points of `Eᶜ` whose connected
component in `Eᶜ` has compact closure. -/
def holes {X : Type*} [TopologicalSpace X] (E : Set X) : Set X :=
  {x ∈ Eᶜ | IsCompact (closure (connectedComponentIn Eᶜ x))}

/-- A function `f : X → ℂ` is **non-critical at `p`** if it is complex differentiable at `p`
and its manifold derivative `mfderiv 𝓘(ℂ) 𝓘(ℂ) f p` is nonzero. -/
def IsNonCriticalAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ) (p : X) : Prop :=
  MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0

/-- A function `f : X → ℂ` is **non-critical on `U`** if it is non-critical at every point of
`U`. -/
def IsNonCriticalOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ) (U : Set X) : Prop :=
  ∀ p ∈ U, IsNonCriticalAt f p

/-- A function `f : X → ℂ` is **globally non-critical** if it is non-critical at every point of
`X`. -/
def IsNonCritical {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ) : Prop :=
  ∀ p : X, IsNonCriticalAt f p

/-- A function `f : X → ℂ` is **non-critical on a neighborhood of `S`** if there exists an open
set `U ⊇ S` on which `f` is non-critical. -/
def IsNonCriticalOnNhd {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ) (S : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ IsNonCriticalOn f U

/-- **Forstnerič's Non-Critical Runge Approximation Theorem** (Forstnerič 2003, *Acta Math.* 191,
143–189, Theorem 2.1, specialized to open Riemann surfaces): on an open Riemann surface `X`, every
function `f : X → ℂ` that is holomorphic and non-critical on an open neighborhood of a compact set
`K` with no holes (`holes K = ∅`) can be uniformly approximated on `K` within any `ε > 0` by a
globally non-critical holomorphic function `F : X → ℂ`. -/
@[eval_problem]
theorem forstneric_noncritical_runge
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {K : Set X} (hK : IsCompact K) (hK_holes : holes K = ∅)
    {f : X → ℂ} (hf : IsNonCriticalOnNhd f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : X → ℂ, IsNonCritical F ∧ ∀ p ∈ K, ‖F p - f p‖ < ε := by
  sorry

end LeanEval.Analysis.ForstnericNoncriticalRunge
