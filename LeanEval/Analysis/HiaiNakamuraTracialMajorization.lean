import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.State.TraceKernel
import TauCeti.Analysis.CStarAlgebra.State.Tracial
import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
import TauCeti.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Factor
import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
import EvalTools.Markers

namespace LeanEval.Analysis.HiaiNakamuraTracialMajorization

open scoped ComplexOrder

/-!
# Hiai–Nakamura Tracial Majorization Theorem

F. Hiai and Y. Nakamura (*"Closed convex hulls of unitary orbits in von Neumann algebras"*,
*Trans. Amer. Math. Soc.* **323** (1991), no. 1, 1–38, Theorem 2.1; see also E. Kamei,
*"Majorization in finite factors"*, *Math. Japon.* **28** (1983), no. 4, 495–499, Theorem 2)
proved that in a finite factor `M` equipped with a faithful normal tracial state `ψ`, a
self-adjoint operator `x ∈ M` lies in the ultraweak closure of the convex hull of the unitary
orbit of a self-adjoint operator `y ∈ M` if and only if `x` is tracially majorized by `y` with
respect to `ψ`, i.e., `ψ x = ψ y` and `Re (ψ ((x - r · 1)₊)) ≤ Re (ψ ((y - r · 1)₊))` for all
`r : ℝ`.
-/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **unitary orbit** `{u y u* : u ∈ U(M)}` of an operator `y ∈ M` under the unitary group
of a concrete von Neumann algebra `M ⊆ B(H)`. -/
def unitaryOrbit (M : VonNeumannAlgebra H) (y : M.toStarSubalgebra) : Set M.toStarSubalgebra :=
  {z | ∃ u : unitary M.toStarSubalgebra,
    z = (u : M.toStarSubalgebra) * y * star (u : M.toStarSubalgebra)}

/-- The **ultraweak closure** of a subset `S ⊆ M` of a concrete von Neumann algebra `M ⊆ B(H)`,
defined as the set of operators in `M` whose image in the ultraweak operator topology lies in
the closure of the image of `S`. -/
def ultraweakClosure (M : VonNeumannAlgebra H) (S : Set M.toStarSubalgebra) :
    Set M.toStarSubalgebra :=
  {x | TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H) ∈
    closure ((fun y : M.toStarSubalgebra ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S)}

/-- The **shifted positive part** `(x - r · 1)₊ = f_r(x)` of an operator `x ∈ M` at threshold
`r ∈ ℝ`, defined via the real continuous functional calculus using `f_r(t) = max (t - r) 0`. -/
noncomputable def shiftedPosPart (M : VonNeumannAlgebra H) (x : M.toStarSubalgebra) (r : ℝ) :
    M.toStarSubalgebra :=
  cfc (fun t : ℝ ↦ max (t - r) 0) x

/-- **Tracial majorization** `x ≺_ψ y` of `x ∈ M` by `y ∈ M` with respect to a positive
continuous linear functional `ψ : M →P[ℂ] ℂ`, defined by equality of expectations `ψ x = ψ y`
together with the threshold inequalities
`Re (ψ ((x - r · 1)₊)) ≤ Re (ψ ((y - r · 1)₊))` for all `r ∈ ℝ`. -/
def IsTraciallyMajorizedBy (M : VonNeumannAlgebra H) (ψ : M.toStarSubalgebra →P[ℂ] ℂ)
    (x y : M.toStarSubalgebra) : Prop :=
  ψ x = ψ y ∧ ∀ r : ℝ, (ψ (shiftedPosPart M x r)).re ≤ (ψ (shiftedPosPart M y r)).re

end Definitions

/-- **Hiai–Nakamura tracial majorization theorem** (F. Hiai and Y. Nakamura, *"Closed convex hulls
of unitary orbits in von Neumann algebras"*, *Trans. Amer. Math. Soc.* **323** (1991), no. 1,
1–38, Theorem 2.1; see also E. Kamei, *Math. Japon.* **28** (1983), 495–499): in a factor `M`
equipped with a faithful normal tracial state `ψ`, a self-adjoint operator `x ∈ M` lies in the
ultraweak closure of the convex hull of the unitary orbit of a self-adjoint operator `y ∈ M` if
and only if `x` is tracially majorized by `y` with respect to `ψ`. -/
@[eval_problem]
theorem hiaiNakamura_tracial_majorization_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hfac : M.IsFactor) {ψ : M.toStarSubalgebra →P[ℂ] ℂ}
    (hnorm : M.IsNormalFunctional (ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ))
    (htr : ψ.IsTracialState) (hfaith : ψ.IsFaithfulTrace)
    {x y : M.toStarSubalgebra} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    x ∈ ultraweakClosure M (convexHull ℝ (unitaryOrbit M y)) ↔
      IsTraciallyMajorizedBy M ψ x y := by
  sorry

end LeanEval.Analysis.HiaiNakamuraTracialMajorization
