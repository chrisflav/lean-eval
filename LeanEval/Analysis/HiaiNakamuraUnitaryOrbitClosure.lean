import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
import TauCeti.Analysis.VonNeumannAlgebra.Basic
import EvalTools.Markers

namespace LeanEval.Analysis.HiaiNakamuraUnitaryOrbitClosure

/-!
# Hiai–Nakamura Norm–Ultraweak Closure Theorem for Unitary Orbits

F. Hiai and Y. Nakamura (*"Closed convex hulls of unitary orbits in von Neumann algebras"*,
*Trans. Amer. Math. Soc.* **323** (1991), no. 1, 1–38, Theorem 6.4) proved that for every
self-adjoint operator `y` in a $\sigma$-finite concrete von Neumann algebra `M`, the ultraweak
closure and the operator-norm closure of the convex hull of the unitary orbit of `y` in `M`
coincide.
-/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **unitary orbit** $\{u y u^* : u \in \mathcal{U}(M)\}$ of an operator $y \in M$ under the
unitary group of a concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$. -/
def unitaryOrbit (M : VonNeumannAlgebra H) (y : M) : Set M :=
  {z : M | ∃ u : unitary M, z = (u : M) * y * star (u : M)}

/-- The **ultraweak closure** of a subset $S \subseteq M$ of a concrete von Neumann algebra
$M \subseteq \mathcal{B}(H)$, defined as the set of operators in $M$ whose image in the ultraweak
operator topology lies in the closure of the image of $S$. -/
def ultraweakClosure (M : VonNeumannAlgebra H) (S : Set M) : Set M :=
  {x : M | TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H) ∈
    closure ((fun y : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : H →L[ℂ] H)) '' S)}

/-- A concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$ is **$\sigma$-finite** (or
*countably decomposable*) if every family of pairwise orthogonal nonzero projections in $M$ is
countable. -/
def IsSigmaFinite (M : VonNeumannAlgebra H) : Prop :=
  ∀ S : Set M, (∀ p ∈ S, IsStarProjection p ∧ p ≠ 0) →
    S.Pairwise (fun p q ↦ p * q = 0) → S.Countable

end Definitions

/-- **Hiai–Nakamura norm–ultraweak closure theorem for unitary orbits** (F. Hiai and Y. Nakamura,
*"Closed convex hulls of unitary orbits in von Neumann algebras"*, *Trans. Amer. Math. Soc.*
**323** (1991), no. 1, 1–38, Theorem 6.4): for every self-adjoint operator `y` in a $\sigma$-finite
concrete von Neumann algebra `M`, the ultraweak closure of the convex hull of `unitaryOrbit M y`
coincides with its operator-norm closure. -/
@[eval_problem]
theorem hiaiNakamura_ultraweakClosure_convexHull_unitaryOrbit_eq_closure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hσ : IsSigmaFinite M) {y : M} (hy : IsSelfAdjoint y) :
    ultraweakClosure M (convexHull ℝ (unitaryOrbit M y)) =
      closure (convexHull ℝ (unitaryOrbit M y)) := by
  sorry

end LeanEval.Analysis.HiaiNakamuraUnitaryOrbitClosure
