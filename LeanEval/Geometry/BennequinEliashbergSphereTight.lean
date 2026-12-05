import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Contact.Sphere
import EvalTools.Markers

/-!
# Bennequin–Eliashberg Tightness Theorem on the 3-Sphere

For every 4-dimensional real inner product space `E` and every linear symplectic form
`σ : TauCeti.SymplecticForm E`, the contact 3-sphere
`(Metric.sphere (0 : E) 1, σ.sphereContactForm 3)` induced by the radial Liouville primitive
`λₓ(v) = σ(x, v) / 2` is tight: it admits no smoothly embedded overtwisted disk.

## References

* D. Bennequin, *Entrelacements et équations de Pfaff*, *Astérisque* **107–108** (1983), 87–161,
  Théorème 1.
* Y. Eliashberg, *Classification of overtwisted contact structures on 3-manifolds*,
  *Invent. Math.* **98** (1989), no. 3, 623–637, `doi:10.1007/BF01393840`.
* Y. Eliashberg, *Contact 3-manifolds twenty years since J. Martinet's work*,
  *Ann. Inst. Fourier (Grenoble)* **42** (1992), no. 1–2, 165–192, Theorem 2.1.1,
  `doi:10.5802/aif.1288`.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Theorem 4.6.30 and Corollary 6.5.10,
  ISBN 978-0-521-86585-2.
-/

namespace LeanEval.Geometry.BennequinEliashbergSphereTight

open Function Manifold Metric Module Set TauCeti
open scoped ContDiff Manifold

section Defs

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- An **overtwisted disk** `f : ℝ × ℝ → Y` in a three-dimensional contact manifold `(Y, α)`:
a smooth immersion on an open neighborhood `U` of the closed unit disk `D² = {(x, y) | x² + y² ≤ 1}`
that is injective on `D²`, tangent to `ker α` along `∂D²` and at the center `0`, and on the
punctured open disk `0 < x² + y² < 1` transverse to `ker α` with radial characteristic foliation
`df_p(p) ∈ ker α_{f(p)}`. -/
def IsOvertwistedDisk (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) (f : ℝ × ℝ → Y) : Prop :=
  Module.finrank ℝ E = 3 ∧
    α.IsContactForm ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U ∧
      ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p)) ∧
    Set.InjOn f {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
    (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap = α.kerDistribution (f p)) ∧
    LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f 0).toLinearMap = α.kerDistribution (f 0) ∧
    ∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f p p ∈ α.kerDistribution (f p) ∧
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap ≠ α.kerDistribution (f p)

/-- A three-dimensional contact manifold `(Y, α)` is **overtwisted** if it admits an overtwisted
disk. -/
def IsOvertwisted (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) : Prop :=
  ∃ f : ℝ × ℝ → Y, IsOvertwistedDisk I α f

/-- A three-dimensional contact manifold `(Y, α)` is **tight** if it is a contact 3-manifold
admitting no overtwisted disk. -/
def IsTight (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (α : SmoothForm I Y ℝ 1) : Prop :=
  α.IsContactForm ∧ Module.finrank ℝ E = 3 ∧ ¬ IsOvertwisted I α

end Defs

/-- **Bennequin–Eliashberg Tightness Theorem on the 3-Sphere.**
For every 4-dimensional real inner product space `E` and every linear symplectic form
`σ : SymplecticForm E`, the induced contact 3-sphere `(sphere (0 : E) 1, σ.sphereContactForm 3)`
is tight (`IsTight (𝓡 3) (σ.sphereContactForm 3)`).

References:
- D. Bennequin (1983), *Entrelacements et équations de Pfaff*, *Astérisque* **107–108**, 87–161,
  Théorème 1.
- Y. Eliashberg (1992), *Contact 3-manifolds twenty years since J. Martinet's work*, *Ann. Inst.
  Fourier (Grenoble)* **42**(1–2), 165–192, Theorem 2.1.1, `doi:10.5802/aif.1288`.
- H. Geiges (2008), *An Introduction to Contact Topology*, Cambridge University Press,
  Theorem 4.6.30 and Corollary 6.5.10, ISBN 978-0-521-86585-2. -/
@[eval_problem]
theorem bennequin_eliashberg_isTight_sphereContactForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3 + 1)] (σ : SymplecticForm E) :
    IsTight (𝓡 3) (σ.sphereContactForm 3) := by
  sorry

end LeanEval.Geometry.BennequinEliashbergSphereTight
