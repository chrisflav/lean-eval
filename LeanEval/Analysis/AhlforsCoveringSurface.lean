import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
import EvalTools.Markers

/-!
# Ahlfors' Covering Surface Inequality

This file states Lars V. Ahlfors' Second Fundamental Theorem for covering surfaces of the Riemann
sphere:

* L. V. Ahlfors, *Zur Theorie der Überlagerungsflächen*, Acta Mathematica **65** (1935), 157–194.
* W. K. Hayman, *Meromorphic Functions*, Oxford Mathematical Monographs, Clarendon Press, Oxford,
  1964, Chapter 5.
-/

namespace LeanEval.Analysis.AhlforsCoveringSurface

open Complex MeasureTheory Metric Set Topology
open scoped ENNReal Manifold RealInnerProductSpace

noncomputable section

/-- The spherical geodesic distance `Real.arccos ⟪(x : E), (y : E)⟫` between two points on the
unit sphere `Metric.sphere (0 : E) 1` of a real inner product space `E`. -/
def sphericalDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : sphere (0 : E) 1) : ℝ :=
  Real.arccos ⟪(x : E), (y : E)⟫

/-- Total spherical geodesic variation of a curve `γ : ℝ → Metric.sphere (0 : E) 1` on a parameter
set `s`, defined as the supremum of geodesic step sums along monotone sequences in `s`. -/
def sphericalVariationOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s},
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal (sphericalDist (γ (p.2.1 i)) (γ (p.2.1 (i + 1))))

/-- Extended-real spherical covering area of `f : ℂ → OnePoint ℂ` over `U : Set ℂ`, defined by
integrating fiber cardinalities on the unit 2-sphere `S² ⊆ EuclideanSpace ℝ (Fin 3)` (via
`OnePoint.homeomorphSphere`) against spherical surface measure
`(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`. -/
def sphericalCoveringAreaENNReal (f : ℂ → OnePoint ℂ) (U : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ENat.toENNReal (U ∩ (fun z ↦ OnePoint.homeomorphSphere (f z)) ⁻¹' {y}).encard
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)

/-- Extended-real spherical boundary length of `g : ℂ → S²` along the circle
`θ ↦ c + r * exp (I * θ)` for `θ ∈ [0, 2π]`, defined via `sphericalVariationOn`. -/
def sphericalBoundaryLengthENNReal (g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℂ) (r : ℝ) : ℝ≥0∞ :=
  sphericalVariationOn
    (fun θ : ℝ ↦ g (c + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Set.Icc 0 (2 * Real.pi))

/-- **Ahlfors' Covering Surface Inequality** (Second Fundamental Theorem for covering surfaces,
L. V. Ahlfors, *Zur Theorie der Überlagerungsflächen*, Acta Math. **65** (1935), 157–194):
for any `q ≥ 3` pairwise distinct points `a : Fin q → OnePoint ℂ`, there exists a constant `h > 0`
(depending only on `a`) such that every holomorphic map `f : U → OnePoint ℂ` on an open
neighborhood `U` of `closedBall 0 1` satisfies
`(q - 2) * (A(f, B(0, 1)) / (4π)) ≤ ∑ m, n̄(f, a_m) + h * L(f, ∂B(0, 1))` in `ℝ≥0∞`, where
`A(f, B(0, 1))` is the spherical covering area over `ball 0 1`, `n̄(f, a_m)` counts distinct
preimages of `a_m` in `ball 0 1`, and `L(f, ∂B(0, 1))` is the spherical geodesic length of the
boundary curve along `∂B(0, 1)`. -/
@[eval_problem]
theorem ahlfors_covering_surface_inequality
    {q : ℕ} (hq : 3 ≤ q) (a : Fin q → OnePoint ℂ) (ha : Function.Injective a) :
    ∃ h : ℝ, 0 < h ∧
      ∀ (f : ℂ → OnePoint ℂ) (U : Set ℂ), IsOpen U → closedBall 0 1 ⊆ U →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U →
        ((q - 2 : ℕ) : ℝ≥0∞) *
            (sphericalCoveringAreaENNReal f (ball 0 1) / ENNReal.ofReal (4 * Real.pi)) ≤
          (∑ m : Fin q, ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard) +
            ENNReal.ofReal h *
              sphericalBoundaryLengthENNReal (fun z ↦ OnePoint.homeomorphSphere (f z)) 0 1 := by
  sorry

end

end LeanEval.Analysis.AhlforsCoveringSurface
