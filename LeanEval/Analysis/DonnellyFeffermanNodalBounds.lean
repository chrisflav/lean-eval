import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import EvalTools.Markers

/-!
# Donnelly–Fefferman Nodal Volume Bounds on Real-Analytic Riemannian Manifolds

On any compact, connected, boundaryless real-analytic (`C^ω`) Riemannian manifold `(M, g)` of
dimension `m ≥ 1`, equipped with its intrinsic Riemannian metric-space structure, there exist
positive constants `c₁, c₂ > 0` depending only on `(M, g)` such that every nonzero smooth
Laplace–Beltrami eigenfunction `-Δ_g u = λ u` with eigenvalue `λ > 0` satisfies the two-sided
`(m - 1)`-dimensional Hausdorff measure bound
$$c_1 \sqrt{\lambda} \le \mathcal{H}^{m-1}(\{x \in M \mid u(x) = 0\}) \le c_2 \sqrt{\lambda}.$$

This resolves Yau's nodal volume conjecture in the real-analytic category.

Note that Mathlib's `MeasureTheory.Measure.hausdorffMeasure` (`μH[d]`) omits the dimensional ball
normalization factor `ω_d / 2^d` (and equals counting measure when `d = 0`, matching the `m = 1`
case on circles); this differs from the geometrically normalized Hausdorff measure only by a
positive constant depending on `m`, which is absorbed into `c₁` and `c₂`.

## References

* H. Donnelly and C. Fefferman, *Nodal sets of eigenfunctions on Riemannian manifolds*,
  *Invent. Math.* **93** (1988), no. 1, 161–183, Theorem 1.2,
  `doi:10.1007/BF01393691`, `MR0943927`.
* S.-T. Yau, *Problem section*, in *Seminar on Differential Geometry*, *Ann. of Math. Stud.*
  **102**, Princeton Univ. Press (1982), 669–706.
-/

namespace LeanEval.Analysis.DonnellyFeffermanNodalBounds

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold MeasureTheory

/-- **Donnelly–Fefferman Nodal Volume Bounds on Real-Analytic Riemannian Manifolds**
(Donnelly and Fefferman 1988, *Invent. Math.* **93**, no. 1, 161–183, Theorem 1.2):
on any compact, connected, boundaryless real-analytic (`C^ω`) Riemannian manifold `(M, g)` of
dimension `m ≥ 1`, equipped with its intrinsic Riemannian distance, there exist constants
`c₁, c₂ > 0` depending only on `(M, g)` such that every nonzero smooth Laplace–Beltrami
eigenfunction `-Δ_g u = λ u` with `λ > 0` satisfies
`c₁ √λ ≤ μH[m - 1] {x : M | u x = 0} ≤ c₂ √λ`. -/
@[eval_problem]
theorem donnelly_fefferman_nodal_hausdorff_bounds
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ω M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ω E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (u : M → ℝ) (lam : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ u → (∃ x, u x ≠ 0) → 0 < lam →
      (∀ x, -laplaceBeltrami I u x = lam * u x) →
      ENNReal.ofReal (c₁ * Real.sqrt lam) ≤ μH[(m : ℝ) - 1] {x : M | u x = 0} ∧
        μH[(m : ℝ) - 1] {x : M | u x = 0} ≤ ENNReal.ofReal (c₂ * Real.sqrt lam) := by
  sorry

end LeanEval.Analysis.DonnellyFeffermanNodalBounds
