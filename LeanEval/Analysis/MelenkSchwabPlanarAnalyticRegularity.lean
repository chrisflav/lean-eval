import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EvalTools.Markers

/-!
# Melenk–Schwab Planar ε-Explicit Real-Analytic Elliptic Regularity

On any real-analytic bounded planar domain `Ω ⊆ ℝ²` with real-analytic reaction-diffusion data
`b, f` on `closure Ω` satisfying `b ≥ c_b > 0` on `Ω`, there exist constants `C, K > 0` such that
for every `ε ∈ (0, 1]` there exists a smooth classical solution `u : ℝ² → ℝ` of
`-ε² Δ u + b u = f` in `Ω`, `u = 0` on `∂Ω`, satisfying the `ε`-explicit Cauchy–Sobolev derivative
estimates
`‖D^k u‖_{L²(Ω)} ≤ C K^k max(k, ε⁻¹)^k`
for all `k : ℕ`.

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520–1557, Theorem 2.2,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, Theorem 2.2.1, ISBN: `978-3-540-44201-1`,
  DOI: `10.1007/b84212`.
-/

namespace LeanEval.Analysis.MelenkSchwabPlanarAnalyticRegularity

open InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff

/-- A subset `Ω ⊆ ℝ²` is a real-analytic bounded planar domain if it is nonempty, open, and
bounded, and every boundary point `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a
real-analytic defining function `φ : ℝ² → ℝ` on `V` with `φ x₀ = 0`, `gradient φ x₀ ≠ 0`, and
`V ∩ Ω = V ∩ {x | φ x < 0}`. -/
def IsAnalyticBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ AnalyticOnNhd ℝ φ V ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}

/-- **Melenk–Schwab planar ε-explicit real-analytic elliptic regularity**
(Melenk–Schwab 1998, Theorem 2.2; Melenk 2002, Theorem 2.2.1): on any real-analytic bounded planar
domain `Ω ⊆ ℝ²` with real-analytic reaction-diffusion data `b, f` on `closure Ω` satisfying
`b ≥ c_b > 0` on `Ω`, there exist constants `C, K > 0` such that for every `ε ∈ (0, 1]` there
exists a smooth classical solution `u ∈ C^∞(ℝ²)` of `-ε² Δ u + b u = f` in `Ω`, `u = 0` on `∂Ω`,
satisfying `‖D^k u‖_{L²(Ω)} ≤ C K^k max(k, ε⁻¹)^k` for all `k : ℕ`. -/
@[eval_problem]
theorem melenk_schwab_planar_analytic_regularity
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAnalyticBoundedDomain Ω)
    {b f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : AnalyticOnNhd ℝ b (closure Ω)) (hf : AnalyticOnNhd ℝ f (closure Ω))
    {cb : ℝ} (hcb : 0 < cb) (hb_pos : ∀ x ∈ Ω, cb ≤ b x) :
    ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ u ∧
        (∀ x ∈ Ω, -ε ^ 2 * Δ u x + b x * u x = f x) ∧
        (∀ x ∈ frontier Ω, u x = 0) ∧
        ∀ k : ℕ,
          Real.sqrt (∫ x in Ω, ‖iteratedFDeriv ℝ k u x‖ ^ 2) ≤
            C * K ^ k * max (k : ℝ) (ε⁻¹) ^ k := by
  sorry

end LeanEval.Analysis.MelenkSchwabPlanarAnalyticRegularity
