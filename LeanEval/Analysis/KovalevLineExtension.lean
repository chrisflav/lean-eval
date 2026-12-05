import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import EvalTools.Markers

namespace LeanEval.Analysis.KovalevLineExtension

/-!
# Kovalev's line-to-plane bi-Lipschitz extension theorem

This file formalizes Theorem 1.2 of Leonid V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), no. 7, 124–131: every
`(L, ℓ)`-bi-Lipschitz embedding `ξ : ℝ → ℝ²` extends from the horizontal axis `t ↦ !₂[t, 0]` to a
global bi-Lipschitz automorphism (homeomorphism) `Δ : ℝ² → ℝ²` with upper Lipschitz constant
`2000 * L` and lower bi-Lipschitz constant `ℓ / 120`.

Using Mathlib's canonical `AntilipschitzWith` and `LipschitzWith` predicates on `ℝ≥0`, the
condition `ℓ * dist x y ≤ dist (ξ x) (ξ y) ≤ L * dist x y` (with `0 < ℓ ≤ L`) is equivalently
expressed as `AntilipschitzWith K₁ ξ` and `LipschitzWith K₂ ξ` with `K₁ = ℓ⁻¹` and `K₂ = L`; the
hypothesis `AntilipschitzWith K₁ ξ` on `ℝ` automatically forces `0 < K₁`, and together with
`LipschitzWith K₂ ξ` forces `1 ≤ K₁ * K₂` (hence `0 < K₂`). The conclusion produces a bijective map
`Δ : ℝ² → ℝ²` that is `(120 * K₁)`-antilipschitz and `(2000 * K₂)`-Lipschitz (hence automatically
a self-homeomorphism of `ℝ²` with `(120 * K₁)`-Lipschitz inverse) agreeing with `ξ` on the
horizontal axis. In particular, setting `K₁ = K₂ = L` recovers the symmetric
`(2000 * L)`-bi-Lipschitz extension bound.
-/

open scoped NNReal

/-- **Kovalev's line-to-plane bi-Lipschitz extension theorem**
(Kovalev 2012, *Conform. Geom. Dyn.* 16(7), 124–131, Theorem 1.2).
Every bi-Lipschitz embedding `ξ : ℝ → ℝ²` that is `K₁`-antilipschitz and `K₂`-Lipschitz extends
along the horizontal axis `t ↦ !₂[t, 0]` to a bijective map `Δ : ℝ² → ℝ²` that is
`(120 * K₁)`-antilipschitz and `(2000 * K₂)`-Lipschitz. -/
@[eval_problem]
theorem exists_kovalev_line_extension {K₁ K₂ : ℝ≥0}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ_anti : AntilipschitzWith K₁ ξ) (hξ_lip : LipschitzWith K₂ ξ) :
    ∃ Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Function.Bijective Δ ∧
      AntilipschitzWith (120 * K₁) Δ ∧
      LipschitzWith (2000 * K₂) Δ ∧
      ∀ t : ℝ, Δ !₂[t, 0] = ξ t := by
  sorry

end LeanEval.Analysis.KovalevLineExtension
