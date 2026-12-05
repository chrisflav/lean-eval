import Mathlib
import EvalTools.Markers

namespace LeanEval.Analysis.KovalevCircleExtension

/-!
# Kovalev's optimal circle-to-disk bi-Lipschitz extension theorem

Leonid V. Kovalev (2019, *Bull. Lond. Math. Soc.* **51**(4), 622–632, Theorem 1.1) proved that
every bi-Lipschitz embedding of the Euclidean unit circle `S¹ ⊆ ℝ²` into `ℝ²` extends to a
bi-Lipschitz homeomorphism of the closed unit disk `Metric.closedBall 0 1 ⊆ ℝ²` whose distortion
constant grows linearly in the boundary bi-Lipschitz constant, answering a question of Daneri and
Pratelli (2015).

Specifically, if `f : S¹ → ℝ²` satisfies
`ℓ * dist x y ≤ dist (f x) (f y) ≤ L * dist x y` for all `x, y ∈ S¹`, then `f` extends to a
homeomorphism `F : ℝ² → ℝ²` satisfying
`10⁻¹⁴ * ℓ * dist x y ≤ dist (F x) (F y) ≤ 2 * 10¹⁴ * L * dist x y` on the closed unit disk.
In the symmetric case `ℓ = L⁻¹` with `1 ≤ L`, since `(2 * 10¹⁴ * L)⁻¹ ≤ 10⁻¹⁴ * L⁻¹`, the
extension `F` is symmetrically `(2 * 10¹⁴ * L)`-bi-Lipschitz on `Metric.closedBall 0 1`.

Mathlib provides `LipschitzOnWith` and global `AntilipschitzWith`, but not a subset-localized
symmetric bi-Lipschitz predicate; we define `SymmBiLipschitzOnWith` locally below as trusted
scaffolding.
-/

/-- A map `f : α → β` between pseudometric spaces is **symmetrically `L`-bi-Lipschitz** on a
subset `s ⊆ α` if `0 < L` and
`L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y` for all `x, y ∈ s`.
The positivity condition `0 < L` guards against the totalized `0⁻¹ = 0` degeneracy. -/
def SymmBiLipschitzOnWith {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (L : ℝ) (f : α → β) (s : Set α) : Prop :=
  0 < L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
    L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y

/-- **Kovalev's optimal circle-to-disk bi-Lipschitz extension theorem**
(Kovalev 2019, *Bull. Lond. Math. Soc.* **51**(4), 622–632, Theorem 1.1).
For every `1 ≤ L` and every map `f : ℝ² → ℝ²` that is symmetrically `L`-bi-Lipschitz on the
unit circle `Metric.sphere 0 1`, there exists a map `F : ℝ² → ℝ²` that is symmetrically
`(2 * 10 ^ 14 * L)`-bi-Lipschitz on the closed unit disk `Metric.closedBall 0 1` and agrees with
`f` on `Metric.sphere 0 1`. -/
@[eval_problem]
theorem exists_kovalev_circle_extension {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (Metric.sphere 0 1)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * L) F (Metric.closedBall 0 1) ∧
      Set.EqOn F f (Metric.sphere 0 1) := by
  sorry

end LeanEval.Analysis.KovalevCircleExtension
