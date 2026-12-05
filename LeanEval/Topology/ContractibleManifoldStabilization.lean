import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible
import EvalTools.Markers

namespace LeanEval.Topology.ContractibleManifoldStabilization

open scoped Manifold ContDiff

/-!
# Smooth Euclidean Stabilization of Contractible Manifolds (`n ≠ 3`)

For every dimension `n ≠ 3` and every contractible Hausdorff second-countable smooth `n`-manifold
`M` without boundary, the product `M × ℝ` is smoothly diffeomorphic to `ℝⁿ⁺¹`.

* Dimensions `n ≤ 1` follow from the classification of connected `0`- and `1`-manifolds.
* Dimension `n = 2` follows from uniformization (or Radó's triangulation theorem, the
  classification of open surfaces, and Munkres's smoothing theorem), which already gives `M ≃ₘ^∞ ℝ²`.
* Dimensions `n ≥ 4` (`dim (M × ℝ) ≥ 5`) follow from the Cairns–Whitehead smooth triangulation
  theorem (Whitehead 1940), Stallings's piecewise-linear characterization of Euclidean space
  (Stallings 1962, Corollary 5.2), and smoothing theory (Munkres 1960; Hirsch–Mazur 1974).

Dimension `n = 3` (`dim (M × ℝ) = 4`) is excluded: whether an arbitrary contractible open smooth
`3`-manifold `M³` satisfies `M³ × ℝ ≃ₘ^∞ ℝ⁴` (equivalently, whether an exotic `ℝ⁴` can split
smoothly as `M³ × ℝ`) is an open problem. McMillan (1961) assumes `M³` is a monotone union of
handlebodies, while Freedman (1982) provides only a topological homeomorphism `(M³ × ℝ) ≃ₜ ℝ⁴`.
-/

/-- **Smooth Euclidean stabilization of contractible manifolds (`n ≠ 3`)** (T. Radó, 1925, and
J. Munkres, 1960, for `n = 2`; J. H. C. Whitehead, 1940, J. Stallings, 1962, Corollary 5.2, and
M. W. Hirsch and B. Mazur, 1974, for `n ≥ 4`): for every `n ≠ 3` and every contractible Hausdorff
second-countable smooth `n`-manifold `M` without boundary, the product `M × ℝ` is smoothly
diffeomorphic to `ℝⁿ⁺¹`. -/
@[eval_problem]
theorem contractible_manifold_stabilization
    {n : ℕ} (hn : n ≠ 3)
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [ContractibleSpace M] :
    Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ EuclideanSpace ℝ (Fin (n + 1))) := by
  sorry

end LeanEval.Topology.ContractibleManifoldStabilization
