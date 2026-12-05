import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import EvalTools.Markers

/-!
# Ou–Taylor Pinned Tree Edge-Length Positive Measure Theorem

This file formalizes the Ou–Taylor Hausdorff-dimension threshold theorem for pinned trees in
$\mathbb{R}^2$ (Y. Ou and K. Taylor, 2022, Theorem 1.1 for $k \ge 2$ edges, together with the
$k = 1$ pinned-distance base case of L. Guth, A. Iosevich, Y. Ou, and H. Wang, 2020): for every
finite tree $T$ with $k \ge 1$ edges, every vertex $v$ of $T$, and every compact subset
$A \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(A) > 5/4$, there exists a pin $x \in A$ such
that the set of Euclidean edge-length vectors in $\mathbb{R}^{E(T)}$ arising from injective
realizations of $T$ in $A$ pinning $v$ to $x$ has positive $k$-dimensional Lebesgue measure.

## References

- Y. Ou and K. Taylor, *Finite point configurations and the regular value theorem in a fractal
  setting*, Indiana Univ. Math. J. **71** (2022), no. 4, 1707–1761,
  https://doi.org/10.1512/iumj.2022.71.9054 (arXiv:2005.12233).
- L. Guth, A. Iosevich, Y. Ou, and H. Wang, *On Falconer's distance set problem in the plane*,
  Invent. Math. **219** (2020), 779–830,
  https://doi.org/10.1007/s00222-019-00917-x (arXiv:1808.09346).
-/

namespace LeanEval.MeasureTheory.OuTaylorPinnedTree

/-- The Euclidean edge-length vector in `ℝ^{E(T)}` of a vertex map
`ψ : V → EuclideanSpace ℝ (Fin 2)` along the edges of a finite simple graph `T`. -/
noncomputable def edgeLengthMap {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2)) : T.edgeFinset → ℝ :=
  fun e ↦ e.1.lift ⟨fun a b ↦ dist (ψ a) (ψ b), fun _ _ ↦ dist_comm _ _⟩

/-- The set of Euclidean edge-length vectors in `ℝ^{E(T)}` of injective realizations
`ψ : V ↪ EuclideanSpace ℝ (Fin 2)` of a finite simple graph `T` with vertices in
`A ⊆ ℝ²` pinning `v ∈ V` to `x ∈ ℝ²`. -/
def pinnedTreeEdgeLengthSet {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    (x : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (T.edgeFinset → ℝ) :=
  {L | ∃ ψ : V ↪ EuclideanSpace ℝ (Fin 2),
    ψ v = x ∧ (∀ w : V, ψ w ∈ A) ∧ edgeLengthMap T ψ = L}

/-- **Ou–Taylor Pinned Tree Edge-Length Positive Measure Theorem**
(Y. Ou and K. Taylor, *Indiana Univ. Math. J.* **71** (2022), no. 4, 1707–1761, Theorem 1.1 for
`k ≥ 2` edges, together with the `k = 1` pinned-distance base case of L. Guth, A. Iosevich, Y. Ou,
and H. Wang, *Invent. Math.* **219** (2020), 779–830): given any finite tree `T` with at least one
edge, any vertex `v` of `T`, and any compact subset `A ⊆ ℝ²` with Hausdorff dimension
`dimH A > 5/4`, there exists a pin `x ∈ A` such that the set of Euclidean edge-length vectors of
injective realizations of `T` in `A` pinning `v` to `x` has positive Lebesgue measure in
`ℝ^{E(T)}`. -/
@[eval_problem]
theorem ou_taylor_pinned_tree_positive_measure {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : IsCompact A)
    (hdim : ENNReal.ofReal (5 / 4 : ℝ) < dimH A) :
    ∃ x ∈ A, 0 < MeasureTheory.volume (pinnedTreeEdgeLengthSet T v x A) := by
  sorry

end LeanEval.MeasureTheory.OuTaylorPinnedTree
