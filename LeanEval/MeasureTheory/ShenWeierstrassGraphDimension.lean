import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import EvalTools.Markers

/-!
# Hausdorff Dimension of the Graph of the Classical Weierstrass Cosine Function

This file formalizes Weixiao Shen's theorem (2018) determining the exact Hausdorff dimension of the
graph of the classical Weierstrass cosine function
$$W_{\lambda, b}(x) = \sum_{k=0}^{\infty} \lambda^k \cos(2\pi b^k x)$$
over $[0, 1]$: for every integer $b \ge 2$ and every real number $\lambda$ with $b^{-1} < \lambda < 1$,
$$\dim_H \{(x, W_{\lambda, b}(x)) \mid x \in [0, 1]\} = 2 + \frac{\log \lambda}{\log b}.$$

Since $b \ge 2$ and $b^{-1} < \lambda < 1$, we have $0 < \lambda < 1$, so the series defining
`weierstrassCos lam b x` converges uniformly and absolutely on $\mathbb{R}$, $\log b > 0$, and
$1 < 2 + \log \lambda / \log b < 2$. Moreover, `ℝ × ℝ` carries the product sup-norm metric, which is
bi-Lipschitz equivalent to the Euclidean metric on $\mathbb{R}^2$ and therefore yields the identical
Hausdorff dimension `dimH`.

## References

- W. Shen, *Hausdorff dimension of the graphs of the classical Weierstrass functions*,
  Math. Z. 289 (2018), no. 1–2, 223–266, https://doi.org/10.1007/s00209-017-1949-1.
-/

namespace LeanEval.MeasureTheory.ShenWeierstrassGraphDimension

/-- The classical Weierstrass cosine function
`W_{λ, b}(x) = ∑_{k=0}^∞ λ^k cos(2π b^k x)`. -/
noncomputable def weierstrassCos (lam : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)

/-- **Shen's Theorem on the Hausdorff Dimension of the Classical Weierstrass Cosine Graph**
(W. Shen, *Hausdorff dimension of the graphs of the classical Weierstrass functions*,
Math. Z. 289 (2018), no. 1–2, 223–266): for every integer `b ≥ 2` and every real `lam`
satisfying `b⁻¹ < lam < 1`, the graph of `weierstrassCos lam b` over `[0, 1]` has Hausdorff
dimension `2 + Real.log lam / Real.log b`. -/
@[eval_problem]
theorem shen_dimH_graph_weierstrassCos
    {b : ℕ} (hb : 2 ≤ b) {lam : ℝ} (hlo : (b : ℝ)⁻¹ < lam) (hhi : lam < 1) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} =
      ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ)) := by
  sorry

end LeanEval.MeasureTheory.ShenWeierstrassGraphDimension
