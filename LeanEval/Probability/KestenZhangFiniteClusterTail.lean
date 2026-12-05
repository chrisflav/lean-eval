import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import TauCeti.Probability.Percolation.Basic
import EvalTools.Markers

namespace LeanEval.Probability.KestenZhangFiniteClusterTail

/-!
# Kesten–Zhang supercritical finite-cluster volume tail bound

In supercritical Bernoulli bond percolation on the $d$-dimensional hypercubic lattice $\mathbb{Z}^d$
($d \ge 2$, $p > p_c(d)$), the probability that the open cluster $C(x)$ of a vertex
$x \in \mathbb{Z}^d$ is finite and has cardinality at least $n$ decays stretched-exponentially of
surface order: there exist constants $C, c > 0$ depending only on $d$ and $p$ such that for every
$x \in \mathbb{Z}^d$ and $n \in \mathbb{N}$,

$$\mathbb{P}_p\bigl(|C(x)| < \infty \text{ and } |C(x)| \ge n\bigr)
  \le C \exp\!\bigl(-c\, n^{(d - 1) / d}\bigr).$$

This upper bound was proved above the slab critical probability by H. Kesten and Y. Zhang
(*Ann. Probab.* **18** (1990), no. 2, 537–555, Theorem 1) and extended to the entire supercritical
regime $p > p_c(d)$ by the Grimmett–Marstrand slab theorem
(*Proc. Roy. Soc. London Ser. A* **430** (1990), no. 1879, 439–457, Theorem A; see also
G. R. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Theorem 8.65).
-/

open MeasureTheory SimpleGraph TauCeti

/-- **Kesten–Zhang supercritical finite-cluster volume tail bound**
(H. Kesten and Y. Zhang, *Ann. Probab.* **18** (1990), no. 2, 537–555, Theorem 1;
G. R. Grimmett and J. M. Marstrand, *Proc. Roy. Soc. London Ser. A* **430** (1990), no. 1879,
439–457, Theorem A; G. R. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Theorem 8.65):
for every dimension `d ≥ 2` and supercritical bond percolation parameter `p ∈ [0, 1]` with
`criticalProb d < p`, there exist constants `C, c > 0` such that for every vertex `x : Fin d → ℤ`
and every `n : ℕ`, the probability under `bondPercolation d p` that the open cluster
`(G.connectedComponentMk x).supp` is finite and has cardinality at least `n` is at most
`C * Real.exp (-c * (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))`. -/
@[eval_problem]
theorem kesten_zhang_finite_cluster_tail (d : ℕ) (hd : 2 ≤ d)
    (p : unitInterval) (hp : criticalProb d < (p : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (x : Fin d → ℤ) (n : ℕ),
        (bondPercolation d p).real
            {G | (G.connectedComponentMk x).supp.Finite ∧
              n ≤ (G.connectedComponentMk x).supp.ncard} ≤
          C * Real.exp (-c * (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) := by
  sorry

end LeanEval.Probability.KestenZhangFiniteClusterTail
