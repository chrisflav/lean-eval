import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import TauCeti.Geometry.Manifold.Complex.Stein.Basic
import EvalTools.Markers

/-!
# Andreotti–Frankel Stein Cohomology Vanishing Theorem

Every second-countable Stein complex manifold `W` of complex dimension `n` has vanishing integral
singular cohomology `H^k(W; ℤ) = 0` in all degrees `k > n`.

This module states the theorem directly in terms of canonical `TauCeti` definitions:
* `TauCeti.IsSteinManifold 𝓘(ℂ, Fin n → ℂ) W` from `TauCeti.Geometry.Manifold.Complex.Stein.Basic`,
  which requires holomorphic convexity (`IsCompact (mholomorphicHull I K)` for compact `K`), global
  holomorphic point separation (which automatically implies `T2Space W` via
  `TauCeti.IsSteinManifold.t2Space`), and local holomorphic coordinates by global holomorphic maps
  with injective differential at every point;
* `TopCat.integralCohomology` from `TauCeti.AlgebraicTopology.Cohomology.IntegralCup`, the integral
  singular cohomology `H^k(W; ℤ)` in `ModuleCat.{0} ℤ`.

## References

* A. Andreotti and T. Frankel, *The Lefschetz theorem on hyperplane sections*, *Ann. of Math.* (2)
  **69** (1959), no. 3, 713–717, Theorem 1, `doi:10.2307/1970034`.
* Y. Eliashberg, *Topological characterization of Stein manifolds of dimension > 2*,
  *Internat. J. Math.* **1** (1990), no. 1, 29–46, Section 1.1,
  `doi:10.1142/s0129167x90000034`.
* R. E. Gompf, *Handlebody construction of Stein surfaces*, *Ann. of Math.* (2) **148** (1998),
  no. 2, 619–693, Theorem 1.3, `doi:10.2307/121005`.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland (1990), Definition 5.1.3 and Theorem 5.1.6.
-/

namespace LeanEval.Geometry.AndreottiFrankelSteinCohomology

open scoped ContDiff Manifold

/-- **Andreotti–Frankel Stein Cohomology Vanishing Theorem** (A. Andreotti and T. Frankel,
*The Lefschetz theorem on hyperplane sections*, *Ann. of Math.* (2) **69** (1959), no. 3,
713–717, Theorem 1; Y. Eliashberg, *Internat. J. Math.* **1** (1990), no. 1, 29–46, Section 1.1;
R. E. Gompf, *Ann. of Math.* (2) **148** (1998), no. 2, 619–693, Theorem 1.3):
every second-countable `n`-dimensional Stein complex manifold `W` has vanishing integral singular
cohomology in all degrees `k > n`. -/
@[eval_problem]
theorem andreotti_frankel_stein_cohomology_vanishing
    (n : ℕ) (W : Type) [TopologicalSpace W] [SecondCountableTopology W]
    [ChartedSpace (Fin n → ℂ) W] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ W]
    [TauCeti.IsSteinManifold 𝓘(ℂ, Fin n → ℂ) W] :
    ∀ k : ℕ, n < k → Subsingleton ((TopCat.of W).integralCohomology k) := by
  sorry

end LeanEval.Geometry.AndreottiFrankelSteinCohomology
