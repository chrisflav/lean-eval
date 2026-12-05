import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Smoothable
import EvalTools.Markers

/-!
# Low-Dimensional Smoothing and Smooth Structure Uniqueness (Radó–Moise–Munkres)

In dimensions `n ≤ 3`, the topological and smooth categories of manifolds coincide: every
Hausdorff, second-countable topological `n`-manifold without boundary admits a compatible `C^∞`
smooth structure, and any two homeomorphic Hausdorff, second-countable smooth `n`-manifolds without
boundary are smoothly diffeomorphic.

Both assertions fail starting in dimension `n = 4` (Freedman's non-smoothable `E₈` manifold and
exotic smooth structures on `ℝ⁴`).

We reuse `TauCeti.IsSmoothable` from `TauCeti.Geometry.Manifold.Smoothable` together with Mathlib's
`ChartedSpace`, `IsManifold`, `Diffeomorph`, `Homeomorph`, and `EuclideanSpace ℝ (Fin n)`.

## References

* T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Litt. Sci. Szeged 2 (1925), 101–121.
* E. E. Moise, *Affine structures in 3-manifolds. V. The triangulation theorem and Hauptvermutung*,
  Ann. of Math. (2) 56 (1952), 96–114, `doi:10.2307/1969769`.
* J. Munkres, *Obstructions to the smoothing of piecewise-differentiable homeomorphisms*,
  Ann. of Math. (2) 72 (1960), 521–554, Theorem 6.3, `doi:10.2307/1970228`.
* M. W. Hirsch and B. Mazur, *Smoothings of Piecewise Linear Manifolds*, Annals of Mathematics
  Studies 80, Princeton University Press, 1974.
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Graduate Texts in Mathematics 47,
  Springer, 1977, `doi:10.1007/978-1-4612-9906-6`.
* R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings,
  and Triangulations*, Annals of Mathematics Studies 88, Princeton University Press, 1977,
  `doi:10.1515/9781400881505`.
-/

namespace LeanEval.Topology.MoiseMunkresSmoothUniqueness

open TauCeti
open scoped ContDiff Manifold

universe u

/-- **Topological smoothability (smooth structure existence) in dimension `n`**: every Hausdorff
second-countable topological `n`-manifold without boundary (modelled on
`EuclideanSpace ℝ (Fin n)`) admits a `C^∞` smooth structure compatible with its topology. -/
def SmoothStructureExistence (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    IsSmoothable (𝓡 n) M

/-- **Smooth structure uniqueness in dimension `n`**: any two homeomorphic Hausdorff
second-countable smooth `n`-manifolds without boundary are smoothly diffeomorphic. -/
def SmoothStructureUniqueness (n : ℕ) : Prop :=
  ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
    Nonempty (M ≃ₜ N) → Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N)

/-- **Radó–Moise–Munkres low-dimensional smoothing and smooth structure uniqueness (`n ≤ 3`).**
In dimensions `n ≤ 3`, every Hausdorff second-countable topological `n`-manifold without boundary
admits a compatible `C^∞` smooth structure (`SmoothStructureExistence.{u} n`), and any two
homeomorphic Hausdorff second-countable smooth `n`-manifolds without boundary are smoothly
diffeomorphic (`SmoothStructureUniqueness.{u} n`). -/
@[eval_problem]
theorem moise_munkres_smooth_uniqueness {n : ℕ} (hn : n ≤ 3) :
    SmoothStructureExistence.{u} n ∧ SmoothStructureUniqueness.{u} n := by
  sorry

end LeanEval.Topology.MoiseMunkresSmoothUniqueness
