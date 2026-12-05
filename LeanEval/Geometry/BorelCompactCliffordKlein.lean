import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Covering.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import EvalTools.Markers

/-!
# Borel's Compact Clifford–Klein Forms Theorem

Every complete, finite-dimensional, boundaryless, simply connected, globally symmetric smooth
Riemannian manifold `M` admits a compact Clifford–Klein form: a smooth Riemannian Galois covering
`proj : M → N` onto a compact, connected, smooth, boundaryless Riemannian manifold `N` modeled on
the same model with corners `I`.

By É. Cartan's de Rham decomposition for simply connected globally symmetric Riemannian spaces,
`M` splits isometrically as a product `M₀ × M₊ × M₋` of a Euclidean space `M₀ ≅ ℝ^k`, a compact
simply connected symmetric space `M₊`, and a symmetric space `M₋ = G / K` of non-compact type.
The Euclidean factor admits the flat torus quotient `ℝ^k → ℝ^k / ℤ^k`, the compact factor `M₊` is
already compact, and by A. Borel's 1963 theorem the connected linear semisimple Lie group
`G = Isom⁰(M₋)` contains a torsion-free uniform (cocompact) arithmetic lattice `Γ ⊂ G`, yielding a
compact Riemannian quotient `Γ \ M₋`. Taking the product of these quotients produces a compact
connected smooth Riemannian manifold `N` covered by `M` via a smooth Riemannian Galois covering.

All underlying manifold, Riemannian bundle, smooth Riemannian isometry, local Riemannian isometry,
topological covering map, and simple-connectedness definitions are reused directly from Mathlib and
TauCeti, with only the two concise predicates `IsRiemannianSymmetricSpace` and
`IsRiemannianGaloisCovering` defined locally.

## References

* A. Borel, *Compact Clifford–Klein forms of symmetric spaces*, *Topology* **2** (1963), no. 1–2,
  111–122, DOI: `10.1016/0040-9383(63)90026-0`.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics **34**, American Mathematical Society, 2001, ISBN `978-0-8218-2848-9`.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **68**, Springer, 1972, DOI: `10.1007/978-3-642-86426-1`.
-/

namespace LeanEval.Geometry.BorelCompactCliffordKlein

open Bundle TauCeti
open scoped ContDiff Manifold

/-- A Riemannian manifold `M` modeled on `I` is **globally symmetric** if every point `p : M`
admits a smooth Riemannian isometry `s` fixing `p` whose differential at `p` is `-id`. -/
def IsRiemannianSymmetricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ s : RiemannianIsometry I I M M,
    s p = p ∧ mfderiv I I s p = -ContinuousLinearMap.id ℝ (TangentSpace I p)

/-- A map `proj : M' → M` between Riemannian manifolds is a **smooth Riemannian Galois covering**
if it is a surjective topological covering map and a local Riemannian isometry whose group of
smooth Riemannian deck isometries acts transitively on every fiber. -/
def IsRiemannianGaloisCovering
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace I y)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    (proj : M' → M) : Prop :=
  IsLocalRiemannianIsometry I J proj ∧ IsCoveringMap proj ∧ Function.Surjective proj ∧
    ∀ ⦃y₁ y₂ : M'⦄, proj y₁ = proj y₂ →
      ∃ Φ : RiemannianIsometry I I M' M', proj ∘ Φ = proj ∧ Φ y₁ = y₂

universe uE uH u

/-- **Borel's Compact Clifford–Klein Forms Theorem** (A. Borel, *Topology* **2** (1963), 111–122,
DOI: `10.1016/0040-9383(63)90026-0`; together with Cartan's decomposition of simply connected
globally symmetric spaces into Euclidean, compact, and non-compact factors): every smooth (`C^∞`),
complete, finite-dimensional, boundaryless, simply connected, globally symmetric Riemannian
manifold `M` admits a smooth Riemannian Galois covering `proj : M → N` onto a compact, connected,
smooth, boundaryless Riemannian manifold `N` modeled on the same model `I`. -/
@[eval_problem]
theorem borel_exists_compact_riemannianGaloisCovering
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    (hSymm : IsRiemannianSymmetricSpace I M) :
    ∃ (N : Type u) (_ : MetricSpace N) (_ : ChartedSpace H N) (_ : IsManifold I ∞ N)
      (_ : RiemannianBundle (fun x : N ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I N) (_ : CompactSpace N) (_ : ConnectedSpace N)
      (proj : M → N), IsRiemannianGaloisCovering I I proj := by
  sorry

end LeanEval.Geometry.BorelCompactCliffordKlein
