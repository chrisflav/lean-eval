import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL
import TauCeti.Geometry.Manifold.PLGroupoid.Basic
import EvalTools.Markers

/-!
# Zeeman's Triangulation Extension Lemma with Boundary-Collar Interior Placement

Given a finite simplicial precomplex `X` and a simplexwise linear embedding `φ : |X| → M` into a
compact Hausdorff piecewise-linear `d`-manifold `M` (modelled on a `ModelWithCorners ℝ E H` whose
range is a convex polyhedron, covering both boundaryless PL manifolds and PL manifolds with
boundary), pushing `M` into its interior along a PL boundary collar when `d = n + 1 ≥ 1` and
extending yields a finite PL triangulation `M'` of `M` containing a subdivision `X''` of `X`
(`PLHomeomorphic X'' X`) as a subcomplex all of whose vertices are interior vertices of `M'`
(each having a combinatorial `n`-sphere link in `M'`).

## References

* E. C. Zeeman, *Seminar on Combinatorial Topology*, Institut des Hautes Études Scientifiques
  (1963), Chapter 1, Lemma 4.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete **69**, Springer-Verlag, Berlin (1972), Theorem 2.11 and
  Theorem 2.25, `doi:10.1007/978-3-642-81735-9`.
* R. H. Bing, *The Geometric Topology of 3-Manifolds*, AMS Colloquium Publications **40** (1983),
  Section I.2.
-/

namespace LeanEval.AlgebraicTopology.ZeemanTriangulationExtension

open Finset Set Topology TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Manifold

universe u v

/-- A simplicial precomplex `K` on vertex type `ι` is a **PL triangulation** of a PL `d`-manifold
`M` (modelled on `I : ModelWithCorners ℝ E H` with `FiniteDimensional ℝ E`,
`Module.finrank ℝ E = d`, and `HasGroupoid M (PLGroupoid I)`) if:
1. `K` is a combinatorial `d`-manifold (`IsCombinatorialManifold K d`);
2. `M` carries the PL atlas `HasGroupoid M (PLGroupoid I)` with finite-dimensional model `E`
   of rank `d`;
3. there is a homeomorphism `e` from the weak polyhedron of `K` onto `M` whose reading in the
   PL charts of `M` and model `I` is locally piecewise linear in the barycentric coordinates of
   `K`. -/
def IsPLTriangulation {ι : Type u} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    (M : Type v) [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  FiniteDimensional ℝ E ∧
  HasGroupoid M (PLGroupoid I) ∧
  Module.finrank ℝ E = d ∧
  K.IsCombinatorialManifold d ∧
  ∃ e : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K} ≃ₜ M,
    ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K},
      ∃ U : Set (ι → ℝ), IsOpen U ∧ (x.1.1 : ι → ℝ) ∈ U ∧
        ∃ f : (ι → ℝ) → E,
          IsPLOn f (U ∩ realizedCoords K) ∧
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ K},
            (y.1.1 : ι → ℝ) ∈ U →
              e y ∈ (chartAt H (e x)).source ∧
              f (y.1.1 : ι → ℝ) = I (chartAt H (e x) (e y))

/-- A map `φ` from the weak polyhedron of `X` into a PL `d`-manifold `M` (modelled on `I` with
`FiniteDimensional ℝ E`, `Module.finrank ℝ E = d`, and `HasGroupoid M (PLGroupoid I)`) is a
**piecewise-linear embedding** (`IsPLEmbedding`) if `φ` is a topological embedding
(`Topology.IsEmbedding φ`) and near every point `x` of `|X|`, its reading in `I ∘ chartAt H (φ x)`
extends to a piecewise-linear map on an open neighborhood of `x` in barycentric coordinate space. -/
def IsPLEmbedding {ι : Type u} (X : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M) : Prop :=
  FiniteDimensional ℝ E ∧
  HasGroupoid M (PLGroupoid I) ∧
  Module.finrank ℝ E = d ∧
  Topology.IsEmbedding φ ∧
  ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X},
    ∃ U : Set (ι → ℝ), IsOpen U ∧ (x.1.1 : ι → ℝ) ∈ U ∧
      ∃ f : (ι → ℝ) → E,
        IsPLOn f (U ∩ realizedCoords X) ∧
        ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
          (y.1.1 : ι → ℝ) ∈ U →
            φ y ∈ (chartAt H (φ x)).source ∧
            f (y.1.1 : ι → ℝ) = I (chartAt H (φ x) (φ y))

/-- A map `φ` from the weak polyhedron of `X` into a PL `d`-manifold `M` is a
**simplexwise linear embedding** (`IsSimplexwiseLinearEmbedding`) if `φ` is a piecewise-linear
embedding (`IsPLEmbedding X I d φ`) such that on every face `σ ∈ X`, the closed simplex of `σ`
maps into a PL chart `c ∈ (PLGroupoid I).maximalAtlas M` in which `I ∘ c ∘ φ` agrees with a
single continuous affine map `A : (ι → ℝ) →ᴬ[ℝ] E`. -/
def IsSimplexwiseLinearEmbedding {ι : Type u} (X : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M) : Prop :=
  IsPLEmbedding X I d φ ∧
  ∀ σ ∈ X, ∃ c ∈ (PLGroupoid I).maximalAtlas M,
    ∃ A : (ι → ℝ) →ᴬ[ℝ] E,
      ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
        y.1.1.support ⊆ σ → φ y ∈ c.source ∧ I (c (φ y)) = A (y.1.1 : ι → ℝ)

/-- **Zeeman's Triangulation Extension Lemma with Boundary-Collar Interior Placement**
(Zeeman 1963, *Seminar on Combinatorial Topology*, Chapter 1, Lemma 4; Rourke–Sanderson 1972,
*Introduction to Piecewise-Linear Topology*, Theorem 2.11 and Theorem 2.25):

Given a finite simplicial precomplex `X` and a simplexwise linear embedding `φ : |X| → M` into a
compact Hausdorff PL `d`-manifold `M` (modelled on a polyhedral-range model `I`, so `M` is a
compact PL `d`-manifold possibly with boundary), pushing `M` into its interior along a PL boundary
collar when `d = n + 1 ≥ 1` and extending yields a finite PL triangulation `M'` of `M` that contains
some subdivision `X''` of `X` (`PLHomeomorphic X'' X`) as a subcomplex all of whose vertices are
interior vertices of `M'` (combinatorial `n`-sphere links). -/
@[eval_problem]
theorem zeeman_triangulation_extension_subdivision
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsSimplexwiseLinearEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' X'' : PreAbstractSimplicialComplex κ),
      M'.faces.Finite ∧ IsPLTriangulation M' I d M ∧ X'' ≤ M' ∧ PLHomeomorphic X'' X ∧
      (∀ {n : ℕ}, d = n + 1 → ∀ ⦃v : κ⦄, ({v} : Finset κ) ∈ X'' →
        IsCombinatorialSphere (link M' {v}) n) := by
  sorry

end LeanEval.AlgebraicTopology.ZeemanTriangulationExtension
