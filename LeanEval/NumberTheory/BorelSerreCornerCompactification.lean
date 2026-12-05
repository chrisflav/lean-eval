import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.Commensurable
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import EvalTools.Markers

/-!
# Borel–Serre Compactification of Arithmetic Locally Symmetric Spaces

This module states the Borel–Serre compactification theorem for arithmetic locally symmetric
spaces attached to connected semisimple linear algebraic $\mathbb{Q}$-groups.

Let $G \le \mathrm{GL}_{n,\mathbb{Q}}$ be a smooth, geometrically connected, semisimple
$\mathbb{Q}$-group cut out by a Hopf ideal
$I \subset \mathcal{O}(\mathrm{GL}_{n,\mathbb{Q}})$, let $K_\infty \le G(\mathbb{R})$ be a
maximal compact subgroup, and let $\Gamma \le G(\mathbb{R})$ be a torsion-free arithmetic
subgroup (commensurable with $G(\mathbb{R}) \cap \mathrm{GL}_n(\mathbb{Z})$). Then the
arithmetic locally symmetric space $\Gamma \backslash G(\mathbb{R}) / K_\infty$ embeds as an
open dense subset—and in fact as the manifold interior—of a compact Hausdorff smooth
($C^\infty$) manifold with corners $Z$ modeled on the Euclidean quadrant $[0, \infty)^d$ such
that the inclusion $\Gamma \backslash G(\mathbb{R}) / K_\infty \hookrightarrow Z$ is a homotopy
equivalence.

We reuse `TauCeti.HopfIdeal`, `TauCeti.GeneralLinear.coordinateHopfAlgebra`,
`TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra`,
`TauCeti.GeneralLinear.hopfIdealPointsSubgroup`, `TauCeti.FiniteTypeCommHopfAlgCat.quotient`,
and `TauCeti.semisimpleCommHopfAlgProperty` from TauCeti, together with Mathlib's
`EuclideanQuadrant`, `modelWithCornersEuclideanQuadrant` (`𝓡c`), `ChartedSpace`, `IsManifold`,
`ModelWithCorners.interior`, `Subgroup.Commensurable`, `DoubleCoset.Quotient`, and
`ContinuousMap.HomotopyEquiv`.

## References

* A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. **48** (1973),
  436–491, Theorem 9.3, <https://doi.org/10.1007/BF02566134>.
-/

noncomputable section

open scoped ContDiff Manifold

namespace LeanEval.NumberTheory.BorelSerreCornerCompactification

/-- The real Lie subgroup $G(\mathbb{R}) \le \mathrm{GL}_n(\mathbb{R})$ of the closed algebraic
$\mathbb{Q}$-group cut out by a Hopf ideal $I$ of $\mathcal{O}(\mathrm{GL}_{n,\mathbb{Q}})$. -/
abbrev realPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I ℝ

/-- The standard integral subgroup $G(\mathbb{R}) \cap \mathrm{GL}_n(\mathbb{Z})$ inside
$G(\mathbb{R})$. -/
def integralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup ↥(realPointsSubgroup I) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range.subgroupOf (realPointsSubgroup I)

/-- A subgroup $\Gamma \le G(\mathbb{R})$ is arithmetic if it is commensurable with
$G(\mathbb{R}) \cap \mathrm{GL}_n(\mathbb{Z})$. -/
def IsArithmeticSubgroupOf {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (Γ : Subgroup ↥(realPointsSubgroup I)) : Prop :=
  Γ.Commensurable (integralSubgroup I)

/-- A subgroup $K \le G$ of a topological group is maximal compact if it is compact and not
strictly contained in any compact subgroup of $G$. -/
def IsMaximalCompactSubgroup {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K

/-- The arithmetic locally symmetric space $\Gamma \backslash G_\infty / K_\infty$, realized as
the double-coset quotient with the quotient topology. -/
def LocallySymmetricQuotient {G : Type*} [Group G] (Γ K : Subgroup G) : Type _ :=
  DoubleCoset.Quotient (Γ : Set G) K

/-- Quotient topology on `LocallySymmetricQuotient`. -/
instance instTopologicalSpaceLocallySymmetricQuotient {G : Type*} [Group G]
    [TopologicalSpace G] (Γ K : Subgroup G) :
    TopologicalSpace (LocallySymmetricQuotient Γ K) :=
  instTopologicalSpaceQuotient

/-- **Borel–Serre Compactification Theorem** (Borel–Serre 1973, Theorem 9.3): for a smooth,
geometrically connected, semisimple algebraic $\mathbb{Q}$-group $G \le \mathrm{GL}_{n,\mathbb{Q}}$
defined by a Hopf ideal $I$, a maximal compact subgroup $K_\infty \le G(\mathbb{R})$, and a
torsion-free arithmetic subgroup $\Gamma \le G(\mathbb{R})$, there exist a dimension $d \in
\mathbb{N}$, a compact Hausdorff smooth ($C^\infty$) manifold with corners $Z$ modeled on
`EuclideanQuadrant d`, and a homotopy equivalence
$e : \Gamma \backslash G(\mathbb{R}) / K_\infty \to Z$ that is an open dense embedding whose
image is the interior of $Z$. -/
@[eval_problem]
theorem borel_serre_corner_compactification {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hSS : TauCeti.semisimpleCommHopfAlgProperty ℚ
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra ℚ n) I))
    (K_inf : Subgroup ↥(realPointsSubgroup I))
    (hK : IsMaximalCompactSubgroup K_inf)
    (Γ : Subgroup ↥(realPointsSubgroup I))
    (hΓ : IsArithmeticSubgroupOf I Γ)
    (hTf : ∀ γ : Γ, γ ≠ 1 → ¬ IsOfFinOrder γ) :
    ∃ (d : ℕ) (Z : Type) (_ : TopologicalSpace Z)
      (_ : T2Space Z) (_ : CompactSpace Z)
      (_ : ChartedSpace (EuclideanQuadrant d) Z)
      (_ : IsManifold (𝓡c d) ∞ Z)
      (e : ContinuousMap.HomotopyEquiv (LocallySymmetricQuotient Γ K_inf) Z),
      Topology.IsOpenEmbedding e.toFun ∧
      DenseRange e.toFun ∧
      Set.range e.toFun = (𝓡c d).interior Z := by
  sorry

end LeanEval.NumberTheory.BorelSerreCornerCompactification
