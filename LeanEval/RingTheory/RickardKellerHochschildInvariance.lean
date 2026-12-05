import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Linear.LinearFunctor
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.RingTheory.HochschildCohomology.Bimodule
import EvalTools.Markers

/-!
# Rickard–Keller Derived Invariance of Algebraic Hochschild Cohomology

This file states the derived Morita invariance of algebraic Hochschild cohomology `HHⁿ(A, A)`
for associative algebras projective over a commutative ring `R`, proved by J. Rickard (1991)
and B. Keller (1994).

Two associative `R`-algebras `A` and `B` are *derived Morita equivalent over `R`* if there is an
`R`-linear triangulated equivalence between their bounded homotopy categories of finitely
generated projective left modules, `K^b(proj-A) ≌ K^b(proj-B)`. When `A` and `B` are projective
as `R`-modules, derived Morita equivalence implies that their algebraic Hochschild cohomology
modules `HHⁿ(A, A)` and `HHⁿ(B, B)` are `R`-linearly isomorphic in every degree `n : ℕ`.

## References

* J. Rickard, *Derived equivalences as derived functors*, J. London Math. Soc. (2) **43** (1991),
  37–48, Proposition 2.5 and Theorem 3.3, doi:10.1112/jlms/s2-43.1.37.
* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) **27** (1994), 63–102, §4,
  doi:10.24033/asens.1689.
* A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*, Springer, Cham,
  2014, Theorem 6.3.20, doi:10.1007/978-3-319-07968-4.
-/

namespace LeanEval.RingTheory.RickardKellerHochschildInvariance

open CategoryTheory
open scoped ModuleCat.Algebra

universe w u u'

/-- An `R`-linear derived Morita equivalence between two associative `R`-algebras `A` and `B`
over a commutative semiring `R` is an `R`-linear triangulated equivalence between their bounded
homotopy categories of finitely generated projective left modules,
`K^b(proj-A) ≌ K^b(proj-B)`. -/
structure DerivedMoritaEquivalence (R : Type w) [CommSemiring R]
    (A : Type u) [Ring A] [Algebra R A] (B : Type u') [Ring B] [Algebra R B] where
  /-- The underlying equivalence `K^b(proj-A) ≌ K^b(proj-B)`. -/
  eqv : TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules A).FullSubcategory ≌
    TauCeti.HomotopyCategory.Bounded (TauCeti.finiteProjectiveModules B).FullSubcategory
  /-- Compatibility of `eqv.functor` with `ℤ`-shifts. -/
  commShift : eqv.functor.CommShift ℤ := by infer_instance
  /-- Preservation of distinguished triangles by `eqv.functor`. -/
  isTriangulated : eqv.functor.IsTriangulated := by infer_instance
  /-- Scalar `R`-linearity of `eqv.functor`. -/
  linear : eqv.functor.Linear R := by infer_instance

/-- Two associative `R`-algebras `A` and `B` over a commutative semiring `R` are derived Morita
equivalent over `R` if there exists an `R`-linear triangulated equivalence
`K^b(proj-A) ≌ K^b(proj-B)`. -/
def IsDerivedMoritaEquivalent (R : Type w) [CommSemiring R]
    (A : Type u) [Ring A] [Algebra R A] (B : Type u') [Ring B] [Algebra R B] : Prop :=
  Nonempty (DerivedMoritaEquivalence R A B)

/-- **Rickard–Keller Derived Invariance of Algebraic Hochschild Cohomology**:
if `A` and `B` are associative `R`-algebras over a commutative ring `R` that are projective as
`R`-modules and derived Morita equivalent over `R`, then their algebraic Hochschild cohomology
modules `HHⁿ(A, A)` and `HHⁿ(B, B)` are `R`-linearly isomorphic in every degree `n`. -/
@[eval_problem]
theorem rickard_derivedInvariant_hochschildBimoduleCohomology
    (R : Type w) [CommRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Projective R A]
    {B : Type u'} [Ring B] [Algebra R B] [Module.Projective R B]
    (h : IsDerivedMoritaEquivalent R A B) (n : ℕ) :
    Nonempty (TauCeti.hochschildBimoduleCohomology R A A n ≃ₗ[R]
      TauCeti.hochschildBimoduleCohomology R B B n) := by
  sorry

end LeanEval.RingTheory.RickardKellerHochschildInvariance
