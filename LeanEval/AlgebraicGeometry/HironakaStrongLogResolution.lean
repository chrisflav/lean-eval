import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Over
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Basic
import EvalTools.Markers

/-!
# Hironaka's Strong Log Resolution with Simple Normal Crossings Boundary

In characteristic zero, every reduced, separated scheme `X` of finite type over a field `k`,
equipped with a quasi-coherent ideal sheaf `D` restricting to a simple (algebraic) normal
crossings divisor on `X.regularLocus` and a quasi-coherent ideal sheaf `I` with nowhere-dense
support, admits a strong log resolution `f : Y ⟶ X` over `k` realized as a finite modification
blowup tower whose exceptional locus `f ⁻¹' f.centre` is cut out by a simple normal crossings
divisor `E` such that `((I.comap f) * (D.comap f) * E).radical` is also a simple normal crossings
divisor over `k`.

This file reuses Mathlib's `Scheme`, `Scheme.Over`, `Scheme.IdealSheafData`, and morphism
properties together with TauCeti's `TauCeti.AlgebraicGeometry.IsModification`,
`TauCeti.AlgebraicGeometry.IsRegular`, `AlgebraicGeometry.Scheme.regularLocus`,
`AlgebraicGeometry.Scheme.Hom.isoLocus`, `AlgebraicGeometry.Scheme.Hom.centre`,
`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier`,
`AlgebraicGeometry.Scheme.IdealSheafData.blowup`, and `TauCeti.SmoothPair.AlgebraicChart`.

## References

* H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
  zero. I*, Ann. of Math. (2) **79** (1964), 109–203, `doi:10.2307/1970486`, Main Theorems I & II.
* H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
  zero. II*, Ann. of Math. (2) **79** (1964), 205–326, `doi:10.2307/1970547`.
* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing up
  the maximum strata of a local invariant*, Invent. Math. **128** (1997), 207–302,
  `doi:10.1007/s002220050141`, Theorems 1.6 & 1.10.
* J. Włodarczyk, *Simple Hironaka resolution in characteristic zero*, J. Amer. Math. Soc. **18**
  (2005), no. 4, 779–822, `doi:10.1090/S0894-0347-05-00493-5`, Theorems 1.0.1 & 1.0.2.
* J. Kollár, *Lectures on Resolution of Singularities*, Ann. of Math. Stud., vol. 166, Princeton
  Univ. Press, Princeton, NJ, 2007, ISBN `978-0-691-12923-5`, Theorems 3.26 & 3.36.
-/

namespace LeanEval.AlgebraicGeometry.HironakaStrongLogResolution

open CategoryTheory TopologicalSpace _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair

universe u

/-- A quasi-coherent ideal sheaf `D` on a `K`-scheme `X` is a simple (algebraic) normal crossings
divisor over `K` if every point `x : X` admits an affine open neighborhood `U` equipped with a
relative algebraic normal crossings chart `AlgebraicChart K _ (D.ideal U)`. -/
def IsNormalCrossings (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Nonempty (AlgebraicChart K
    (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom) (D.ideal U))

/-- A *desingularization* (resolution of singularities) of a scheme `X` is a proper birational
morphism (modification) `f : Y ⟶ X` whose source `Y` is a regular scheme. -/
structure IsDesingularization {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop where
  /-- The morphism `f` is a proper birational modification. -/
  isModification : IsModification f
  /-- The source scheme `Y` is regular. -/
  isRegular_source : IsRegular Y

/-- A *principalization* of a quasi-coherent ideal sheaf `I` on `X` is a desingularization
`f : Y ⟶ X` such that `I.comap f` is an effective Cartier divisor on `Y` and `f ∣_ U` is an
isomorphism for every open subscheme `U ⊆ X.regularLocus \ V(I)`. -/
structure IsPrincipalization {Y X : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop
    extends IsDesingularization f where
  /-- The total transform `I.comap f` is an effective Cartier divisor on `Y`. -/
  isEffectiveCartier_comap : (I.comap f).IsEffectiveCartier
  /-- `f` restricts to an isomorphism over every open subscheme inside `X.regularLocus \ V(I)`. -/
  isIso_morphismRestrict_of_subset_regularLocus_diff_support :
    ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus ∩ (I.support : Set X)ᶜ → IsIso (f ∣_ U)

/-- A *log resolution* of `(X, I)` over `K` is a `K`-morphism `f : Y ⟶ X` principalizing `I` such
that the reduced pullback `(I.comap f).radical` is a simple normal crossings divisor over `K`. -/
structure IsLogResolution (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (I : X.IdealSheafData)
    (f : Y ⟶ X) [f.IsOver (Spec (.of K))] : Prop
    extends IsPrincipalization I f where
  /-- The reduced pullback `(I.comap f).radical` is simple normal crossings over `K`. -/
  isNormalCrossings_radical_comap : IsNormalCrossings K (I.comap f).radical

/-- `IsBlowupTower n f` holds when `f : Y ⟶ X` factors as a tower of `n` proper birational
blowup modifications `C.blowupToBase : C.blowup ⟶ ·` followed at the top by an isomorphism. -/
inductive IsBlowupTower : ℕ → ∀ {Y X : Scheme.{u}}, (Y ⟶ X) → Prop
  | zero {Y X : Scheme.{u}} (f : Y ⟶ X) [IsIso f] : IsBlowupTower 0 f
  | succ {k : ℕ} {Y X : Scheme.{u}} (C : X.IdealSheafData) (g : Y ⟶ C.blowup)
      [IsModification C.blowupToBase] (hg : IsBlowupTower k g) :
      IsBlowupTower (k + 1) (g ≫ C.blowupToBase)

/-- **Hironaka's Strong Log Resolution with Simple Normal Crossings Boundary**
(H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
zero. I, II*, Ann. of Math. (2) **79** (1964), 109–203 and 205–326, Main Theorems I & II;
E. Bierstone and P. D. Milman, *Invent. Math.* **128** (1997), Theorems 1.6 & 1.10;
J. Włodarczyk, *J. Amer. Math. Soc.* **18** (2005), Theorems 1.0.1 & 1.0.2;
J. Kollár, *Lectures on Resolution of Singularities*, 2007, Theorems 3.26 & 3.36):
given a reduced, separated scheme `X` of finite type over a field `k` of characteristic zero,
a quasi-coherent ideal sheaf `D` whose restriction to every open subscheme `U ⊆ X.regularLocus`
is a simple (algebraic) normal crossings divisor over `k`, and a quasi-coherent ideal sheaf `I`
on `X` with nowhere-dense support, there exists a finite modification blowup tower
`f : Y ⟶ X` over `k` that is a log resolution of `(X, I)` over `k` (restricting to an
isomorphism over every open subscheme of `X.regularLocus \ V(I)`) with simple normal crossings
exceptional divisor `E` cutting out `f ⁻¹' f.centre` (the exceptional locus of `f`) and combined
simple normal crossings boundary `((I.comap f) * (D.comap f) * E).radical`. -/
@[eval_problem]
theorem hironaka_strong_log_resolution (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (D : X.IdealSheafData)
    (hD : ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus → IsNormalCrossings k (D.comap U.ι))
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsLogResolution k I f ∧ IsBlowupTower n f ∧ IsNormalCrossings k E ∧
        IsNormalCrossings k ((I.comap f) * (D.comap f) * E).radical ∧
        (E.support : Set Y) = f ⁻¹' f.centre := by
  sorry

end LeanEval.AlgebraicGeometry.HironakaStrongLogResolution
