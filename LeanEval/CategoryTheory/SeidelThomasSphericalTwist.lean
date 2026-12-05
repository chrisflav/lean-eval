import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import TauCeti.CategoryTheory.Equivalence.Classes
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import EvalTools.Markers

/-!
# Seidel–Thomas Spherical Twist Braid Group Action

This file states the Seidel–Thomas theorem on spherical twists and faithful braid group actions
for $A_m$-configurations of $d$-spherical objects in the bounded derived category
$D^b(\mathrm{mod}\text{-}A)$ of finitely generated modules over a finite-dimensional algebra $A$
over a field $k$.

Given an $A_m$-configuration $(S_1, \dots, S_m)$ of $d$-spherical objects ($d \ge 1$) of finite
projective dimension with non-degenerate $d$-dimensional Serre pairings in
$D^b(\mathrm{mod}\text{-}A)$, there exist $k$-linear triangulated autoequivalences
$T_1, \dots, T_m$ satisfying:
1. distant commutation $T_i T_j \cong T_j T_i$ for $|i - j| \ge 2$,
2. Artin braid relations $T_i T_j T_i \cong T_j T_i T_j$ for $|i - j| = 1$,
3. faithfulness of the resulting braid group homomorphism
   $B_{m+1} \to \operatorname{Auteq}(D^b(\mathrm{mod}\text{-}A))$ whenever $d \ge 2$,
4. self-shift $T_i(S_i) \cong S_i[1 - d]$,
5. orthogonal fixation $T_i(E) \cong E$ whenever $\operatorname{Hom}^\bullet(S_i, E) = 0$, and
6. $1$-dimensional evaluation triangles
   $S_i[-r_0] \xrightarrow{u} E \to T_i(E) \to S_i[1 - r_0]$ whenever
   $\operatorname{Hom}^\bullet(S_i, E)$ is $1$-dimensional and concentrated in degree $r_0$.

## References

* P. Seidel and R. P. Thomas, *Braid group actions on derived categories of coherent sheaves*,
  Duke Math. J. **108** (2001), no. 1, 37–108, Definition 2.1, Definition 2.9, Proposition 2.10,
  Proposition 2.12, Theorem 2.17, and Theorem 2.18, doi:10.1215/s0012-7094-01-10812-0.
* D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, Oxford Mathematical
  Monographs, Oxford University Press, 2006, Chapter 8,
  doi:10.1093/acprof:oso/9780199296866.001.0001.
-/

namespace LeanEval.CategoryTheory.SeidelThomasSphericalTwist

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive
open _root_.CategoryTheory.Pretriangulated
open Category ZeroObject

universe u_k w v v' u u'

/-- An `R`-linear triangulated equivalence between two `R`-linear pretriangulated categories. -/
structure LinearTriangulatedEquivalence (R : Type w) [CommSemiring R]
    (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [_root_.CategoryTheory.Linear R C]
    (D : Type u') [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [_root_.CategoryTheory.Linear R D] where
  /-- The underlying equivalence `C ≌ D`. -/
  eqv : C ≌ D
  /-- Compatibility of `eqv.functor` with `ℤ`-shifts. -/
  commShift : eqv.functor.CommShift ℤ := by infer_instance
  /-- Preservation of distinguished triangles by `eqv.functor`. -/
  isTriangulated : eqv.functor.IsTriangulated := by infer_instance
  /-- Scalar `R`-linearity of `eqv.functor`. -/
  linear : eqv.functor.Linear R := by infer_instance

section BoundedDerivedLinear

variable (R : Type*) [Ring R] {A : Type u} [Category.{v} A] [Abelian A]
  [_root_.CategoryTheory.Linear R A] [HasDerivedCategory.{w} A]

/-- The `R`-linear structure on `DerivedCategory.Bounded A` inherited from `DerivedCategory A`. -/
noncomputable instance instLinearBoundedDerived :
    _root_.CategoryTheory.Linear R (DerivedCategory.Bounded A) :=
  inferInstanceAs (_root_.CategoryTheory.Linear R
    (DerivedCategory.TStructure.t (C := A)).bounded.FullSubcategory)

/-- `R`-linearity of the inclusion `DerivedCategory.Bounded.ι`. -/
instance instLinearBoundedι : (DerivedCategory.Bounded.ι (C := A)).Linear R :=
  ⟨fun _ _ ↦ rfl⟩

/-- `R`-linearity of the shift functors on `DerivedCategory.Bounded A`. -/
instance instLinearBoundedShift (n : ℤ) :
    (shiftFunctor (DerivedCategory.Bounded A) n).Linear R :=
  have := Functor.linear_of_iso R
    ((DerivedCategory.Bounded.ι (C := A)).commShiftIso n).symm
  Functor.linear_of_comp_faithful R _ DerivedCategory.Bounded.ι

end BoundedDerivedLinear

section SphericalDefinitions

variable (k : Type u_k) [Field k]
  {D : Type u} [Category.{v} D] [Preadditive D] [_root_.CategoryTheory.Linear k D]
  [HasShift D ℤ]

/-- An object `E : D` in a `k`-linear category with `ℤ`-shift over a field `k` is
**`d`-spherical** (`d : ℤ`) if `E ⟶ E` and `E ⟶ E⟦d⟧` are `1`-dimensional `k`-vector spaces
and `E ⟶ E⟦i⟧` vanishes for all `i ∉ {0, d}`. -/
def IsSpherical (d : ℤ) (E : D) : Prop :=
  (Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
    (Module.Finite k (E ⟶ E⟦d⟧) ∧ Module.finrank k (E ⟶ E⟦d⟧) = 1) ∧
    (∀ i : ℤ, i ≠ 0 → i ≠ d → ∀ f : E ⟶ E⟦i⟧, f = 0)

/-- An **`A_m`-configuration of `d`-spherical objects** over `k`: a tuple `S : Fin m → D` of
`d`-spherical objects such that adjacent objects (`|i - j| = 1`) have total shifted-`Hom`
dimension `1` (with finite-dimensional `Hom` spaces in every degree) and non-adjacent objects
(`|i - j| ≥ 2`) have vanishing shifted `Hom` spaces in every degree. -/
def IsAmConfiguration (d : ℤ) {m : ℕ} (S : Fin m → D) : Prop :=
  (∀ i : Fin m, IsSpherical k d (S i)) ∧
    (∀ i j : Fin m, |(i.val : ℤ) - (j.val : ℤ)| = 1 →
      (∀ r : ℤ, Module.Finite k (S i ⟶ (S j)⟦r⟧)) ∧
      (∑ᶠ r : ℤ, Module.finrank k (S i ⟶ (S j)⟦r⟧)) = 1) ∧
    (∀ i j : Fin m, 2 ≤ |(i.val : ℤ) - (j.val : ℤ)| →
      ∀ r : ℤ, Subsingleton (S i ⟶ (S j)⟦r⟧))

variable [∀ r : ℤ, (shiftFunctor D r).Additive] [∀ r : ℤ, (shiftFunctor D r).Linear k]

/-- The `k`-bilinear shifted Yoneda composition pairing
`(E ⟶ S⟦i⟧) × (S ⟶ E⟦d - i⟧) → (S ⟶ S⟦d⟧)`. -/
noncomputable def yonedaShiftPairing (d : ℤ) (S E : D) (i : ℤ) :
    (E ⟶ S⟦i⟧) →ₗ[k] (S ⟶ E⟦d - i⟧) →ₗ[k] (S ⟶ S⟦d⟧) :=
  LinearMap.mk₂ k
    (fun f g ↦ g ≫ (f⟦d - i⟧') ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).inv.app S)
    (fun _ _ _ ↦ by simp [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])
    (fun _ _ _ ↦ by
      simp [Functor.map_smul, _root_.CategoryTheory.Linear.smul_comp,
        _root_.CategoryTheory.Linear.comp_smul])
    (fun _ _ _ ↦ by simp [Preadditive.add_comp])
    (fun _ _ _ ↦ by simp [_root_.CategoryTheory.Linear.smul_comp])

/-- Non-degenerate `d`-dimensional Serre pairing at `S : D`: for every `E : D` and `i : ℤ`,
the morphism spaces `E ⟶ S⟦i⟧` and `S ⟶ E⟦d - i⟧` are finite-dimensional over `k` and
`yonedaShiftPairing k d S E i` is left and right non-degenerate. -/
def HasNonDegenerateSerrePairingAt (d : ℤ) (S : D) : Prop :=
  ∀ (E : D) (i : ℤ), Module.Finite k (E ⟶ S⟦i⟧) ∧ Module.Finite k (S ⟶ E⟦d - i⟧) ∧
    (∀ f : E ⟶ S⟦i⟧, (∀ g : S ⟶ E⟦d - i⟧, yonedaShiftPairing k d S E i f g = 0) → f = 0) ∧
    (∀ g : S ⟶ E⟦d - i⟧, (∀ f : E ⟶ S⟦i⟧, yonedaShiftPairing k d S E i f g = 0) → g = 0)

end SphericalDefinitions

/-- An object `S : DerivedCategory.Bounded C` has **finite projective dimension** if it is
isomorphic in `DerivedCategory C` to the image of a bounded cochain complex of projective
objects of `C`. -/
def HasFiniteProjectiveDim (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (S : DerivedCategory.Bounded C) : Prop :=
  ∃ (P : CochainComplex C ℤ) (a b : ℤ), (∀ n : ℤ, Projective (P.X n)) ∧
    (∀ n : ℤ, n < a → IsZero (P.X n)) ∧ (∀ n : ℤ, b < n → IsZero (P.X n)) ∧
    Nonempty (DerivedCategory.Bounded.ι.obj S ≅ (DerivedCategory.Q (C := C)).obj P)

/-- Group homomorphism `TauCeti.BraidGroup (m + 1) →* TauCeti.AutoequivalenceClass D` induced by
autoequivalences `T : Fin m → (D ≌ D)` satisfying distant commutation and Artin braid
relations. -/
noncomputable def braidGroupActionOfEquivalences {D : Type u} [Category.{v} D] {m : ℕ}
    (T : Fin m → (D ≌ D))
    (hcomm : ∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
      Nonempty (((T i).trans (T j)).functor ≅ ((T j).trans (T i)).functor))
    (hbraid : ∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      Nonempty (((T i).trans ((T j).trans (T i))).functor ≅
        ((T j).trans ((T i).trans (T j))).functor)) :
    TauCeti.BraidGroup (m + 1) →* TauCeti.AutoequivalenceClass D :=
  TauCeti.BraidGroup.lift (n := m + 1) (fun i ↦ (T i).toAutoequivalenceClass)
    (fun {i j} hij ↦ by
      have h :=
        (_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_eq_iff _ _).mpr (hcomm hij)
      simpa [_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_trans] using h.symm)
    (fun {i j} hij ↦ by
      have h :=
        (_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_eq_iff _ _).mpr (hbraid hij)
      simpa [_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_trans, mul_assoc] using h)

/-- **Seidel–Thomas Spherical Twist Braid Group Action** (P. Seidel and R. P. Thomas (2001),
*Braid group actions on derived categories of coherent sheaves*, Duke Math. J. **108**(1), 37–108,
Propositions 2.10 and 2.12 and Theorems 2.17–2.18): an $A_m$-configuration of $d$-spherical
objects ($d \ge 1$) of finite projective dimension with non-degenerate $d$-dimensional Serre
pairings in $D^b(\mathrm{mod}\text{-}A)$ yields $k$-linear triangulated autoequivalences $T_i$
satisfying distant commutation, Artin braid relations, faithfulness of the induced $B_{m+1}$-action
for $d \ge 2$, self-shift $T_i(S_i) \cong S_i[1 - d]$, orthogonal fixation, and $1$-dimensional
evaluation triangles. -/
@[eval_problem]
theorem seidel_thomas_sphericalTwist_braidAction
    (k : Type u_k) [Field k]
    (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A] [IsNoetherianRing A]
    [hD : HasDerivedCategory.{w} (FGModuleCat.{v} A)] (d : ℤ) (hd : 1 ≤ d)
    {m : ℕ} (S : Fin m → DerivedCategory.Bounded (FGModuleCat.{v} A))
    (hAm : IsAmConfiguration k d S)
    (hProj : ∀ i : Fin m, HasFiniteProjectiveDim (FGModuleCat.{v} A) (S i))
    (hSerre : ∀ i : Fin m, HasNonDegenerateSerrePairingAt k d (S i)) :
    let _ := hD; let D := @DerivedCategory.Bounded (FGModuleCat.{v} A) _ _ hD
    ∃ (T : Fin m → LinearTriangulatedEquivalence k D D)
      (hcomm : ∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
        Nonempty (((T i).eqv.trans (T j).eqv).functor ≅ ((T j).eqv.trans (T i).eqv).functor))
      (hbraid : ∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        Nonempty (((T i).eqv.trans ((T j).eqv.trans (T i).eqv)).functor ≅
          ((T j).eqv.trans ((T i).eqv.trans (T j).eqv)).functor)),
      (2 ≤ d → Function.Injective
        (braidGroupActionOfEquivalences (fun i ↦ (T i).eqv) hcomm hbraid)) ∧
      (∀ i : Fin m, Nonempty ((T i).eqv.functor.obj (S i) ≅ (S i)⟦1 - d⟧)) ∧
      (∀ (i : Fin m) (E : D), (∀ r : ℤ, Subsingleton (S i ⟶ E⟦r⟧)) →
        Nonempty ((T i).eqv.functor.obj E ≅ E)) ∧
      (∀ (i : Fin m) (E : D) (r₀ : ℤ), Module.finrank k (S i ⟶ E⟦r₀⟧) = 1 →
        (∀ r : ℤ, r ≠ r₀ → Subsingleton (S i ⟶ E⟦r⟧)) → ∀ u : (S i)⟦-r₀⟧ ⟶ E, u ≠ 0 →
        ∃ (v : E ⟶ (T i).eqv.functor.obj E)
          (w : (T i).eqv.functor.obj E ⟶ ((S i)⟦-r₀⟧)⟦(1 : ℤ)⟧),
          Pretriangulated.Triangle.mk u v w ∈ distTriang D) := by
  sorry

end LeanEval.CategoryTheory.SeidelThomasSphericalTwist
