import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Noetherian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.GroupTheory.Perm.Coxeter
import EvalTools.Markers

namespace LeanEval.CategoryTheory.DeligneExteriorPowerTannakian

/-!
# Deligne's Exterior-Power Tannakian Reconstruction Theorem

Over a field `k`, a *pre-Tannakian category* (or *symmetric tensor category*) is an abelian,
`k`-linear, symmetric rigid monoidal category `C` with `k`-bilinear tensor product such that
`algebraMap k (End (𝟙_ C))` is bijective (`End (𝟙_ C) ≅ k`) and every object of `C` has finite
length (`IsArtinianObject` and `IsNoetherianObject`).

In characteristic zero, the symmetric group `S_N` acts on the iterated tensor power
`TauCeti.tensorPow X N` via the type-`A_{N-1}` Coxeter presentation `TauCeti.permCoxeterSystem N`
and the adjacent braiding swaps on `C`. The `N`-th categorical exterior power
`exteriorPowerObj k X N` is the categorical image of the normalized alternating idempotent
projector `(N!)⁻¹ ∑_{σ ∈ S_N} sgn(σ) σ_{X, N}`.

Deligne's exterior-power Tannakian reconstruction theorem (P. Deligne, *Catégories tannakiennes*,
The Grothendieck Festschrift, Vol. II, Progr. Math. 87, Birkhäuser (1990), Theorem 7.1 &
Theorem 1.12, pp. 111–195; P. Deligne and J. S. Milne, *Tannakian Categories*, LNM 900, Springer
(1982), Theorem 2.11 & Proposition 2.20(b), pp. 101–228; see also P. Deligne, *Catégories
tensorielles*, Mosc. Math. J. **2** (2002), no. 2, Theorem 0.6, pp. 227–248) asserts that if `k` is
algebraically closed of characteristic zero and `X : C` satisfies `Λ^N X = 0` for some `N : ℕ`,
then `X` lies in the essential image of a full, faithful, exact, `k`-linear braided strong monoidal
functor `Φ : TauCeti.FGComoduleCat k H ⥤ C` for a finitely generated commutative Hopf `k`-algebra
`H`.
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.BraidedCategory _root_.CategoryTheory.SymmetricCategory
open TauCeti

universe u v w

/-- A *pre-Tannakian category* (or *symmetric tensor category*) over a field `k` is an abelian,
`k`-linear, symmetric rigid monoidal category `C` with `k`-bilinear tensor product such that
`algebraMap k (End (𝟙_ C))` is bijective and every object has finite length (`IsArtinianObject`
and `IsNoetherianObject`). -/
class IsPreTannakian (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
    [RigidCategory C] : Prop where
  /-- The canonical `k`-algebra map `k →+* End (𝟙_ C)` is bijective. -/
  bijective_algebraMap_end_unit : Function.Bijective (algebraMap k (End (𝟙_ C)))
  /-- Every object of `C` is Artinian. -/
  isArtinian : ∀ X : C, IsArtinianObject X
  /-- Every object of `C` is Noetherian. -/
  isNoetherian : ∀ X : C, IsNoetherianObject X

attribute [instance] IsPreTannakian.isArtinian IsPreTannakian.isNoetherian

section SymmetricAction

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Adjacent braided swap morphism on `TauCeti.tensorPow X n` swapping tensor factors `i` and
`i + 1`. -/
def adjBraidingSwapHom (X : C) : ∀ (n : ℕ), Fin (n - 1) → (tensorPow X n ⟶ tensorPow X n)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i =>
    Fin.cases
      ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫ (α_ X X (tensorPow X m)).hom)
      (fun j ↦ X ◁ adjBraidingSwapHom X (m + 1) j) i

/-- Adjacent braided swap on `TauCeti.tensorPow X n` bundled in `End (tensorPow X n)`. -/
def adjBraidingSwap (X : C) (n : ℕ) (i : Fin (n - 1)) : End (tensorPow X n) :=
  End.of (adjBraidingSwapHom X n i)

/-- Every adjacent braided swap on `TauCeti.tensorPow X n` is an involution. -/
theorem adjBraidingSwapHom_sq (X : C) : ∀ (n : ℕ) (i : Fin (n - 1)),
    adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n i = 𝟙 (tensorPow X n)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i =>
    Fin.cases
      (by
        change ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
            (α_ X X (tensorPow X m)).hom) ≫
          ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
            (α_ X X (tensorPow X m)).hom) = 𝟙 _
        simp [← comp_whiskerRight_assoc, SymmetricCategory.symmetry X X])
      (fun j ↦ by
        change (X ◁ adjBraidingSwapHom X (m + 1) j) ≫ (X ◁ adjBraidingSwapHom X (m + 1) j) = 𝟙 _
        rw [← MonoidalCategory.whiskerLeft_comp, adjBraidingSwapHom_sq X (m + 1) j,
          MonoidalCategory.whiskerLeft_id]) i

/-- Base Yang–Baxter braid relation for the first two adjacent swaps on `tensorPow X (m + 3)`. -/
theorem adjBraidingSwapHom_yb (X : C) (m : ℕ) :
    let s₀ : Fin (m + 2) := 0
    let s₁ : Fin (m + 2) := Fin.succ (0 : Fin (m + 1))
    adjBraidingSwapHom X (m + 3) s₀ ≫ adjBraidingSwapHom X (m + 3) s₁ ≫
        adjBraidingSwapHom X (m + 3) s₀ =
      adjBraidingSwapHom X (m + 3) s₁ ≫ adjBraidingSwapHom X (m + 3) s₀ ≫
        adjBraidingSwapHom X (m + 3) s₁ := by
  intro s₀ s₁
  change ((α_ X X (tensorPow X (m + 1))).inv ≫ (β_ X X).hom ▷ tensorPow X (m + 1) ≫
      (α_ X X (tensorPow X (m + 1))).hom) ≫
    (X ◁ ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
      (α_ X X (tensorPow X m)).hom)) ≫
    ((α_ X X (tensorPow X (m + 1))).inv ≫ (β_ X X).hom ▷ tensorPow X (m + 1) ≫
      (α_ X X (tensorPow X (m + 1))).hom) =
    (X ◁ ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
      (α_ X X (tensorPow X m)).hom)) ≫
    ((α_ X X (tensorPow X (m + 1))).inv ≫ (β_ X X).hom ▷ tensorPow X (m + 1) ≫
      (α_ X X (tensorPow X (m + 1))).hom) ≫
    (X ◁ ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
      (α_ X X (tensorPow X m)).hom))
  calc
    _ = 𝟙 _ ⊗≫ (((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
          (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ tensorPow X m) ⊗≫ 𝟙 _ := by
          simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
          X ◁ (β_ X X).hom) ▷ tensorPow X m) ⊗≫ 𝟙 _ := by rw [yang_baxter X X X]
    _ = _ := by simp only [comp_whiskerRight]; monoidal

/-- Adjacent swaps at indices `i` and `j` with `i + 2 ≤ j` commute. -/
theorem adjBraidingSwapHom_comm_lt (X : C) : ∀ {n : ℕ} {i j : Fin (n - 1)},
    (i : ℕ) + 2 ≤ j →
      adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j =
        adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | m + 2, i, j, h => by
    revert h
    refine Fin.cases (Fin.cases (fun h ↦ by change 0 + 2 ≤ 0 at h; omega) (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases (fun h ↦ by change (i' : ℕ) + 1 + 2 ≤ 0 at h; omega) (fun j' h ↦ ?_) j) i
    · cases m with
      | zero => exact j'.elim0
      | succ m' =>
        refine Fin.cases (fun h ↦ by change 0 + 2 ≤ 1 at h; omega) (fun j'' _ ↦ ?_) j'
        change ((α_ X X (X ⊗ tensorPow X m')).inv ≫ (β_ X X).hom ▷ (X ⊗ tensorPow X m') ≫
            (α_ X X (X ⊗ tensorPow X m')).hom) ≫
          (X ◁ (X ◁ adjBraidingSwapHom X (m' + 1) j'')) =
          (X ◁ (X ◁ adjBraidingSwapHom X (m' + 1) j'')) ≫
          ((α_ X X (X ⊗ tensorPow X m')).inv ≫ (β_ X X).hom ▷ (X ⊗ tensorPow X m') ≫
            (α_ X X (X ⊗ tensorPow X m')).hom)
        simp only [Category.assoc]
        rw [← associator_naturality_right, ← whisker_exchange_assoc,
          associator_inv_naturality_right_assoc]
    · change (i' : ℕ) + 1 + 2 ≤ (j' : ℕ) + 1 at h
      change (X ◁ adjBraidingSwapHom X (m + 1) i') ≫ (X ◁ adjBraidingSwapHom X (m + 1) j') =
        (X ◁ adjBraidingSwapHom X (m + 1) j') ≫ (X ◁ adjBraidingSwapHom X (m + 1) i')
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (X ◁ ·) (adjBraidingSwapHom_comm_lt X (by omega))

/-- Far-apart adjacent braided swaps commute (`|i - j| ≥ 2`). -/
theorem adjBraidingSwapHom_comm (X : C) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j =
      adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i :=
  h.elim (adjBraidingSwapHom_comm_lt X) fun hji ↦ (adjBraidingSwapHom_comm_lt X hji).symm

/-- Adjacent swaps at indices `i` and `i + 1` satisfy the braid relation. -/
theorem adjBraidingSwapHom_braid_lt (X : C) : ∀ {n : ℕ} {i j : Fin (n - 1)},
    (i : ℕ) + 1 = j →
      adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i =
        adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | m + 2, i, j, h => by
    revert h
    refine Fin.cases (Fin.cases (fun h ↦ by change 0 + 1 = 0 at h; omega) (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases (fun h ↦ by change (i' : ℕ) + 1 + 1 = 0 at h; omega) (fun j' h ↦ ?_) j) i
    · cases m with
      | zero => exact j'.elim0
      | succ m' =>
        refine Fin.cases (fun _ ↦ adjBraidingSwapHom_yb X m') (fun j'' h ↦ ?_) j'
        change 0 + 1 = (j'' : ℕ) + 2 at h
        omega
    · change (i' : ℕ) + 1 + 1 = (j' : ℕ) + 1 at h
      change (X ◁ adjBraidingSwapHom X (m + 1) i') ≫ (X ◁ adjBraidingSwapHom X (m + 1) j') ≫
          (X ◁ adjBraidingSwapHom X (m + 1) i') =
        (X ◁ adjBraidingSwapHom X (m + 1) j') ≫ (X ◁ adjBraidingSwapHom X (m + 1) i') ≫
          (X ◁ adjBraidingSwapHom X (m + 1) j')
      simp only [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (X ◁ ·) (adjBraidingSwapHom_braid_lt X (by omega))

/-- Neighboring adjacent braided swaps satisfy the Yang–Baxter braid relation (`|i - j| = 1`). -/
theorem adjBraidingSwapHom_braid (X : C) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i =
      adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j :=
  h.elim (adjBraidingSwapHom_braid_lt X) fun hji ↦ (adjBraidingSwapHom_braid_lt X hji).symm

/-- Adjacent braided swaps satisfy all Coxeter relations of type `A_{n - 1}`. -/
theorem isLiftable_adjBraidingSwap (X : C) (n : ℕ) :
    (CoxeterMatrix.A (n - 1)).IsLiftable (adjBraidingSwap X n) := fun i j ↦ by
  rcases eq_or_ne i j with rfl | hij
  · rw [CoxeterMatrix.diagonal, pow_one]
    exact End.ext (adjBraidingSwapHom_sq X n i)
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [coxeterMatrixA_eq_three hadj]
    apply End.ext
    let si := adjBraidingSwapHom X n i
    let sj := adjBraidingSwapHom X n j
    simp only [pow_succ, pow_zero, one_mul, End.mul_asHom, End.one_asHom, adjBraidingSwap]
    change (sj ≫ si) ≫ (sj ≫ si) ≫ sj ≫ si = 𝟙 (tensorPow X n)
    calc (sj ≫ si) ≫ (sj ≫ si) ≫ sj ≫ si
        = (sj ≫ si ≫ sj) ≫ (si ≫ sj ≫ si) := by simp only [Category.assoc]
      _ = (si ≫ sj ≫ si) ≫ (si ≫ sj ≫ si) := by rw [adjBraidingSwapHom_braid X hadj.symm]
      _ = si ≫ sj ≫ (si ≫ si) ≫ sj ≫ si := by simp only [Category.assoc]
      _ = si ≫ (sj ≫ sj) ≫ si := by
            rw [adjBraidingSwapHom_sq X n i, Category.id_comp, Category.assoc]
      _ = si ≫ si := by rw [adjBraidingSwapHom_sq X n j, Category.id_comp]
      _ = 𝟙 (tensorPow X n) := adjBraidingSwapHom_sq X n i
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [coxeterMatrixA_eq_two h2, pow_two]
    apply End.ext
    let si := adjBraidingSwapHom X n i
    let sj := adjBraidingSwapHom X n j
    simp only [End.mul_asHom, End.one_asHom, adjBraidingSwap]
    change (sj ≫ si) ≫ (sj ≫ si) = 𝟙 (tensorPow X n)
    calc (sj ≫ si) ≫ (sj ≫ si)
        = sj ≫ (si ≫ sj) ≫ si := by simp only [Category.assoc]
      _ = sj ≫ (sj ≫ si) ≫ si := by rw [adjBraidingSwapHom_comm X h2]
      _ = (sj ≫ sj) ≫ (si ≫ si) := by simp only [Category.assoc]
      _ = 𝟙 (tensorPow X n) := by
            rw [adjBraidingSwapHom_sq X n j, adjBraidingSwapHom_sq X n i, Category.id_comp]

/-- The symmetric group action `Equiv.Perm (Fin n) →* End (TauCeti.tensorPow X n)` induced by the
adjacent braiding swaps via `TauCeti.permCoxeterSystem n`. -/
noncomputable def tensorPowPermEnd (X : C) (n : ℕ) :
    Equiv.Perm (Fin n) →* End (tensorPow X n) :=
  (permCoxeterSystem n).lift ⟨adjBraidingSwap X n, isLiftable_adjBraidingSwap X n⟩

/-- The permutation endomorphism on `TauCeti.tensorPow X n` attached to `σ : Equiv.Perm (Fin n)`. -/
noncomputable def tensorPowPerm (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    tensorPow X n ⟶ tensorPow X n :=
  (tensorPowPermEnd X n σ).asHom

end SymmetricAction

/-- The normalized alternating projector
`(N! : k)⁻¹ • ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • tensorPowPerm X N σ`
on `TauCeti.tensorPow X N` in a `k`-linear symmetric monoidal category over a characteristic-zero
field `k`. -/
noncomputable def antisymmetrizerLinear (k : Type u) [Field k] [CharZero k]
    {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] (X : C) (N : ℕ) :
    tensorPow X N ⟶ tensorPow X N :=
  ((N.factorial : k)⁻¹) •
    ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • tensorPowPerm X N σ

/-- The `N`-th categorical exterior power `Λ^N X` of an object `X` in a `k`-linear symmetric
monoidal abelian category over a characteristic-zero field `k`, defined as the categorical image
`Limits.image (antisymmetrizerLinear k X N)`. -/
noncomputable def exteriorPowerObj (k : Type u) [Field k] [CharZero k]
    {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] (X : C) (N : ℕ) : C :=
  Limits.image (antisymmetrizerLinear k X N)

/-- **Deligne's Exterior-Power Tannakian Reconstruction Theorem**
(P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift, Vol. II, Progr. Math. 87,
Birkhäuser (1990), Theorem 7.1 & Theorem 1.12, pp. 111–195; P. Deligne and J. S. Milne,
*Tannakian Categories*, LNM 900, Springer (1982), Theorem 2.11 & Proposition 2.20(b), pp. 101–228;
see also P. Deligne, *Catégories tensorielles*, Mosc. Math. J. 2 (2002), no. 2, Theorem 0.6,
pp. 227–248):

Let `k` be an algebraically closed field of characteristic zero, let `C` be a pre-Tannakian
category over `k`, and let `X : C` be an object satisfying `IsZero (exteriorPowerObj k X N)` for
some `N : ℕ`. Then there exist a finitely generated commutative Hopf `k`-algebra `H : Type u`, a
finite-dimensional right `H`-comodule `M : FGComoduleCat k H`, a full, faithful, exact, `k`-linear
braided strong monoidal functor `Φ : FGComoduleCat k H ⥤ C`, and an isomorphism `Φ.obj M ≅ X` in
`C`. -/
@[eval_problem]
theorem deligne_exteriorPower_tannakian_reconstruction
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C] [IsPreTannakian k C]
    (X : C) {N : ℕ} (hN : IsZero (exteriorPowerObj k X N)) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : Algebra.FiniteType k H)
      (M : FGComoduleCat.{u, u, u} k H)
      (Φ : FGComoduleCat.{u, u, u} k H ⥤ C)
      (_ : Φ.Full) (_ : Φ.Faithful) (_ : Φ.Additive) (_ : Φ.Linear k) (_ : Φ.Braided)
      (_ : PreservesFiniteLimits Φ) (_ : PreservesFiniteColimits Φ),
      Nonempty (Φ.obj M ≅ X) := by
  sorry

end LeanEval.CategoryTheory.DeligneExteriorPowerTannakian
