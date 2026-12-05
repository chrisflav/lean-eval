import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.Aut
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import TauCeti.RingTheory.MvPolynomial.Rescale
import EvalTools.Markers

/-!
# Crepant Toric Orbifold Equivalence for Matrix Factorizations

This file states the Baranovsky–Pecharich / Kawamata / Orlov / Ionov crepant toric orbifold
Landau–Ginzburg equivalence: for a faithful diagonal action `χ : G →* (Fin n → ℂˣ)` of a finite
abelian group `G` inside `SL_n(ℂ)`, a projective crepant toric fan `F : CrepantToricFan χ`
resolving `ℂ^n // G`, and a `G`-invariant polynomial `f ∈ ℂ[x₁, …, xₙ]` with `f(0) = 0` and an
isolated critical point at `0`, if the chart pullback `F.chartPullback α₀ f` has an isolated
critical point at `0` on chart `α₀` and all other charts `α ≠ α₀` have no critical points, then
the Karoubi envelopes of the homotopy category of matrix factorizations of `F.chartPullback α₀ f`
and the homotopy category of `G`-equivariant matrix factorizations of `f` are equivalent:
`Karoubi (HMF(ℂ[x₁, …, xₙ], π_{α₀}^*(f))) ≌ Karoubi (HMF^G(ℂ[x₁, …, xₙ], f))`.

## References

* Y. Kawamata, *Log Crepant Birational Maps and Derived Categories*, J. Math. Sci. Univ. Tokyo
  **12** (2005), 211–231.
* V. Baranovsky and J. Pecharich, *On equivalences of derived and singular categories*, Cent. Eur.
  J. Math. **8** (2010), 1–14, doi:10.2478/s11533-009-0063-y.
* D. Orlov, *Formal completions and idempotent completions of triangulated categories of
  singularities*, Adv. Math. **226** (2011), 206–217, doi:10.1016/j.aim.2010.06.016.
* D. Orlov, *Matrix factorizations for nonaffine LG-models*, Math. Ann. **353** (2012), 95–108,
  doi:10.1007/s00208-011-0676-x.
* A. Ionov, *McKay correspondence and orbifold equivalence*, J. Pure Appl. Algebra **227** (2023),
  107297, doi:10.1016/j.jpaa.2022.107297.
-/

namespace LeanEval.RingTheory.CrepantToricOrbifoldEquivalence

open CategoryTheory CategoryTheory.Idempotents TauCeti.MatrixFactorization
open TauCeti (MatrixFactorization MorphismIdeal)

universe u v

/-! ### Equivariant Matrix Factorizations and Homotopy Category -/

section EquivariantCategory

variable {S : Type u} [CommRing S] {G : Type v} [Group G]

/-- A **semilinear `G`-equivariant matrix factorization** of `w : S` with respect to
`ρ : G →* S ≃+* S`: a finite-projective matrix factorization `base : MatrixFactorization S w`
equipped with `ρ`-semilinear additive `G`-actions on `X₀` and `X₁` commuting with `d₀` and `d₁`. -/
structure EquivariantMatrixFactorization (ρ : G →* S ≃+* S) (w : S) where
  /-- Underlying finite-projective matrix factorization of `w` over `S`. -/
  base : MatrixFactorization S w
  /-- Additive action of `g : G` on `X₀`. -/
  act₀ (g : G) : base.obj.X₀ →+ base.obj.X₀
  /-- Additive action of `g : G` on `X₁`. -/
  act₁ (g : G) : base.obj.X₁ →+ base.obj.X₁
  /-- Semilinearity of `act₀` over `ρ`. -/
  act₀_smul (g : G) (r : S) (x : base.obj.X₀) : act₀ g (r • x) = ρ g r • act₀ g x
  /-- Semilinearity of `act₁` over `ρ`. -/
  act₁_smul (g : G) (r : S) (y : base.obj.X₁) : act₁ g (r • y) = ρ g r • act₁ g y
  /-- Identity action on `X₀`. -/
  act₀_one (x : base.obj.X₀) : act₀ 1 x = x
  /-- Multiplicativity of `act₀`. -/
  act₀_mul (g h : G) (x : base.obj.X₀) : act₀ (g * h) x = act₀ g (act₀ h x)
  /-- Identity action on `X₁`. -/
  act₁_one (y : base.obj.X₁) : act₁ 1 y = y
  /-- Multiplicativity of `act₁`. -/
  act₁_mul (g h : G) (y : base.obj.X₁) : act₁ (g * h) y = act₁ g (act₁ h y)
  /-- Equivariance of `d₀`. -/
  d₀_act₀ (g : G) (x : base.obj.X₀) :
    base.obj.d₀.hom.hom (act₀ g x) = act₁ g (base.obj.d₀.hom.hom x)
  /-- Equivariance of `d₁`. -/
  d₁_act₁ (g : G) (y : base.obj.X₁) :
    base.obj.d₁.hom.hom (act₁ g y) = act₀ g (base.obj.d₁.hom.hom y)

namespace EquivariantMatrixFactorization

variable {ρ : G →* S ≃+* S} {w : S}

/-- Morphism of `G`-equivariant matrix factorizations commuting with `act₀` and `act₁`. -/
@[ext]
structure Hom (X Y : EquivariantMatrixFactorization ρ w) where
  /-- Underlying morphism of matrix factorizations. -/
  base : X.base ⟶ Y.base
  /-- Equivariance of `f₀`. -/
  comm_act₀ (g : G) (x : X.base.obj.X₀) :
    base.hom.f₀.hom.hom (X.act₀ g x) = Y.act₀ g (base.hom.f₀.hom.hom x)
  /-- Equivariance of `f₁`. -/
  comm_act₁ (g : G) (y : X.base.obj.X₁) :
    base.hom.f₁.hom.hom (X.act₁ g y) = Y.act₁ g (base.hom.f₁.hom.hom y)

/-- Category structure on `EquivariantMatrixFactorization ρ w`. -/
instance instCategory : Category (EquivariantMatrixFactorization ρ w) where
  Hom := Hom
  id X := ⟨𝟙 X.base, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  comp {X Y Z} f f' :=
    { base := f.base ≫ f'.base
      comm_act₀ := fun g x ↦ by
        simpa [ModuleCat.hom_comp] using (congrArg f'.base.hom.f₀.hom.hom (f.comm_act₀ g x)).trans
          (f'.comm_act₀ g (f.base.hom.f₀.hom.hom x))
      comm_act₁ := fun g y ↦ by
        simpa [ModuleCat.hom_comp] using (congrArg f'.base.hom.f₁.hom.hom (f.comm_act₁ g y)).trans
          (f'.comm_act₁ g (f.base.hom.f₁.hom.hom y)) }

/-- Zero morphism in `EquivariantMatrixFactorization ρ w`. -/
instance instZeroHom (X Y : EquivariantMatrixFactorization ρ w) : Zero (X ⟶ Y) where
  zero := ⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Addition of morphisms in `EquivariantMatrixFactorization ρ w`. -/
instance instAddHom (X Y : EquivariantMatrixFactorization ρ w) : Add (X ⟶ Y) where
  add f f' := ⟨f.base + f'.base, fun g x ↦ by simp [f.comm_act₀, f'.comm_act₀],
    fun g y ↦ by simp [f.comm_act₁, f'.comm_act₁]⟩

/-- Negation of morphisms in `EquivariantMatrixFactorization ρ w`. -/
instance instNegHom (X Y : EquivariantMatrixFactorization ρ w) : Neg (X ⟶ Y) where
  neg f := ⟨-f.base, fun g x ↦ by simp [f.comm_act₀], fun g y ↦ by simp [f.comm_act₁]⟩

/-- Subtraction of morphisms in `EquivariantMatrixFactorization ρ w`. -/
instance instSubHom (X Y : EquivariantMatrixFactorization ρ w) : Sub (X ⟶ Y) where
  sub f f' := ⟨f.base - f'.base, fun g x ↦ by simp [f.comm_act₀, f'.comm_act₀],
    fun g y ↦ by simp [f.comm_act₁, f'.comm_act₁]⟩

/-- Additive group structure on hom-sets of `EquivariantMatrixFactorization ρ w`. -/
instance instAddCommGroupHom (X Y : EquivariantMatrixFactorization ρ w) :
    AddCommGroup (X ⟶ Y) where
  add_assoc _ _ _ := Hom.ext (add_assoc ..)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  add_comm _ _ := Hom.ext (add_comm ..)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `EquivariantMatrixFactorization ρ w` is preadditive. -/
instance instPreadditive : Preadditive (EquivariantMatrixFactorization ρ w) where
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add ..)

end EquivariantMatrixFactorization

/-- Two-sided morphism ideal of `G`-equivariantly null-homotopic morphisms in
`EquivariantMatrixFactorization ρ w`. -/
def equivariantNullHomotopic (ρ : G →* S ≃+* S) (w : S) :
    MorphismIdeal (EquivariantMatrixFactorization ρ w) where
  hom X Y :=
    { carrier := {f |
        ∃ (h₀ : X.base.obj.X₀ →ₗ[S] Y.base.obj.X₁) (h₁ : X.base.obj.X₁ →ₗ[S] Y.base.obj.X₀),
          (∀ g x, h₀ (X.act₀ g x) = Y.act₁ g (h₀ x)) ∧
          (∀ g y, h₁ (X.act₁ g y) = Y.act₀ g (h₁ y)) ∧
          f.base.hom.f₀.hom.hom =
            Y.base.obj.d₁.hom.hom.comp h₀ + h₁.comp X.base.obj.d₀.hom.hom ∧
          f.base.hom.f₁.hom.hom =
            Y.base.obj.d₀.hom.hom.comp h₁ + h₀.comp X.base.obj.d₁.hom.hom}
      zero_mem' := ⟨0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        by change (0 : X.base.obj.X₀.obj ⟶ Y.base.obj.X₀.obj).hom = _; simp,
        by change (0 : X.base.obj.X₁.obj ⟶ Y.base.obj.X₁.obj).hom = _; simp⟩
      add_mem' := by
        rintro f f' ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩ ⟨h₀', h₁', hh₀', hh₁', hf₀', hf₁'⟩
        refine ⟨h₀ + h₀', h₁ + h₁', fun g x ↦ by simp [hh₀ g x, hh₀' g x],
          fun g y ↦ by simp [hh₁ g y, hh₁' g y], ?_, ?_⟩
        · change (f.base.hom.f₀.hom + f'.base.hom.f₀.hom).hom = _
          rw [ModuleCat.hom_add, hf₀, hf₀', LinearMap.comp_add, LinearMap.add_comp,
            add_add_add_comm]
        · change (f.base.hom.f₁.hom + f'.base.hom.f₁.hom).hom = _
          rw [ModuleCat.hom_add, hf₁, hf₁', LinearMap.comp_add, LinearMap.add_comp,
            add_add_add_comm]
      neg_mem' := by
        rintro f ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩
        refine ⟨-h₀, -h₁, fun g x ↦ by simp [hh₀ g x], fun g y ↦ by simp [hh₁ g y], ?_, ?_⟩
        · change (-f.base.hom.f₀.hom).hom = _
          rw [ModuleCat.hom_neg, hf₀, LinearMap.comp_neg, LinearMap.neg_comp, neg_add]
        · change (-f.base.hom.f₁.hom).hom = _
          rw [ModuleCat.hom_neg, hf₁, LinearMap.comp_neg, LinearMap.neg_comp, neg_add] }
  comp_mem_left := by
    rintro X Y Z k f ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩
    refine ⟨h₀.comp k.base.hom.f₀.hom.hom, h₁.comp k.base.hom.f₁.hom.hom,
      fun g x ↦ by rw [LinearMap.comp_apply, k.comm_act₀, hh₀, LinearMap.comp_apply],
      fun g y ↦ by rw [LinearMap.comp_apply, k.comm_act₁, hh₁, LinearMap.comp_apply], ?_, ?_⟩
    · have hc : k.base.hom.f₁.hom.hom.comp X.base.obj.d₀.hom.hom =
          Y.base.obj.d₀.hom.hom.comp k.base.hom.f₀.hom.hom :=
        LinearMap.ext fun x ↦ (comm₀_apply k.base x).symm
      change (k.base.hom.f₀.hom ≫ f.base.hom.f₀.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₀, LinearMap.add_comp, LinearMap.comp_assoc, hc]
    · have hc : k.base.hom.f₀.hom.hom.comp X.base.obj.d₁.hom.hom =
          Y.base.obj.d₁.hom.hom.comp k.base.hom.f₁.hom.hom :=
        LinearMap.ext fun y ↦ (comm₁_apply k.base y).symm
      change (k.base.hom.f₁.hom ≫ f.base.hom.f₁.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₁, LinearMap.add_comp, LinearMap.comp_assoc, hc]
  comp_mem_right := by
    rintro X Y Z f k ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩
    refine ⟨k.base.hom.f₁.hom.hom.comp h₀, k.base.hom.f₀.hom.hom.comp h₁,
      fun g x ↦ by rw [LinearMap.comp_apply, hh₀, k.comm_act₁, LinearMap.comp_apply],
      fun g y ↦ by rw [LinearMap.comp_apply, hh₁, k.comm_act₀, LinearMap.comp_apply], ?_, ?_⟩
    · have hc : k.base.hom.f₀.hom.hom.comp Y.base.obj.d₁.hom.hom =
          Z.base.obj.d₁.hom.hom.comp k.base.hom.f₁.hom.hom :=
        LinearMap.ext fun y ↦ (comm₁_apply k.base y).symm
      change (f.base.hom.f₀.hom ≫ k.base.hom.f₀.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₀, LinearMap.comp_add, ← LinearMap.comp_assoc, hc]
    · have hc : k.base.hom.f₁.hom.hom.comp Y.base.obj.d₀.hom.hom =
          Z.base.obj.d₀.hom.hom.comp k.base.hom.f₀.hom.hom :=
        LinearMap.ext fun x ↦ (comm₀_apply k.base x).symm
      change (f.base.hom.f₁.hom ≫ k.base.hom.f₁.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₁, LinearMap.comp_add, ← LinearMap.comp_assoc, hc]

/-- The **equivariant homotopy category** `HMF^G(S, w)` of `G`-equivariant matrix factorizations. -/
abbrev EquivariantMatrixFactorization.HomotopyCategory (ρ : G →* S ≃+* S) (w : S) : Type _ :=
  (equivariantNullHomotopic ρ w).Quotient

end EquivariantCategory

section DiagonalRescaleAction

/-- **Diagonal rescaling action** on `MvPolynomial (Fin n) ℂ` induced by `χ : G →* (Fin n → ℂˣ)`. -/
noncomputable def diagRescaleAction {n : ℕ} {G : Type u} [Group G] (χ : G →* (Fin n → ℂˣ)) :
    G →* MvPolynomial (Fin n) ℂ ≃+* MvPolynomial (Fin n) ℂ where
  toFun g := (MvPolynomial.rescaleEquiv (R := ℂ) (χ g)).toRingEquiv
  map_one' := RingEquiv.ext fun p ↦ by
    change MvPolynomial.rescale (fun i ↦ ((χ 1 i : ℂˣ) : ℂ)) p = p
    have h1 : (fun i : Fin n ↦ ((χ 1 i : ℂˣ) : ℂ)) = 1 := by
      funext i; simp
    rw [h1, MvPolynomial.rescale_one, AlgHom.id_apply]
  map_mul' g h := RingEquiv.ext fun p ↦ by
    change MvPolynomial.rescale (fun i ↦ ((χ (g * h) i : ℂˣ) : ℂ)) p =
      MvPolynomial.rescale (fun i ↦ ((χ g i : ℂˣ) : ℂ))
        (MvPolynomial.rescale (fun i ↦ ((χ h i : ℂˣ) : ℂ)) p)
    rw [MvPolynomial.rescale_rescale]
    have hm : (fun i : Fin n ↦ ((χ (g * h) i : ℂˣ) : ℂ)) =
        (fun i ↦ ((χ h i : ℂˣ) : ℂ)) * (fun i ↦ ((χ g i : ℂˣ) : ℂ)) := by
      funext i; simp [mul_comm]
    rw [hm]

end DiagonalRescaleAction

/-! ### Toric Crepant Resolutions and Canonical Chart Pullbacks -/

section CrepantToricFan

variable {n : ℕ} {G : Type u} [Group G]

/-- Lattice `M = (ℤ^n)^G` of `G`-invariant Laurent monomial exponents for
`χ : G →* (Fin n → ℂˣ)`. -/
def invMonomialLattice (χ : G →* (Fin n → ℂˣ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {m | ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) ^ (m i) = 1}
  zero_mem' _ := by simp
  add_mem' {m₁ m₂} h₁ h₂ g := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at h₁ h₂ ⊢
    have hprod : (∏ i : Fin n, (χ g i : ℂ) ^ (m₁ i + m₂ i)) =
        (∏ i : Fin n, (χ g i : ℂ) ^ (m₁ i)) * (∏ i : Fin n, (χ g i : ℂ) ^ (m₂ i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (Units.ne_zero (χ g i)) (m₁ i) (m₂ i)
    rw [hprod, h₁ g, h₂ g, mul_one]
  neg_mem' {m} h g := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h ⊢
    have hprod : (∏ i : Fin n, (χ g i : ℂ) ^ (-m i)) = (∏ i : Fin n, (χ g i : ℂ) ^ (m i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ zpow_neg (χ g i : ℂ) (m i)
    rw [hprod, h g, inv_one]

/-- Dual ray lattice `N = Hom_ℤ(M, ℤ) ⊂ ℚ^n` for `χ : G →* (Fin n → ℂˣ)`. -/
def dualRayLattice (χ : G →* (Fin n → ℂˣ)) : AddSubgroup (Fin n → ℚ) where
  carrier := {v | ∀ m ∈ invMonomialLattice χ, ∃ z : ℤ, ∑ i : Fin n, (m i : ℚ) * v i = z}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {v₁ v₂} hv₁ hv₂ m hm := by
    obtain ⟨z₁, hz₁⟩ := hv₁ m hm; obtain ⟨z₂, hz₂⟩ := hv₂ m hm
    exact ⟨z₁ + z₂, by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hz₁, hz₂]⟩
  neg_mem' {v} hv m hm := by
    obtain ⟨z, hz⟩ := hv m hm
    exact ⟨-z, by simp [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hz]⟩

/-- A **projective crepant toric fan** resolving `ℂ^n // G` into `numCharts` smooth unimodular cones
with junior rays covering `ℚ_{≥ 0}^n` and a strictly upper-convex support function `supportFun`. -/
structure CrepantToricFan (χ : G →* (Fin n → ℂˣ)) where
  /-- Number of maximal smooth `n`-dimensional toric charts. -/
  numCharts : ℕ
  /-- The `j`-th primitive ray generator of the `α`-th maximal cone. -/
  ray (α : Fin numCharts) (j : Fin n) : Fin n → ℚ
  /-- Nonnegativity of all ray coordinates. -/
  ray_nonneg : ∀ α j i, 0 ≤ ray α j i
  /-- Crepancy condition `∑ i, ray α j i = 1`. -/
  ray_crepant : ∀ α j, ∑ i, ray α j i = 1
  /-- Membership of every ray in `dualRayLattice χ`. -/
  ray_mem_lattice : ∀ α j, ray α j ∈ dualRayLattice χ
  /-- Unimodularity of each maximal cone via a dual `ℤ`-basis in `invMonomialLattice χ`. -/
  unimodular : ∀ α, ∃ B : Matrix (Fin n) (Fin n) ℤ,
    (∀ j, (fun i ↦ B j i) ∈ invMonomialLattice χ) ∧
    ∀ j k, ∑ i, (B j i : ℚ) * ray α k i = if j = k then 1 else 0
  /-- The maximal cones cover the nonnegative orthant `ℚ_{≥ 0}^n`. -/
  support_eq_orthant : ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) →
    ∃ α, ∃ c : Fin n → ℚ, (∀ j, 0 ≤ c j) ∧ ∀ i, w i = ∑ j, c j * ray α j i
  /-- Linear pieces of a strictly upper-convex piecewise-linear support function. -/
  supportFun : Fin numCharts → (Fin n → ℚ)
  /-- Upper-convexity inequality across cones. -/
  supportFun_le : ∀ α β j, ∑ i, supportFun α i * ray α j i ≤ ∑ i, supportFun β i * ray α j i
  /-- Strict convexity: equality holds on `ray α j` iff `ray α j` is also a ray of cone `β`. -/
  supportFun_eq_iff : ∀ α β j,
    (∑ i, supportFun α i * ray α j i = ∑ i, supportFun β i * ray α j i) ↔
      ∃ k, ray β k = ray α j

/-- **Canonical toric chart pullback** `π_α^*(f)` to the `α`-th smooth chart of `F`. -/
noncomputable def CrepantToricFan.chartPullback {χ : G →* (Fin n → ℂˣ)} (F : CrepantToricFan χ)
    (α : Fin F.numCharts) (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ m ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j ↦ (∑ i, (m i : ℚ) * F.ray α j i).num.toNat)
      (f.coeff m)

end CrepantToricFan

/-! ### Crepant Toric Orbifold Landau–Ginzburg Equivalence -/

/-- **Baranovsky–Pecharich / Kawamata / Orlov / Ionov Crepant Toric Orbifold Equivalence**:
for a faithful diagonal `SL_n(ℂ)` action `χ` of a finite abelian group `G`, a projective crepant
toric fan `F : CrepantToricFan χ`, and a `G`-invariant polynomial `f` with `f(0) = 0` and isolated
critical point at `0`, if `F.chartPullback α₀ f` has an isolated critical point at `0` on chart
`α₀` and all other charts `α ≠ α₀` have no critical points, then `Karoubi (HMF)` of
`F.chartPullback α₀ f` is equivalent to `Karoubi (HMF^G)` of `f`. -/
@[eval_problem]
theorem baranovskyPecharich_ionov_crepant_orbifold_equivalence
    {n : ℕ} {G : Type u} [CommGroup G] [Fintype G]
    (χ : G →* (Fin n → ℂˣ)) (hχ_inj : Function.Injective χ)
    (hχ_sl : ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) = 1)
    (F : CrepantToricFan χ)
    (f : MvPolynomial (Fin n) ℂ)
    (hf_inv : ∀ g : G, MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) f = f)
    (hf_zero : MvPolynomial.eval 0 f = 0)
    (hf_iso : ∀ x : Fin n → ℂ,
      (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i f) = 0) ↔ x = 0)
    (α₀ : Fin F.numCharts)
    (hα₀_iso : ∀ x : Fin n → ℂ,
      (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i (F.chartPullback α₀ f)) = 0) ↔ x = 0)
    (hother_smooth : ∀ α : Fin F.numCharts, α ≠ α₀ →
      ∀ x : Fin n → ℂ,
        ∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i (F.chartPullback α f)) ≠ 0) :
    Nonempty (CategoryTheory.Equivalence
      (CategoryTheory.Idempotents.Karoubi
        (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin n) ℂ)
          (w := F.chartPullback α₀ f)))
      (CategoryTheory.Idempotents.Karoubi
        (EquivariantMatrixFactorization.HomotopyCategory (diagRescaleAction χ) f))) := by
  sorry

end LeanEval.RingTheory.CrepantToricOrbifoldEquivalence
