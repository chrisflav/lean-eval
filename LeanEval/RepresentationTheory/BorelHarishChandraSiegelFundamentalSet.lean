import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import EvalTools.Markers

/-!
# Borel–Harish-Chandra Fundamental Theorem of Reduction Theory

For a smooth, geometrically connected, reductive linear algebraic `ℚ`-group
`G = Spec(O(GL_{n, ℚ}) / I) ⊆ GL_{n, ℚ}`, let `G(ℝ)^1 = ⋂_{χ ∈ X^*(G)_ℚ} ker(|χ_ℝ|) ≤ G(ℝ)` be
its unimodular real subgroup and `G(ℤ)^1 = G(ℤ) ∩ G(ℝ)^1` its integral subgroup.

The Borel–Harish-Chandra fundamental theorem of reduction theory asserts that for any Haar measure
`μ₁` on `G(ℝ)^1`, there exist compact subsets `K, ω ⊆ G(ℝ)^1`, a finite family of `ℚ`-cocharacters
`λ₁, …, λ_r : 𝔾_m → G` whose real points land in `G(ℝ)^1`, and a threshold `t > 0` such that the
Siegel set `𝔖 = K · A_t(λ₁, …, λ_r) · ω` covers `G(ℝ)^1` under left translation by `G(ℤ)^1` and
has finite Haar measure `μ₁(𝔖) < ∞`.

## References

* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. (2) **75**
  (1962), 485–535, Theorems 6.5, 7.8, 9.4, and 11.8, doi:10.2307/1970210.
* A. Borel, *Introduction aux groupes arithmétiques*, Publications de l'Institut de Mathématique
  de l'Université de Strasbourg XV, Hermann, Paris (1969), Théorème 13.1 and Corollaire 13.2.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Pure and Applied Mathematics
  **139**, Academic Press, Boston (1994), Theorem 4.15, doi:10.1016/s0079-8169(08)x6121-5.
-/

namespace LeanEval.RepresentationTheory.BorelHarishChandraSiegelFundamentalSet

open CategoryTheory Matrix MeasureTheory WithConv
open scoped LaurentPolynomial Pointwise

/-- Bundled finite-type commutative `ℚ`-Hopf algebra `O(GL_{n, ℚ}) / I` cut out by a Hopf ideal
`I`. -/
noncomputable abbrev generalLinearQuotient (n : ℕ)
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
  TauCeti.FiniteTypeCommHopfAlgCat.quotient
    ⟨TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n,
      (TauCeti.finiteTypeCommHopfAlgProperty_iff _).mpr inferInstance⟩ I

/-- Real Lie subgroup `G(ℝ) ≤ GL(Fin n, ℝ)` of the closed algebraic `ℚ`-group cut out by `I`. -/
noncomputable abbrev realPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I ℝ

/-- Group isomorphism between `ℝ`-points of `O(GL_{n, ℚ}) / I` and `↥(realPointsSubgroup I)`. -/
noncomputable abbrev realPointsMulEquiv {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    WithConv (CommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ) ≃*
      ↥(realPointsSubgroup I) :=
  TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℚ ℝ)

/-- The **unimodular real subgroup** `G(ℝ)^1 = ⋂_{χ ∈ GroupLike ℚ H} ker(|χ_ℝ|) ≤ G(ℝ)` cut out
by unit modulus on all `ℚ`-rational characters of `G = Spec(O(GL_{n, ℚ}) / I)`. -/
noncomputable def unimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup ↥(realPointsSubgroup I) where
  carrier := { g | ∀ χ : GroupLike ℚ (generalLinearQuotient n I).obj,
    |((realPointsMulEquiv I).symm g).ofConv (χ : _)| = 1 }
  mul_mem' {a b} ha hb χ := by
    have hmul : ((realPointsMulEquiv I).symm (a * b)).ofConv (χ : _) =
        ((realPointsMulEquiv I).symm a).ofConv (χ : _) *
          ((realPointsMulEquiv I).symm b).ofConv (χ : _) := by
      rw [map_mul]
      change (toConv ((realPointsMulEquiv I).symm a).ofConv *
        toConv ((realPointsMulEquiv I).symm b).ofConv) (χ : _) = _
      rw [AlgHom.convMul_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]
      simp
    rw [hmul, abs_mul, ha χ, hb χ, mul_one]
  one_mem' χ := by
    have hone : ((realPointsMulEquiv I).symm 1).ofConv (χ : _) = 1 := by
      rw [map_one]
      change (1 : WithConv ((generalLinearQuotient n I).obj →ₐ[ℚ] ℝ)).ofConv (χ : _) = 1
      rw [AlgHom.convOne_apply, χ.isGroupLikeElem_val.counit_eq_one, map_one]
    rw [hone, abs_one]
  inv_mem' {a} ha χ := by
    have hinv : ((realPointsMulEquiv I).symm a⁻¹).ofConv (χ : _) =
        (((realPointsMulEquiv I).symm a).ofConv (χ : _))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      have hmul : ((realPointsMulEquiv I).symm (a * a⁻¹)).ofConv (χ : _) =
          ((realPointsMulEquiv I).symm a).ofConv (χ : _) *
            ((realPointsMulEquiv I).symm a⁻¹).ofConv (χ : _) := by
        rw [map_mul]
        change (toConv ((realPointsMulEquiv I).symm a).ofConv *
          toConv ((realPointsMulEquiv I).symm a⁻¹).ofConv) (χ : _) = _
        rw [AlgHom.convMul_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]
        simp
      rw [← hmul, mul_inv_cancel, map_one]
      change (1 : WithConv ((generalLinearQuotient n I).obj →ₐ[ℚ] ℝ)).ofConv (χ : _) = 1
      rw [AlgHom.convOne_apply, χ.isGroupLikeElem_val.counit_eq_one, map_one]
    rw [hinv, abs_inv, ha χ, inv_one]

/-- Standard `ℤ`-integral subgroup `G(ℝ) ∩ GL_n(ℤ)` inside `↥(realPointsSubgroup I)`. -/
noncomputable def integralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup ↥(realPointsSubgroup I) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range.subgroupOf (realPointsSubgroup I)

/-- The integral subgroup `G(ℤ)^1 = G(ℤ) ∩ G(ℝ)^1` viewed inside `G(ℝ)^1`. -/
noncomputable def unimodularIntegralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup ↥(unimodularRealPointsSubgroup I) :=
  (integralSubgroup I).subgroupOf (unimodularRealPointsSubgroup I)

/-- Evaluation of a `ℚ`-cocharacter `φ : H →ₐc[ℚ] ℚ[T; T⁻¹]` at real units `ℝˣ →* G(ℝ)`. -/
noncomputable def realPointOfCocharacter {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (φ : (generalLinearQuotient n I).obj →ₐc[ℚ] LaurentPolynomial ℚ) :
    ℝˣ →* ↥(realPointsSubgroup I) where
  toFun u :=
    realPointsMulEquiv I
      (toConv (((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm u).ofConv.comp
        φ.toAlgHom))
  map_one' := by
    rw [map_one]
    have h1 : toConv (((1 : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] ℝ)).ofConv).comp φ.toAlgHom) =
        (1 : WithConv ((generalLinearQuotient n I).obj →ₐ[ℚ] ℝ)) := by
      apply WithConv.ext
      ext x
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.convOne_apply]
      change algebraMap ℚ ℝ (Coalgebra.counit (R := ℚ) (φ x)) = _
      rw [CoalgHomClass.counit_comp_apply]
    rw [h1, map_one]
  map_mul' u v := by
    rw [map_mul, ← map_mul (realPointsMulEquiv I)]
    congr 1
    let F := ((CommHopfAlgCat.ofHom φ).mapPointsFunctor.app (CommAlgCat.of ℚ ℝ)).hom
    have hF : ∀ p, F p = toConv (p.ofConv.comp φ.toAlgHom) := fun p ↦
      WithConv.ext (AlgHom.ext fun x ↦ CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ p x)
    let p₁ := (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm u
    let p₂ := (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm v
    exact (hF (p₁ * p₂)).symm.trans ((map_mul F p₁ p₂).trans (congrArg₂ (· * ·) (hF p₁) (hF p₂)))

/-- The **unimodular cocharacter cone** `A_t(lam) ⊆ G(ℝ)^1` generated by a finite family of
`ℚ`-cocharacters landing in `G(ℝ)^1` on `(0, t]^r`. -/
noncomputable def unimodularCocharCone {n r : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (lam : Fin r → ((generalLinearQuotient n I).obj →ₐc[ℚ] LaurentPolynomial ℚ))
    (hlam : ∀ i (u : ℝˣ),
      realPointOfCocharacter I (lam i) u ∈ unimodularRealPointsSubgroup I)
    (t : ℝ) : Set ↥(unimodularRealPointsSubgroup I) :=
  (fun u : Fin r → ℝˣ ↦
    (List.ofFn fun i : Fin r ↦
      (⟨realPointOfCocharacter I (lam i) (u i), hlam i (u i)⟩ :
        ↥(unimodularRealPointsSubgroup I))).prod) ''
    { u : Fin r → ℝˣ | ∀ i : Fin r, 0 < (u i : ℝ) ∧ (u i : ℝ) ≤ t }

/-- **Borel–Harish-Chandra Fundamental Theorem of Reduction Theory (Siegel Fundamental Set on
`G(ℝ)^1`)** (A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*,
Ann. of Math. (2) **75** (1962), 485–535, Theorems 6.5, 7.8, 9.4, and 11.8,
doi:10.2307/1970210; A. Borel, *Introduction aux groupes arithmétiques*, Publications de
l'Institut de Mathématique de l'Université de Strasbourg XV, Hermann, Paris (1969),
Théorème 13.1 and Corollaire 13.2; V. Platonov and A. Rapinchuk, *Algebraic Groups and Number
Theory*, Pure and Applied Mathematics **139**, Academic Press, Boston (1994), Theorem 4.15,
doi:10.1016/s0079-8169(08)x6121-5).

For any smooth, geometrically connected, reductive linear algebraic `ℚ`-group `G = Spec(H)` cut out
in `GL_{n, ℚ}` by `I` and any Haar measure `μ₁` on the unimodular real subgroup `G(ℝ)^1`, there
exist compact subsets `K, ω ⊆ G(ℝ)^1`, a finite family of `ℚ`-cocharacters `lam : Fin r → (H →ₐc[ℚ]
ℚ[T; T⁻¹])` landing in `G(ℝ)^1`, and a threshold `t > 0` such that the Siegel set
`𝔖 = K * unimodularCocharCone I lam hlam t * ω` satisfies `G(ℤ)^1 * 𝔖 = G(ℝ)^1` and `μ₁ 𝔖 < ⊤`. -/
@[eval_problem]
theorem borel_harish_chandra_siegel_fundamental_set {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient n I))
    (μ₁ : Measure ↥(unimodularRealPointsSubgroup I)) [μ₁.IsHaarMeasure] :
    ∃ (r : ℕ)
      (lam : Fin r → ((generalLinearQuotient n I).obj →ₐc[ℚ] LaurentPolynomial ℚ))
      (hlam : ∀ i (u : ℝˣ),
        realPointOfCocharacter I (lam i) u ∈ unimodularRealPointsSubgroup I)
      (t : ℝ) (K ω : Set ↥(unimodularRealPointsSubgroup I)),
      0 < t ∧ IsCompact K ∧ IsCompact ω ∧
        (unimodularIntegralSubgroup I : Set ↥(unimodularRealPointsSubgroup I)) *
          (K * unimodularCocharCone I lam hlam t * ω) = Set.univ ∧
        μ₁ (K * unimodularCocharCone I lam hlam t * ω) < ⊤ := by
  sorry

end LeanEval.RepresentationTheory.BorelHarishChandraSiegelFundamentalSet
