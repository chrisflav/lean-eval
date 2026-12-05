import EvalTools.Markers
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Perfect
import TauCeti.FieldTheory.FunctionField.Differential.Weil
import TauCeti.FieldTheory.FunctionField.GeometricDegree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# The Garcia–Tafazolian Cartier Criterion for Maximal and Minimal Curves

This file formalizes Theorem 3.3 of A. Garcia and S. Tafazolian, *"Certain maximal curves and
Cartier operators"*, *Acta Arithmetica* **135** (2008), no. 3, 199–218 (`doi:10.4064/aa135-3-1`).

Let `k` be a finite field of prime characteristic `p` and cardinality `|k| = p ^ (2 * n)` with
`1 ≤ n`, let `F / k` be an algebraic function field of one variable with exact constant field `k`,
and let `Fbar = F · kbar` be the constant-field compositum with a perfect algebraic extension
`kbar / k` of characteristic `p`. If `F / k` is Hasse–Weil maximal or Hasse–Weil minimal over `k`,
then the `n`-th iterate `C ^ n` of the regular Cartier operator vanishes identically on the space
`Ω_{Fbar}(0)` of global regular Weil differentials of `Fbar / kbar`.
-/

namespace LeanEval.FieldTheory.GarciaTafazolianCartier

noncomputable section

open TauCeti

section CartierOperator

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- Entrywise `p`-th power on the repartition space `A_F`, as a `frobeniusEquiv k p`-semilinear
map. -/
def repartitionFrobenius (p : ℕ) [Fact p.Prime] [CharP k p] :
    ↥(repartitionSpace k F) →ₛₗ[(frobeniusEquiv k p : k →+* k)] ↥(repartitionSpace k F) where
  toFun a := ⟨fun P ↦ (a : Place k F → F) P ^ p, by
    rw [mem_repartitionSpace_iff]
    exact (mem_repartitionSpace_iff.mp a.2).mono fun P hP ↦ by
      rw [map_pow]; exact pow_le_one' hP p⟩
  map_add' a b := by
    let _ : CharP F p := charP_of_injective_algebraMap' k p
    exact Subtype.ext <| funext fun P ↦ add_pow_char (a.1 P) (b.1 P) p
  map_smul' c a := Subtype.ext <| funext fun P ↦ by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Algebra.smul_def, mul_pow,
      RingEquiv.coe_toRingHom, frobeniusEquiv_def, map_pow]

/-- The `(frobeniusEquiv k p).symm`-semilinear transpose of `repartitionFrobenius p` on the
algebraic dual `Module.Dual k A_F`. -/
def repartitionDualCartier (p : ℕ) [Fact p.Prime] [CharP k p] :
    Module.Dual k ↥(repartitionSpace k F) →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      Module.Dual k ↥(repartitionSpace k F) where
  toFun ω :=
    { toFun a := (frobeniusEquiv k p).symm (ω (repartitionFrobenius p a))
      map_add' a b := by simp
      map_smul' c a := by simp }
  map_add' ω η := LinearMap.ext fun a ↦ by simp
  map_smul' c ω := LinearMap.ext fun a ↦ by simp

/-- **The regular Cartier operator** on global regular Weil differentials
`Ω_F(0) = H^0(X, Ω^1)`. -/
def regularCartier (p : ℕ) [Fact p.Prime] [CharP k p] :
    ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      ↥(weilDifferentialFiltration (0 : Divisor k F)) where
  toFun ω := ⟨repartitionDualCartier p ω.1, by
    refine mem_weilDifferentialFiltration_of_apply_eq_zero (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · change (frobeniusEquiv k p).symm (ω.1 (repartitionFrobenius p a)) = 0
      have hmem : ((repartitionFrobenius p a : ↥(repartitionSpace k F)) : Place k F → F) ∈
          adeleFiltration (0 : Divisor k F) := by
        rw [mem_adeleFiltration_iff] at ha ⊢
        intro P
        have hP := ha P
        simp only [AlgebraicGeometry.WeilDivisor.coeff_zero, WithZero.exp_zero] at hP ⊢
        change P.valuation ((a : Place k F → F) P ^ p) ≤ 1
        rw [map_pow]
        exact pow_le_one' hP p
      rw [weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration ω.2 _ hmem, map_zero]
    · change (frobeniusEquiv k p).symm (ω.1 (repartitionFrobenius p a)) = 0
      have hmem : ((repartitionFrobenius p a : ↥(repartitionSpace k F)) : Place k F → F) ∈
          diagonalRepartitions k F := by
        obtain ⟨f, hf⟩ := mem_diagonalRepartitions_iff.mp ha
        exact mem_diagonalRepartitions_iff.mpr ⟨f ^ p, funext fun P ↦ by
          change f ^ p = (a : Place k F → F) P ^ p
          rw [← congrFun hf P]
          rfl⟩
      rw [weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions ω.2 _ hmem,
        map_zero]⟩
  map_add' ω η := Subtype.ext (map_add (repartitionDualCartier p) ω.1 η.1)
  map_smul' c ω := Subtype.ext (map_smulₛₗ (repartitionDualCartier p) c ω.1)

/-- The `r`-th iterate `C ^ r` of the regular Cartier operator on `Ω_F(0) = H^0(X, Ω^1)`,
semilinear with respect to `(frobeniusEquiv k p).symm ^ r`. -/
def regularCartierIterate (p : ℕ) [Fact p.Prime] [CharP k p] : (r : ℕ) →
    ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₛₗ[
      (((frobeniusEquiv k p).symm ^ r : k ≃+* k) : k →+* k)]
    ↥(weilDifferentialFiltration (0 : Divisor k F))
  | 0 => LinearMap.id
  | r + 1 =>
    { toFun ω := regularCartier p (regularCartierIterate p r ω)
      map_add' ω η := by rw [map_add, map_add]
      map_smul' c ω := by
        rw [map_smulₛₗ, map_smulₛₗ]
        congr 1
        change ((frobeniusEquiv k p).symm (((frobeniusEquiv k p).symm ^ r) c)) =
          (((frobeniusEquiv k p).symm ^ (r + 1)) c)
        rw [pow_succ']
        rfl }

end CartierOperator

section HasseWeilPredicates

/-- A function field `F / k` over a finite constant field `k` is **Hasse–Weil maximal** if its
number of degree-`1` places attains the Hasse–Weil upper bound `|k| + 1 + 2 g √|k|`. -/
def IsHasseWeilMaximal (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] : Prop :=
  let _ : Finite k := inferInstance
  (Nat.card {P : Place k F // P.degree = 1} : ℝ) =
    (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ)

/-- A function field `F / k` over a finite constant field `k` is **Hasse–Weil minimal** if its
number of degree-`1` places attains the Hasse–Weil lower bound
`N_1(F / k) + 2 g √|k| = |k| + 1`. -/
def IsHasseWeilMinimal (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] : Prop :=
  let _ : Finite k := inferInstance
  (Nat.card {P : Place k F // P.degree = 1} : ℝ) +
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) =
    (Nat.card k : ℝ) + 1

end HasseWeilPredicates

/-- **The Garcia–Tafazolian Cartier Criterion for Maximal and Minimal Curves**
(A. Garcia and S. Tafazolian, *"Certain maximal curves and Cartier operators"*, *Acta Arithmetica*
**135** (2008), no. 3, 199–218, Theorem 3.3, `doi:10.4064/aa135-3-1`):

Let `k` be a finite field of prime characteristic `p` and cardinality `|k| = p ^ (2 * n)` with
`1 ≤ n`, let `F / k` be an algebraic function field of one variable with exact constant field `k`,
and let `Fbar = F · kbar` (`constantCompositum F kbar Fbar = ⊤`) be the constant-field compositum
with a perfect algebraic extension `kbar / k` of characteristic `p` (for instance `kbar = k` or an
algebraic closure of `k`). If `F / k` is Hasse–Weil maximal or Hasse–Weil minimal over `k`, then
the `n`-th iterate `C ^ n` of the regular Cartier operator vanishes identically on global regular
Weil differentials `Ω_{Fbar}(0)`. -/
@[eval_problem]
theorem garciaTafazolian_regularCartierIterate_eq_zero
    {k F kbar Fbar : Type*} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = p ^ (2 * n))
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field kbar] [PerfectField kbar] [CharP kbar p] [Field Fbar]
    [Algebra k kbar] [Algebra k Fbar] [Algebra kbar Fbar] [Algebra F Fbar]
    [IsScalarTower k kbar Fbar] [IsScalarTower k F Fbar] [Algebra.IsAlgebraic k kbar]
    (hcc : constantCompositum F kbar Fbar = ⊤)
    (hMaxMin : IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) :
    regularCartierIterate (k := kbar) (F := Fbar) p n = 0 := by
  sorry

end

end LeanEval.FieldTheory.GarciaTafazolianCartier
