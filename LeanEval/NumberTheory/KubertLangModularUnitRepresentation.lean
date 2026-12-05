import TauCeti.NumberTheory.ModularForms.SiegelFunction.ModularUnit
import EvalTools.Markers

namespace LeanEval.NumberTheory.KubertLangModularUnitRepresentation

/-!
# Kubert–Lang converse theorem for modular units on `X(N)`

For any level `N ≥ 1` coprime to `6` such that `N = 1` or `N` is a prime power, every modular unit
on the compactified modular curve `X(N)` agrees on the upper half-plane `ℍ` with a nonzero scalar
multiple of a product of Siegel functions `g_{a/N}(τ)^{m_a}` over `a ∈ (ℤ/Nℤ)² \ {0}` whose
exponents satisfy the four Kubert–Lang quadratic and linear congruence relations modulo `N` and
`12` (D. S. Kubert & S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
Springer-Verlag, New York–Berlin, 1981, Ch. 4, Thm. 1.3, p. 83).

## Main definitions

* `modularUnitSubgroup`: the subgroup of units in
  `(MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ` having neither zeros nor poles
  on `ℍ`.
* `kubertLangExponents`: the additive subgroup of exponent vectors `m : (Fin 2 → ZMod N) → ℤ`
  satisfying the four Kubert–Lang congruence relations modulo `N` and `12`.

## Main results

* `kubertLang_modularUnit_representation`: the Kubert–Lang converse theorem for modular units on
  `X(N)`.
-/

open UpperHalfPlane TauCeti.RiemannSurface
open scoped MatrixGroups OnePoint

/-- The subgroup of modular units in
`(MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ`: nonzero meromorphic functions on
the modular curve `X_H` having neither zeros nor poles on `ℍ`. -/
noncomputable def modularUnitSubgroup (H : Subgroup SL(2, ℤ)) :
    Subgroup (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ where
  carrier := {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ | ∀ z : ℍ,
    (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
    (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) ≠ ∞}
  one_mem' _ := ⟨by simp, by simp⟩
  mul_mem' {u v} hu hv z := by
    rw [Units.val_mul, MeromorphicFunction.mul_apply (hu z).2 (hv z).2]
    refine ⟨fun h0 ↦ ?_, OnePoint.coe_ne_infty _⟩
    rcases mul_eq_zero.mp (OnePoint.coe_injective h0) with h | h
    · exact (hu z).1 (by rw [← MeromorphicFunction.coe_finitePart (hu z).2, h])
    · exact (hv z).1 (by rw [← MeromorphicFunction.coe_finitePart (hv z).2, h])
  inv_mem' {u} hu z := by
    rw [Units.val_inv_eq_inv_val, MeromorphicFunction.inv_apply (hu z).2 (hu z).1]
    refine ⟨fun h0 ↦ (hu z).1 ?_, OnePoint.coe_ne_infty _⟩
    rw [← MeromorphicFunction.coe_finitePart (hu z).2, inv_eq_zero.mp (OnePoint.coe_injective h0)]

/-- The additive subgroup of level-`N` (`N ≥ 1`) integer exponent vectors `m : (Fin 2 → ZMod N) → ℤ`
satisfying the four Kubert–Lang quadratic and linear congruence relations modulo `N` and `12`. -/
def kubertLangExponents (N : ℕ) [NeZero N] : AddSubgroup ((Fin 2 → ZMod N) → ℤ) where
  carrier := {m |
    ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * ((a 0).val : ℤ) ^ 2) ∧
    ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * ((a 1).val : ℤ) ^ 2) ∧
    ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
    ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), m a)}
  zero_mem' := by simp
  add_mem' {m₁ m₂} hm₁ hm₂ := by
    rcases hm₁ with ⟨h₀, h₁, h₀₁, h₁₂⟩
    rcases hm₂ with ⟨h₀', h₁', h₀₁', h₁₂'⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using dvd_add h₀ h₀'
    · simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using dvd_add h₁ h₁'
    · simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using dvd_add h₀₁ h₀₁'
    · simpa only [Pi.add_apply, Finset.sum_add_distrib] using dvd_add h₁₂ h₁₂'
  neg_mem' {m} hm := by
    rcases hm with ⟨h₀, h₁, h₀₁, h₁₂⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, dvd_neg] using h₀
    · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, dvd_neg] using h₁
    · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, dvd_neg] using h₀₁
    · simpa only [Pi.neg_apply, Finset.sum_neg_distrib, dvd_neg] using h₁₂

/-- **Kubert–Lang Converse Theorem (D. S. Kubert & S. Lang, *Modular Units*, Grundlehren der
mathematischen Wissenschaften 244, Springer-Verlag, New York–Berlin, 1981, Ch. 4, Thm. 1.3,
p. 83).** For any level `N ≥ 1` coprime to `6` such that `N = 1` or `N` is a prime power, every
modular unit `u` on `X(N)` agrees on `ℍ` with a nonzero constant multiple of a product of Siegel
functions `g_{a/N}(τ)^{m_a}` over `a ∈ (ZMod N)² \ {0}` for an exponent family
`m : kubertLangExponents N`. -/
@[eval_problem]
theorem kubertLang_modularUnit_representation {N : ℕ} [NeZero N] (hN : Nat.Coprime N 6)
    (hNpp : N = 1 ∨ IsPrimePow N) (u : modularUnitSubgroup (CongruenceSubgroup.Gamma N)) :
    ∃ (c : ℂˣ) (m : kubertLangExponents N),
      ∀ τ : ℍ,
        u.1.val (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
          ((c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            TauCeti.ModularForm.siegelFunction
              (fun j ↦ ((a j).val : ℝ) / N) τ ^ (m : (Fin 2 → ZMod N) → ℤ) a :
              OnePoint ℂ) := by
  sorry

end LeanEval.NumberTheory.KubertLangModularUnitRepresentation
