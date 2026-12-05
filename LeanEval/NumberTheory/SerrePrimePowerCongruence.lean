import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import EvalTools.Markers

namespace LeanEval.NumberTheory.SerrePrimePowerCongruence

/-!
# Serre's Prime-Power Congruence Theorem for Modular Forms

For every prime `ℓ`, positive integer weight `k ≥ 1`, and positive level `N ≥ 1`, there exist
infinitely many primes `p ≡ 1 (mod ℓ N)` such that every modular form `f ∈ M_k(Γ₁(N))` with
`ℓ`-integral rational `q`-expansion at `∞` satisfies
`a_{n p^r}(f) ≡ (r + 1) a_n(f) (mod ℓ)` for all `n ∈ ℕ` coprime to `p` and all `r ∈ ℕ`.

This is a classical consequence of the existence of `ℓ`-adic Galois representations attached to
modular eigenforms of weight `k ≥ 2` (Deligne 1969) and complex Artin representations in weight
`k = 1` (Deligne–Serre 1974), combined with the Chebotarev density theorem (Serre 1973, 1976).
-/

/-- The subring `ℤ_{(ℓ)} ⊂ ℂ` of rational numbers whose reduced denominator is coprime to `ℓ`. -/
def ratIntAtPrimeSubring (ℓ : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (q : ℂ) = z}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro z ⟨q, hq, rfl⟩
    exact ⟨-q, by simpa using hq, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨q₁, h₁, rfl⟩ ⟨q₂, h₂, rfl⟩
    exact ⟨q₁ + q₂, (h₁.mul_right h₂).of_dvd_right (Rat.add_den_dvd q₁ q₂), by simp⟩
  mul_mem' := by
    rintro z₁ z₂ ⟨q₁, h₁, rfl⟩ ⟨q₂, h₂, rfl⟩
    exact ⟨q₁ * q₂, (h₁.mul_right h₂).of_dvd_right (Rat.mul_den_dvd q₁ q₂), by simp⟩

/-- Predicate asserting `z ∈ ℓ ℤ_{(ℓ)} ⊂ ℂ`, i.e., `z` is a rational number whose reduced
denominator is coprime to `ℓ` and whose numerator is divisible by `ℓ`. -/
def IsRatIntModZeroAt (ℓ : ℕ) (z : ℂ) : Prop :=
  ∃ q : ℚ, Nat.Coprime ℓ q.den ∧ (ℓ : ℤ) ∣ q.num ∧ (q : ℂ) = z

/-- **Serre's prime-power congruence theorem** (Deligne 1969; Serre 1973, 1976; Deligne–Serre 1974):
for every prime `ℓ`, positive weight `k ≥ 1`, and level `N ≥ 1`, there exist infinitely many primes
`p ≡ 1 (mod ℓ N)` such that every modular form `f ∈ M_k(Γ₁(N))` with `ℓ`-integral rational
`q`-expansion at `∞` satisfies `a_{n p^r}(f) ≡ (r + 1) a_n(f) (mod ℓ)` for all `n ∈ ℕ` coprime
to `p` and all `r ∈ ℕ`. -/
@[eval_problem]
theorem serre_prime_power_congruence
    (ℓ k N : ℕ) (hℓ : ℓ.Prime) (hk : 1 ≤ k) [NeZero N] :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 1 [MOD ℓ * N] ∧
      ∀ (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (k : ℤ)),
        (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m ∈ ratIntAtPrimeSubring ℓ) →
        ∀ (n r : ℕ), Nat.Coprime n p →
          IsRatIntModZeroAt ℓ
            ((UpperHalfPlane.qExpansion 1 f).coeff (n * p ^ r) -
              ((r + 1 : ℕ) : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff n)} := by
  sorry

end LeanEval.NumberTheory.SerrePrimePowerCongruence
