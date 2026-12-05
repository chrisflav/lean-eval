import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import EvalTools.Markers

/-!
# Lemke Oliver–Thorner–Zaman Prime-Counting Lower Bound in Degree-`d` Families

This module formalizes the prime-counting lower bound in fixed-degree families of number fields
proved by R. J. Lemke Oliver, J. Thorner, and A. Zaman (*Invent. Math.* **235** (2024), 893–971)
from their approximate form of Artin's holomorphy conjecture and log-free zero-density estimates
for Artin `L`-functions.

Across dyadic discriminant windows `Q < |d_K| ≤ 2 Q` of degree-`d` extensions `K / k` whose Galois
closure has permutation Galois group `G ≤ S_d` (either `G = S_d` for `d ≥ 2`, or `d` prime and `G`
transitive), all fields outside an exceptional subset of size `O_ε(Q^ε)` satisfy a Chebyshev-order
prime-counting lower bound `π_K(x) ≥ c x / log x` down to polylogarithmic scales
`x ≥ (log |d_K|)^{42 (d!)^2 / ε}`.

## Main definitions

* `LeanEval.NumberTheory.LemkeOliverThornerZamanPrimeCount.extFamily`: the family of
  finite-dimensional intermediate fields `K` of `L / k` of degree `[K : k] = d`.
* `LeanEval.NumberTheory.LemkeOliverThornerZamanPrimeCount.galoisGroupFamily`: the subfamily of
  `extFamily k L d` whose normal closure `K̃` inside `L` realizes `G ≤ Equiv.Perm (Fin d)` via the
  permutation action of `Aut_k(K̃)` on `K →ₐ[k] K̃`.
* `LeanEval.NumberTheory.LemkeOliverThornerZamanPrimeCount.dyadicDiscrWindow`: the dyadic
  discriminant window `{K ∈ S | Q < |d_K| ≤ 2 Q}`.

## Main results

* `LeanEval.NumberTheory.LemkeOliverThornerZamanPrimeCount.lemkeOliverThornerZaman_primeCount`:
  the Lemke Oliver–Thorner–Zaman prime-counting lower bound on dyadic discriminant windows of
  `galoisGroupFamily k L d G`.

## References

* R. J. Lemke Oliver, J. Thorner, and A. Zaman, *An approximate form of Artin's holomorphy
  conjecture and non-vanishing of Artin L-functions*, Invent. Math. **235** (2024), no. 3,
  893–971, proof of Theorem 2.4, DOI `10.1007/s00222-023-01232-2`.
-/

namespace LeanEval.NumberTheory.LemkeOliverThornerZamanPrimeCount

open IntermediateField
open scoped NumberField

/-- Canonical `FiniteDimensional k K.1` instance for a bundled finite intermediate field `K`. -/
scoped instance instFiniteDimensionalSubtypeVal {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    FiniteDimensional k K.1 := K.2

/-- Canonical `NumberField K.1` instance for a bundled finite intermediate field `K` over `k`. -/
scoped instance instNumberFieldSubtypeVal {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    NumberField K.1 := @NumberField.of_module_finite k K.1 _ _ _ _ K.2

/-- The fixed-degree extension family of finite-dimensional intermediate fields `K` of `Ω / k`
satisfying `[K : k] = d`. -/
def extFamily (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] (d : ℕ) :
    Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K | Module.finrank k K.1 = d}

/-- The permutation-group Galois closure family of extensions `K ∈ extFamily k Ω d` whose normal
closure `K̃ = IntermediateField.normalClosure k K.1 Ω` over `k` admits a bijection
`e : (K.1 →ₐ[k] K̃) ≃ Fin d` and a group isomorphism `φ : (K̃ ≃ₐ[k] K̃) ≃* G` intertwining
postcomposition with the permutation action of `G` on `Fin d`. -/
def galoisGroupFamily (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
    (d : ℕ) (G : Subgroup (Equiv.Perm (Fin d))) :
    Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K ∈ extFamily k Ω d |
    ∃ (e : (K.1 →ₐ[k] IntermediateField.normalClosure k K.1 Ω) ≃ Fin d)
      (φ : (IntermediateField.normalClosure k K.1 Ω ≃ₐ[k]
        IntermediateField.normalClosure k K.1 Ω) ≃* G),
      ∀ (σ : IntermediateField.normalClosure k K.1 Ω ≃ₐ[k]
          IntermediateField.normalClosure k K.1 Ω)
        (τ : K.1 →ₐ[k] IntermediateField.normalClosure k K.1 Ω),
        e (σ.toAlgHom.comp τ) = (φ σ : Equiv.Perm (Fin d)) (e τ)}

/-- The dyadic discriminant window `S(Q) = {K ∈ S | Q < |d_K| ≤ 2 Q}`. -/
def dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K ∈ S | Q < |(NumberField.discr K.1 : ℝ)| ∧ |(NumberField.discr K.1 : ℝ)| ≤ 2 * Q}

universe u v

/-- **Lemke Oliver–Thorner–Zaman prime-counting lower bound in degree-`d` families**
(R. J. Lemke Oliver, J. Thorner, and A. Zaman, *An approximate form of Artin's holomorphy
conjecture and non-vanishing of Artin L-functions*, *Invent. Math.* **235** (2024), 893–971,
proof of Theorem 2.4).

For every number field `k`, field `L` extending `k`, integer `d ≥ 2`, and subgroup
`G ≤ Equiv.Perm (Fin d)` such that either `G = ⊤` (`S_d`) or `d` is prime and `G` acts
pretransitively on `Fin d`, there exists `c > 0` such that for every `0 < ε ≤ 1 / 2` there
exists `C > 0` with the property that for every `Q ≥ 1`, outside an exceptional subset
`E ⊆ (galoisGroupFamily k L d G)(Q)` of cardinality at most `C · Q^ε`, every
`K ∈ (galoisGroupFamily k L d G)(Q) \ E` satisfies `c · x / log x ≤ π_K(x)` for all
`x ≥ (log |d_K|)^{42 (d!)^2 / ε}`. -/
@[eval_problem]
theorem lemkeOliverThornerZaman_primeCount
    (k : Type u) (L : Type v) [Field k] [NumberField k] [Field L] [Algebra k L]
    (d : ℕ) (hd : 2 ≤ d) (G : Subgroup (Equiv.Perm (Fin d)))
    (hG : G = ⊤ ∨ (d.Prime ∧ MulAction.IsPretransitive G (Fin d))) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily k L d G) Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow (galoisGroupFamily k L d G) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.1 : ℝ)|) ^
                ((42 * (d.factorial : ℝ) ^ 2) / ε) ≤ x →
              c * x / Real.log x ≤ TauCeti.primeCount K.1 Set.univ x := by
  sorry

end LeanEval.NumberTheory.LemkeOliverThornerZamanPrimeCount
