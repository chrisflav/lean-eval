import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.Frobenius
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
import EvalTools.Markers

namespace LeanEval.NumberTheory.DeligneRibetModularGaloisRep

/-!
# Eichler–Shimura–Deligne–Ribet theorem on modular `ℓ`-adic Galois representations

For every level `N ≥ 1`, integer weight `k ≥ 2`, cuspidal newform
`f ∈ S_k^{new}(Γ₁(N), χ_f)`, and height-one prime `𝔭` of the ring of integers `𝓞 K_f` of its
coefficient field `K_f = ℚ(a_n(f) : n ≥ 1)`, there exists a continuous, totally odd, absolutely
irreducible Galois representation

  `ρ : Gal(ℚ̄/ℚ) → GL₂(K_{f, 𝔭})`

that is unramified at every rational prime `ℓ ∤ N` with `ℓ ∉ 𝔭` and satisfies
`tr(ρ(Frob_ℓ)) = a_ℓ(f)` and `det(ρ(Frob_ℓ)) = χ_f(ℓ) ℓ^{k - 1}` on every arithmetic Frobenius
element above `(ℓ)`.

The weight-two case is due to Eichler (1954) and Shimura (1958) via the Tate module of the abelian
variety `A_f` attached to `f`; general weights `k ≥ 2` are due to Deligne (1971) via the `ℓ`-adic
étale cohomology of modular curves (and Kuga–Sato varieties); absolute irreducibility for all
cuspidal eigenforms of weight `k ≥ 2` is due to Ribet (1977).

## Main definitions

* `IsAbsIrreducible`: a `2`-dimensional representation `ρ : G →* GL₂(k)` over a field `k` has no
  `1`-dimensional `G`-invariant subspace over any field extension `k'/k`.

## Main results

* `deligne_ribet_modular_galois_rep`: existence of the continuous, totally odd, absolutely
  irreducible `𝔭`-adic Galois representation attached to a cuspidal newform of weight `k ≥ 2`.
-/

open UpperHalfPlane
open scoped Matrix MatrixGroups NumberField

universe u

/-- A `2`-dimensional representation `ρ : G →* GL₂(k)` over a field `k` is *absolutely irreducible*
if for every field extension `k'/k` in the same universe, `(k')²` admits no `1`-dimensional
`G`-invariant `k'`-subspace. -/
def IsAbsIrreducible {G : Type*} [Monoid G] {k : Type u} [Field k]
    (ρ : G →* GL (Fin 2) k) : Prop :=
  ∀ (k' : Type u) [Field k'] [Algebra k k'] (W : Submodule k' (Fin 2 → k')),
    Module.finrank k' W = 1 →
      ¬ ∀ g : G, ∀ v ∈ W,
        ((ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ v ∈ W

/-- **Eichler–Shimura–Deligne–Ribet theorem on modular `ℓ`-adic Galois representations**
(Eichler 1954; Shimura 1958; Deligne 1971; Ribet 1977): for every level `N ≥ 1`, integer weight
`k ≥ 2`, cuspidal newform `f ∈ S_k^{new}(Γ₁(N), χ_f)`, and height-one prime `𝔭` of `𝓞 K_f`,
there exists a continuous, totally odd, absolutely irreducible Galois representation
`ρ : Gal(ℚ̄/ℚ) → GL₂(K_{f, 𝔭})` unramified at every prime `ℓ ∤ N` with `ℓ ∉ 𝔭` and matching the
Hecke eigenvalue `a_ℓ(f)` and determinant `χ_f(ℓ) ℓ^{k - 1}` on arithmetic Frobenius elements
above `(ℓ)`. -/
@[eval_problem]
theorem deligne_ribet_modular_galois_rep {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      (∀ c ∈ TauCeti.NumberField.complexConjugations (AlgebraicClosure ℚ),
        Matrix.det (ρ c : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) = -1) ∧
      IsAbsIrreducible ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                ⟨(qExpansion 1 f.toCuspForm).coeff ℓ,
                  TauCeti.coeff_mem_CoefficientField f ⟨ℓ, hℓ.pos⟩⟩ ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                ⟨(f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : ℂ),
                  TauCeti.char_mem_CoefficientField f _⟩ *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  sorry

end LeanEval.NumberTheory.DeligneRibetModularGaloisRep
