import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import EvalTools.Markers

/-!
# Uniform mod-`p` Galois irreducibility over totally real Galois fields

This module formalizes the uniform mod-`p` Galois irreducibility theorem of Freitas and Siksek
(2015, *J. Théor. Nombres Bordeaux* 27, Theorem 2): over any totally real Galois number field
`K / ℚ`, there exists a constant `C` (depending only on `K`) such that for every prime `p > C`
and every elliptic curve `W / K` that is semistable at all primes of `𝓞 K` lying above `p`, the
mod-`p` Galois representation of `W` is irreducible.

## Main definitions

* `LeanEval.NumberTheory.FreitasSiksekModPIrreducibility.IsModPIrreducible`: irreducibility of
  the mod-`p` Galois representation on the geometric `p`-torsion `W(K̄)[p]`, expressed using
  TauCeti's canonical action `WeierstrassCurve.torsionGaloisAction`.

## Main results

* `LeanEval.NumberTheory.FreitasSiksekModPIrreducibility.freitas_siksek_mod_p_irreducibility`:
  Freitas–Siksek uniform mod-`p` irreducibility over totally real Galois number fields.

## References

* N. Freitas and S. Siksek, *Criteria for irreducibility of mod p representations of Frey curves*,
  J. Théor. Nombres Bordeaux **27** (2015), no. 1, 67–76, Theorem 2, DOI `10.5802/jtnb.894`.
* L. Merel, *Bornes pour la torsion des courbes elliptiques sur les corps de nombres*,
  Invent. Math. **124** (1996), 437–449, DOI `10.1007/s002220050059`.
-/

open scoped NumberField WeierstrassCurve

namespace LeanEval.NumberTheory.FreitasSiksekModPIrreducibility

/-- The mod-`p` Galois representation of a Weierstrass curve `W` over `K` is irreducible if its
geometric `p`-torsion subgroup `W(K̄)[p]` has no nontrivial proper `Gal(K̄/K)`-invariant additive
subgroup. Over a field of characteristic zero and for a prime `p`, `W(K̄)[p] ≅ 𝔽_p²`, so additive
subgroups coincide with `𝔽_p`-linear subspaces and this coincides with irreducibility of
`ρ̄_{W, p} : Gal(K̄/K) → GL₂(𝔽_p)`. -/
def IsModPIrreducible {K : Type*} [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) : Prop :=
  ∀ H : AddSubgroup (AddSubgroup.torsionBy ((W⁄(AlgebraicClosure K)).toAffine.Point) (p : ℤ)),
    (∀ σ : Field.absoluteGaloisGroup K,
      ∀ P ∈ H,
        Multiplicative.toAdd
          (W.torsionGaloisAction (K := AlgebraicClosure K) (p : ℤ) σ) P ∈ H) →
      H = ⊥ ∨ H = ⊤

/-- **Uniform mod-`p` Galois irreducibility over totally real Galois fields** (Freitas–Siksek 2015,
*J. Théor. Nombres Bordeaux* 27, Theorem 2): over any totally real Galois number field `K / ℚ`,
there exists a constant `C` such that for every prime `p > C` and every elliptic curve `W / K` that
is semistable (i.e., has no additive reduction) at all primes of `𝓞 K` lying above `p`, the
mod-`p` Galois representation of `W` is irreducible. -/
@[eval_problem]
theorem freitas_siksek_mod_p_irreducibility
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [IsGalois ℚ K] [DecidableEq (AlgebraicClosure K)] :
    ∃ C : ℕ, ∀ (p : ℕ), p.Prime → C < p →
      ∀ (W : WeierstrassCurve K) [W.IsElliptic],
        (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
          ¬ (W.minimal (Localization.AtPrime v.asIdeal)).HasAdditiveReduction
              (Localization.AtPrime v.asIdeal)) →
        IsModPIrreducible W p := by
  sorry

end LeanEval.NumberTheory.FreitasSiksekModPIrreducibility
