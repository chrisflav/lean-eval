import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import EvalTools.Markers

namespace LeanEval.NumberTheory.ColemanEdixhovenWeightTwo

/-!
# The Coleman–Edixhoven theorem in weight two

For every cuspidal newform `f` of level `N ≥ 1`, weight `2`, and nebentypus `χ`, and every prime
`p ∤ N`, the `p`-th Fourier coefficient `a_p(f)` satisfies `a_p(f)² ≠ 4 χ(p) p`, i.e., the Hecke
polynomial `X² - a_p(f) X + χ(p) p` has distinct roots (Coleman–Edixhoven 1998, Theorem 2.1).

The newform type `HeckeRing.GL2.Newform N 2` is taken directly from TauCeti: it bundles a nonzero
cusp form `f.toCuspForm ∈ S₂(Γ₁(N))` with nebentypus character `f.χ : (ZMod N)ˣ →* ℂˣ`, lying in
the new subspace, normalised so that `a₁(f) = 1`, and a simultaneous eigenform of the `Γ₀(N)`
Hecke ring away from the level. Because `a_p(f) = χ(p) conj(a_p(f))` for `p ∤ N`, the inequality
`a_p(f)² ≠ 4 χ(p) p` is equivalent to the strict Ramanujan–Petersson bound `|a_p(f)| < 2 √p`, and
to Frobenius at `p` having distinct eigenvalues on the attached Galois representation.
-/

open UpperHalfPlane

/-- **Coleman–Edixhoven theorem in weight two** (Coleman–Edixhoven 1998, Theorem 2.1):
for every cuspidal newform `f` of level `N ≥ 1`, weight `2`, and nebentypus `χ`, and every prime
`p ∤ N`, the `p`-th Fourier coefficient satisfies `a_p(f)² ≠ 4 χ(p) p`. -/
@[eval_problem]
theorem coleman_edixhoven_weight_two {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    (qExpansion 1 f.toCuspForm).coeff p ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN)) : ℂ) * (p : ℂ) := by
  sorry

end LeanEval.NumberTheory.ColemanEdixhovenWeightTwo
