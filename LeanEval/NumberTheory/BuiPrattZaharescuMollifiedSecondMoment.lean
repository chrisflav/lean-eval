import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel
import EvalTools.Markers

/-!
# Bui–Pratt–Zaharescu Mollified Second Moment under an Exceptional Character

This file formalizes the mollified second-moment bound for the product of central values
$L(1/2, \chi)\,L(1/2, \chi \boxtimes \psi)$ of Dirichlet $L$-functions associated with a
primitive quadratic character $\psi$ modulo a squarefree fundamental discriminant $D > 1$
and nonprincipal characters $\chi$ modulo a prime $q$ with $D^{300} \le q \le D^C$, as
established by Bui, Pratt, and Zaharescu (2021).

For the mollifier
$$M(\chi) = \sum_{\substack{1 \le n \le D^{20} \\ D \nmid n}} \frac{(\mu * \mu\psi)(n)\,\chi(n)}{\sqrt{n}}$$
and the unit-modulus Blaschke phase $u(z) = z / \overline{z}$ (with $u(0) = 1$), the
approximate functional equation expresses $L(1/2, \chi)\,L(1/2, \chi \boxtimes \psi)\,M(\chi)$
near $1 + \varepsilon(\chi)\,\varepsilon(\chi \boxtimes \psi)\,u(M(\chi))$, with mean-square
error
$$\sum_{\substack{\chi \bmod q \\ \chi \ne 1}}
  \left\| L(1/2, \chi)\,L(1/2, \chi \boxtimes \psi)\,M(\chi) -
    \bigl(1 + \varepsilon(\chi)\,\varepsilon(\chi \boxtimes \psi)\,u(M(\chi))\bigr) \right\|^2
  \le K \left(\operatorname{Re} L(1, \psi)\, q (\log q)^{25 + \varepsilon} +
    \frac{q}{(\log q)^{1 - \varepsilon}}\right).$$
When $\psi$ is an exceptional (Landau–Siegel) character with $L(1, \psi)$ sufficiently small,
this forces at least $50\%$ of the central values $L(1/2, \chi)$ to be nonvanishing.

## References

- H. M. Bui, K. Pratt, and A. Zaharescu, *Exceptional characters and nonvanishing of
  Dirichlet $L$-functions*, Mathematische Annalen 380 (2021), no. 1–2, 593–642,
  DOI: 10.1007/s00208-020-02136-9.
-/

namespace LeanEval.NumberTheory.BuiPrattZaharescuMollifiedSecondMoment

/-- The finset of nonprincipal complex Dirichlet characters modulo `q`. -/
noncomputable def nonprincipalFinset (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical exact Finset.univ.erase 1

/-- The twisted Möbius Dirichlet convolution `μ * (μ · ψ)` for a character `ψ` modulo `D`. -/
noncomputable def twistedMoebius {D : ℕ} (ψ : DirichletCharacter ℂ D) : ArithmeticFunction ℂ :=
  let g : ArithmeticFunction ℂ := ⟨fun n ↦ (ArithmeticFunction.moebius n : ℂ) * ψ n, by simp⟩
  (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * g

/-- The Bui–Pratt–Zaharescu exceptional mollifier of length `X` twisted by `ψ` modulo `D`:
`M(χ) = ∑_{1 ≤ n ≤ X, D ∤ n} (twistedMoebius ψ n) * χ(n) / √n`. -/
noncomputable def exceptionalMollifier {D q : ℕ} (ψ : DirichletCharacter ℂ D) (X : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ ¬ D ∣ n),
    (twistedMoebius ψ n * χ n) / ((Real.sqrt n : ℝ) : ℂ)

/-- Unit-modulus Blaschke phase `z / star z` of `z : ℂ` (defaulting to `1` at `z = 0`),
arising when multiplying the dual piece of the functional equation by a complex mollifier. -/
noncomputable def blaschkePhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / star z

/-- **Bui–Pratt–Zaharescu mollified second moment** (Bui–Pratt–Zaharescu 2021, *Math. Ann.*):
for `ε > 0` and `C > 300`, there exists `K > 0` such that for every squarefree fundamental
discriminant `D > 1` with primitive quadratic character `ψ` modulo `D` and every prime `q`
coprime to `D` with `D ^ 300 ≤ q ≤ D ^ C`, the mean square of
`L(1/2, χ) * L(1/2, χ ⊠ ψ) * M(χ) - (1 + ε(χ) * ε(χ ⊠ ψ) * u(M(χ)))` over nonprincipal `χ`
modulo `q` (where `M` is `exceptionalMollifier` of length `D ^ 20` and `u = blaschkePhase`)
is at most `K * (Re L(1, ψ) * q * (log q)^(25 + ε) + q / (log q)^(1 - ε))`. -/
@[eval_problem]
theorem buiPrattZaharescu_mollified_second_moment
    (ε C : ℝ) (hε : 0 < ε) (hC : 300 < C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : ℕ) [NeZero D], Int.IsFundamentalDiscr (D : ℤ) → Squarefree D → 1 < D →
        ∀ (ψ : DirichletCharacter ℂ D), ψ.IsPrimitive → ψ.IsQuadratic →
        ∀ (q : ℕ) [Fact q.Prime], (D : ℝ) ^ (300 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (D : ℝ) ^ C →
          ∀ (hcop : Nat.Coprime q D),
            ∑ χ ∈ nonprincipalFinset q,
              ‖χ.LFunction (1 / 2) *
                  (DirichletCharacter.coprimeLevelEquiv hcop (χ, ψ)).LFunction (1 / 2) *
                  exceptionalMollifier ψ (D ^ 20) χ -
                (1 + χ.rootNumber *
                  (DirichletCharacter.coprimeLevelEquiv hcop (χ, ψ)).rootNumber *
                  blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖ ^ 2 ≤
              K * ((ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
                (q : ℝ) / (Real.log q) ^ (1 - ε)) := by
  sorry

end LeanEval.NumberTheory.BuiPrattZaharescuMollifiedSecondMoment
