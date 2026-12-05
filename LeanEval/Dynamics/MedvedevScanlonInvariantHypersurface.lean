import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import EvalTools.Markers

/-!
# Medvedev–Scanlon–Pakovich Invariant Hypersurface Parametrization Theorem

Let $K$ be an algebraically closed field of characteristic zero, and consider a coordinatewise
polynomial endomorphism
$$\Phi = (X^d, g_1, \dots, g_n) : \mathbb{A}_K^{n+1} \to \mathbb{A}_K^{n+1}$$
where $d \ge 2$ and each $g_i \in K[X]$ is a positive compositional iterate of a *disintegrated*
polynomial (a polynomial of degree at least $2$ not linearly conjugate to a monomial $X^e$ or to a
signed monic Chebyshev polynomial $\pm C_e(X)$) with $\deg(g_i) = d$.

An irreducible multivariate polynomial $P \in K[X_0, \dots, X_n]$ defines a $\Phi$-invariant
hypersurface $V(P) \subset \mathbb{A}_K^{n+1}$ if $P \mid \Phi^*(P)$, where
$\Phi^*(P) = P(X_0^d, g_1(X_1), \dots, g_n(X_n))$ is the dynamical pullback `dynPullback`.
The **Medvedev–Scanlon–Pakovich invariant hypersurface parametrization theorem** asserts that if
$P$ depends on at least two variables (`2 ≤ P.vars.card`), then:

1. $P$ depends on precisely two tail variables $X_{i+1}, X_{j+1}$ (with $i \ne j$ in `Fin n`, so
   the monomial coordinate $X_0$ never interacts with the disintegrated coordinates, and no
   genuine higher-arity relation occurs among the disintegrated coordinates).
2. The irreducible invariant plane curve $V(P) \subset \mathbb{A}_K^2$ admits a polynomial
   semi-conjugacy parametrization $(u, v) \in K[X]^2$ over a polynomial $h \in K[X]$ with
   $\deg(u), \deg(v) \ge 1$, $g_i \circ u = u \circ h$, $g_j \circ v = v \circ h$, and
   $P(u, v) = 0$.
3. Whenever $g_i$ and $g_j$ share a common positive iterate, one of $\deg(u), \deg(v)$ divides the
   other (reflecting Medvedev–Scanlon's classification of $(F, F)$-invariant curves as graphs of
   commuting polynomials).

The disintegratedness hypothesis is essential: for $g_0(X) = X^2$, $P = X_0 - X_1$ defines an
invariant hypersurface for $(X^2, X^2)$ on $\mathbb{A}^2$, and $P = X_1^2 - X_2^3$ defines an
invariant cuspidal cubic for $(X^2, X^2, X^2)$ whose minimal parametrization $(t^3, t^2)$ has
coprime degrees $3$ and $2$.

## Main definitions

* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.IsLinearlyConjugate`: affine-linear
  conjugacy of univariate polynomials over a field.
* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.IsDisintegrated`: non-special
  polynomials of degree $\ge 2$ (not linearly conjugate to $X^e$ or $\pm C_e$).
* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.IsIterateOfDisintegrated`: positive
  compositional iterates of disintegrated polynomials.
* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.HasCommonIterate`: existence of positive
  integers $m, n$ with $f^{\circ m} = g^{\circ n}$.
* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.dynPullback`: coordinatewise dynamical
  pullback endomorphism on `MvPolynomial (Fin (n + 1)) R`.
* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.IsInvariantHypersurface`: irreducibility
  and divisibility $P \mid \Phi^*(P)$.

## Main results

* `LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface.medvedev_scanlon_invariant_hypersurface_param`:
  the Medvedev–Scanlon–Pakovich invariant hypersurface parametrization theorem.

## References

* A. Medvedev and T. Scanlon, *Invariant varieties for polynomial dynamical systems*, Ann. of Math.
  (2) **179** (2014), no. 1, 81–177, Theorem 2.30, Proposition 2.34, and Theorem 6.24
  (DOI: `10.4007/annals.2014.179.1.2`).
* F. Pakovich, *Polynomial semiconjugacies, decompositions of iterations, and invariant curves*,
  Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) **17** (2017), no. 4, 1417–1446, Theorem 1.1
  (DOI: `10.2422/2036-2145.201507_006`).
-/

open scoped Polynomial

namespace LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface

/-- Two polynomials `f, g : K[X]` over a field `K` are **linearly conjugate** if there exist
`a, b : K` with `a ≠ 0` such that `(C a * X + C b) ∘ f = g ∘ (C a * X + C b)`. -/
def IsLinearlyConjugate {K : Type*} [Field K] (f g : K[X]) : Prop :=
  ∃ a b : K, a ≠ 0 ∧
    (Polynomial.C a * Polynomial.X + Polynomial.C b).comp f =
      g.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)

/-- A polynomial `f : K[X]` over a field `K` is **disintegrated** (non-special in the sense of
Ritt and Medvedev–Scanlon) if `d := f.natDegree ≥ 2` and `f` is not linearly conjugate over `K`
to the monomial `X ^ d` or to either signed monic Chebyshev polynomial
`± Polynomial.Chebyshev.C K d`. -/
def IsDisintegrated {K : Type*} [Field K] (f : K[X]) : Prop :=
  2 ≤ f.natDegree ∧
    ¬ IsLinearlyConjugate f (Polynomial.X ^ f.natDegree) ∧
    ¬ IsLinearlyConjugate f (Polynomial.Chebyshev.C K f.natDegree) ∧
    ¬ IsLinearlyConjugate f (-Polynomial.Chebyshev.C K f.natDegree)

/-- A polynomial `g : K[X]` is a **positive iterate of a disintegrated polynomial** if
`g = f.comp^[k] Polynomial.X` for some disintegrated polynomial `f : K[X]` and some `k > 0`. -/
def IsIterateOfDisintegrated {K : Type*} [Field K] (g : K[X]) : Prop :=
  ∃ (f : K[X]) (k : ℕ), 0 < k ∧ IsDisintegrated f ∧ g = f.comp^[k] Polynomial.X

/-- Polynomials `f, g : R[X]` share a **common positive iterate** if
`f.comp^[m] Polynomial.X = g.comp^[n] Polynomial.X` for some `m, n > 0`. -/
def HasCommonIterate {R : Type*} [Semiring R] (f g : R[X]) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ f.comp^[m] Polynomial.X = g.comp^[n] Polynomial.X

/-- The dynamical pullback `R`-algebra endomorphism of `MvPolynomial (Fin (n + 1)) R` sending
`X 0 ↦ f₀(X 0)` and `X i.succ ↦ (g i)(X i.succ)` for each `i : Fin n`. -/
noncomputable def dynPullback {R : Type*} [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval
    (Fin.cons (Polynomial.aeval (MvPolynomial.X 0) f₀)
      (fun i ↦ Polynomial.aeval (MvPolynomial.X i.succ) (g i)))

/-- A polynomial `P : MvPolynomial (Fin (n + 1)) R` defines an **invariant hypersurface** for the
split polynomial self-map `(f₀, g₁, ..., gₙ)` if `P` is irreducible and divides its dynamical
pullback `dynPullback f₀ g P`. -/
def IsInvariantHypersurface {R : Type*} [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) (P : MvPolynomial (Fin (n + 1)) R) : Prop :=
  Irreducible P ∧ P ∣ dynPullback f₀ g P

/-- **Medvedev–Scanlon–Pakovich Invariant Hypersurface Parametrization Theorem** (A. Medvedev and
T. Scanlon, *Invariant varieties for polynomial dynamical systems*, Ann. of Math. (2) **179**
(2014), no. 1, 81–177, Theorem 2.30, Proposition 2.34, and Theorem 6.24,
`doi:10.4007/annals.2014.179.1.2`; F. Pakovich, *Polynomial semiconjugacies, decompositions of
iterations, and invariant curves*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) **17** (2017), no. 4,
1417–1446, Theorem 1.1, `doi:10.2422/2036-2145.201507_006`): over an algebraically closed field
`K` of characteristic zero, if `d ≥ 2`, `g₁, ..., gₙ : K[X]` are positive iterates of
disintegrated polynomials of common degree `d`, and `P : MvPolynomial (Fin (n + 1)) K` defines an
irreducible invariant hypersurface for `(X ^ d, g₁, ..., gₙ)` involving at least two variables
(`2 ≤ P.vars.card`), then `P` depends on precisely two tail variables `X i.succ, X j.succ`
(necessarily distinct since `2 ≤ P.vars.card`) and the plane curve `V(P) ⊂ 𝔸²` admits a
polynomial semi-conjugacy parametrization `(u, v) : K[X] × K[X]` over a polynomial `h : K[X]`
with `1 ≤ u.natDegree`, `1 ≤ v.natDegree`, `(g i).comp u = u.comp h`, `(g j).comp v = v.comp h`,
and `P(u, v) = 0`; moreover, whenever `g i` and `g j` share a common positive iterate, one of
`u.natDegree`, `v.natDegree` divides the other. -/
@[eval_problem]
theorem medvedev_scanlon_invariant_hypersurface_param
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n d : ℕ} {g : Fin n → Polynomial K} {P : MvPolynomial (Fin (n + 1)) K}
    (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d ∧ IsIterateOfDisintegrated (g i))
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) g P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ i j : Fin n, P.vars = {i.succ, j.succ} ∧
      ∃ h u v : Polynomial K,
        1 ≤ u.natDegree ∧ 1 ≤ v.natDegree ∧
        (g i).comp u = u.comp h ∧ (g j).comp v = v.comp h ∧
        MvPolynomial.aeval
          (fun k ↦ if k = i.succ then u else if k = j.succ then v else 0) P = 0 ∧
        (HasCommonIterate (g i) (g j) →
          u.natDegree ∣ v.natDegree ∨ v.natDegree ∣ u.natDegree) := by
  sorry

end LeanEval.Dynamics.MedvedevScanlonInvariantHypersurface
