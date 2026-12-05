import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.PontryaginDual
import TauCeti.RepresentationTheory.Compact.Haar
import EvalTools.Markers

/-!
# Harper's Steinhaus First-Moment Bounds

A Steinhaus random multiplicative function $f : \mathbb{N}_+ \to \mathbb{C}$ is completely
multiplicative with $(f(p))_{p \text{ prime}}$ independent and uniformly distributed on the unit
circle $\mathbb{T} \subset \mathbb{C}$. Equivalently, via the Bohr correspondence on the countable
polytorus $\mathbb{T}^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Circle})$ equipped with its
normalized Haar probability measure $\mu = \mathrm{TauCeti.haarProb}(\mathbb{N} \to \mathrm{Circle})$,
each positive integer $n$ corresponds to the continuous monomial character
$$\chi_n(z) = \prod_{k \ge 0} z_k^{v_{p_k}(n)} \in \widehat{\mathbb{T}^{\mathbb{N}}},$$
where $p_0 < p_1 < \dots$ enumerates the rational primes, and the first absolute moment of the
partial sum up to $x$ is
$$M_1(x) = \int_{\mathbb{T}^{\mathbb{N}}} \left|\sum_{1 \le n \le \lfloor x \rfloor} \chi_n(z)\right| d\mu(z).$$

Resolving a conjecture of Helson (2010) on better-than-squareroot cancellation, A. J. Harper
(*Forum Math. Pi* **8** (2020), e1, Theorem 1) proved that $M_1(x)$ has exact order
$\sqrt{x} / (\log \log x)^{1/4}$: there exist absolute constants $0 < c \le C$ such that for all
real $x \ge 16$,
$$c \frac{\sqrt{x}}{(\log \log x)^{1/4}} \le M_1(x) \le C \frac{\sqrt{x}}{(\log \log x)^{1/4}}.$$

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than
  squareroot cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8**
  (2020), e1, 95 pp., DOI: `10.1017/fmp.2019.7`.
-/

namespace LeanEval.NumberTheory.HarperSteinhausFirstMoment

open MeasureTheory
open scoped Real

/-- Strictly increasing $0$-indexed enumeration of the rational primes ($p_0 = 2, p_1 = 3, \dots$). -/
noncomputable def nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

/-- Finitely supported prime-exponent valuation vector $k \mapsto v_{p_k}(n) \in \mathbb{Z}$
associated to a natural number `n` (sending both `0` and `1` to `0`). -/
noncomputable def primeExpFinsupp (n : ℕ) : ℕ →₀ ℤ :=
  (n.factorization.comapDomain nthPrime
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn).mapRange
    Int.ofNat rfl

/-- Finitely supported monomial character $\chi_e(z) = \prod_i z_i^{e_i}$ on the product torus
`ι → Circle`. -/
noncomputable def piCircleMonomial {ι : Type*} (e : ι →₀ ℤ) : PontryaginDual (ι → Circle) where
  toFun z := e.prod fun i k ↦ z i ^ k
  map_one' := by simp only [Finsupp.prod, Pi.one_apply, one_zpow, Finset.prod_const_one]
  map_mul' z₁ z₂ := by simp only [Finsupp.prod, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := by
    classical
    simp only [Finsupp.prod]
    have hfin : ∀ s : Finset ι, Continuous fun z : ι → Circle ↦ ∏ i ∈ s, z i ^ e i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_zpow (e a)).comp (continuous_apply a)).mul ih
    exact hfin e.support

/-- Steinhaus multiplicative character $\chi_n \in \widehat{\mathbb{T}^{\mathbb{N}}}$ sending
$z = (z_k)_{k \ge 0}$ to $\prod_{k \ge 0} z_k^{v_{p_k}(n)}$. -/
noncomputable def steinhausChar (n : ℕ) : PontryaginDual (ℕ → Circle) :=
  piCircleMonomial (primeExpFinsupp n)

/-- Steinhaus first absolute moment
$M_1(J) = \int_{\mathbb{T}^{\mathbb{N}}} \|\sum_{n \in J} \chi_n(z)\|\,d\mu(z)$ over a finite
subset $J \subseteq \mathbb{N}$. -/
noncomputable def steinhausFirstMoment (J : Finset ℕ) : ℝ :=
  ∫ z : ℕ → Circle, ‖∑ n ∈ J, (steinhausChar n z : ℂ)‖ ∂TauCeti.haarProb (ℕ → Circle)

/-- Full-interval Steinhaus first moment $M_1(x) = M_1(\{n \in \mathbb{N}_+ : n \le x\})$. -/
noncomputable def steinhausIntervalMoment (x : ℝ) : ℝ :=
  steinhausFirstMoment (Finset.Icc 1 ⌊x⌋₊)

/-- **Harper's Steinhaus First-Moment Bounds** (A. J. Harper, *Forum Math. Pi* **8** (2020), e1):
there exist absolute constants $0 < c \le C$ such that for all real $x \ge 16$,
$$c \frac{\sqrt{x}}{(\log\log x)^{1/4}} \le M_1(x) \le C \frac{\sqrt{x}}{(\log\log x)^{1/4}}.$$ -/
@[eval_problem]
theorem harper_steinhaus_first_moment_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 16 ≤ x →
      c * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) ≤ steinhausIntervalMoment x ∧
        steinhausIntervalMoment x ≤ C * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := by
  sorry

end LeanEval.NumberTheory.HarperSteinhausFirstMoment
