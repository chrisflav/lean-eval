import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.Chebyshev.ResidueClass
import EvalTools.Markers

/-!
# Baker–Harman–Mikawa Averaged Brun–Titchmarsh Theorem

This module formalizes the combined Bombieri–Vinogradov, Bombieri–Friedlander–Iwaniec (1986),
Baker–Harman (1996), and Mikawa (2001) averaged Brun–Titchmarsh theorem on $(0, 1)$ with two-sided
prime progression equidistribution up to $x^{17/32}$ and upper profile integral
$\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1 / 2$.

For a dyadic modulus shell $\mathcal{D}(Q) = (\lfloor Q \rfloor_+, \lfloor 2Q \rfloor_+]$ and a
nonzero integer residue $a$, let $\mathcal{D}_a(Q) = \{m \in \mathcal{D}(Q) : \gcd(a, m) = 1\}$.
Using TauCeti's `Chebyshev.primeCountAP` for $\pi(x; m, a)$, there exist profile functions
$K_1, K_2 : \mathbb{R} \to \mathbb{R}$ with $0 < K_1(\theta) \le K_2(\theta)$ on $(0, 17/32)$,
$K_1$ antitone on $(0, 17/32)$, $K_2$ monotone on $(0, 1)$, $K_1(1/2) = K_2(1/2) = 1$, and
$\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1/2$, such that for every $\varepsilon \in (0, 1)$,
every nonzero $a \in \mathbb{Z}$, every compact subinterval $[\theta_0, \theta_1] \subseteq (0, 1)$,
and every $A > 0$, uniformly for sufficiently large $x$ and all $Q \in [x^{\theta_0}, x^{\theta_1}]$,
at most $O(Q (\log Q)^{-A})$ moduli $m \in \mathcal{D}_a(Q)$ fail the upper bound
$\pi(x; m, a) \le (1 + \varepsilon) K_2(\log Q / \log x) \pi(\lfloor x \rfloor_+) / \varphi(m)$
(and, when $\theta_1 < 17/32$, also the lower bound
$(1 - \varepsilon) K_1(\log Q / \log x) \pi(\lfloor x \rfloor_+) / \varphi(m) \le \pi(x; m, a)$).

References:
- E. Bombieri, *On the large sieve*, Mathematika **12** (1965), 201–225.
  <https://doi.org/10.1112/s0025579300005313>
- A. I. Vinogradov, *The density hypothesis for Dirichlet L-series*, Izv. Akad. Nauk SSSR Ser.
  Mat. **29** (1965), 903–934.
- E. Bombieri, J. B. Friedlander, and H. Iwaniec, *Primes in arithmetic progressions to large
  moduli*, Acta Math. **156** (1986), 203–251.
  <https://doi.org/10.1007/bf02399204>
- R. C. Baker and G. Harman, *The Brun–Titchmarsh theorem on average*, in *Analytic Number Theory*,
  Vol. 1, Progr. Math. **138**, Birkhäuser Boston, 1996, pp. 39–103, Theorem 1.
  <https://doi.org/10.1007/978-1-4612-4086-0_4>
- H. Mikawa, *On primes in arithmetic progressions*, Tsukuba J. Math. **25** (2001), 121–153,
  Theorem 1 and Proposition 2.
  <https://doi.org/10.21099/tkbjm/1496164216>
-/

namespace LeanEval.NumberTheory.BakerHarmanMikawaBrunTitchmarsh

open scoped Classical

/-- Finite dyadic modulus shell $\mathcal{D}(Q) = (\lfloor Q \rfloor_+, \lfloor 2Q \rfloor_+]$. -/
noncomputable def dyadicModuli (Q : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊

/-- Finite shell $\mathcal{D}_a(Q)$ of dyadic moduli $m \in \mathcal{D}(Q)$ coprime to $a$. -/
noncomputable def coprimeDyadicModuli (Q : ℝ) (a : ℤ) : Finset ℕ :=
  (dyadicModuli Q).filter (fun m : ℕ ↦ IsCoprime a (m : ℤ))

/-- Exceptional subset $\mathcal{E}(x, Q; a, c_1, c_2) \subseteq \mathcal{D}_a(Q)$ of coprime
moduli $m$ violating the two-sided progression band
$c_1 \pi(\lfloor x \rfloor_+) / \varphi(m) \le \pi(x; m, a) \le
c_2 \pi(\lfloor x \rfloor_+) / \varphi(m)$. -/
noncomputable def progressionBandExceptions (x Q : ℝ) (a : ℤ) (c₁ c₂ : ℝ) : Finset ℕ :=
  (coprimeDyadicModuli Q a).filter fun m : ℕ ↦
    ¬ (c₁ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient ≤
          (Chebyshev.primeCountAP m (a : ZMod m) x : ℝ) ∧
        (Chebyshev.primeCountAP m (a : ZMod m) x : ℝ) ≤
          c₂ * (Nat.primeCounting ⌊x⌋₊ : ℝ) / m.totient)

/-- **Baker–Harman–Mikawa averaged Brun–Titchmarsh theorem**: there exist profile functions
$K_1, K_2 : \mathbb{R} \to \mathbb{R}$ with $0 < K_1(\theta) \le K_2(\theta)$ on $(0, 17 / 32)$,
$K_1$ antitone on $(0, 17 / 32)$, $K_2$ monotone on $(0, 1)$, $K_1(1 / 2) = K_2(1 / 2) = 1$,
and $\int_{1/2}^{677/1000} K_2(\theta)\,d\theta < 1 / 2$, such that for every
$\varepsilon \in (0, 1)$, every nonzero residue $a \in \mathbb{Z}$, every compact exponent
subinterval $[\theta_0, \theta_1] \subseteq (0, 1)$, and every $A > 0$, uniformly for
sufficiently large $x$ and all $Q \in [x^{\theta_0}, x^{\theta_1}]$, at most
$O(Q (\log Q)^{-A})$ coprime moduli $m \in \mathcal{D}_a(Q)$ violate the upper progression bound
with $(1 + \varepsilon) K_2(\log Q / \log x)$ (and, whenever $\theta_1 < 17 / 32$, also the lower
progression bound with $(1 - \varepsilon) K_1(\log Q / \log x)$).

Combines Bombieri (1965), Vinogradov (1965), Bombieri–Friedlander–Iwaniec (1986),
Baker–Harman (1996, Theorem 1), and Mikawa (2001, Theorem 1 and Proposition 2). -/
@[eval_problem]
theorem bakerHarman_mikawa_brunTitchmarsh_on_average :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ ≤ K₂ θ) ∧
      AntitoneOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      MonotoneOn K₂ (Set.Ioo (0 : ℝ) 1) ∧
      K₁ (1 / 2) = 1 ∧
      K₂ (1 / 2) = 1 ∧
      (∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ) < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ a : ℤ, a ≠ 0 →
          ∀ θ₀ θ₁ A : ℝ, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 1 → 0 < A →
            ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ x Q : ℝ, X₀ ≤ x →
              x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
              ((progressionBandExceptions x Q a
                  (if θ₁ < 17 / 32 then (1 - ε) * K₁ (Real.log Q / Real.log x) else 0)
                  ((1 + ε) * K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
                C * Q * (Real.log Q) ^ (-A) := by
  sorry

end LeanEval.NumberTheory.BakerHarmanMikawaBrunTitchmarsh
