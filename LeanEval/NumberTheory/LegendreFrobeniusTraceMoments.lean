import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import EvalTools.Markers

/-!
# Power Moments of Legendre Elliptic Frobenius Traces

This module states the Sato–Tate power-moment theorem for the Frobenius traces of the Legendre
family of elliptic curves $E_t : y^2 = x (x - 1) (x - t)$ over prime fields $\mathbb{F}_p$:
for every integer $m \ge 1$, as $p \to \infty$ over primes $p > 3$,
\[
  \sum_{t \in \mathbb{F}_p \setminus \{0, 1\}} a_p(t)^m =
  \begin{cases}
    o_m\bigl(p^{m/2 + 1}\bigr) & \text{if } m \text{ is odd}, \\
    C_{m/2}\, p^{m/2 + 1} + o_m\bigl(p^{m/2 + 1}\bigr) & \text{if } m \text{ is even},
  \end{cases}
\]
where $a_p(t) = p + 1 - \#E_t(\mathbb{F}_p)$ is the Frobenius trace
`(TauCeti.legendre t).frobeniusTrace` (equivalently
$-\sum_{x \in \mathbb{F}_p} \chi_{\mathbb{F}_p}(x(x - 1)(x - t))$ for odd $p$) and
$C_n = \frac{1}{n + 1}\binom{2n}{n}$ is the $n$-th Catalan number (`catalan`).

References:
- B. J. Birch, *How the Number of Points of an Elliptic Curve Over a Fixed Prime Field Varies*,
  *J. London Math. Soc.* **43** (1968), 57–60, DOI `10.1112/jlms/s1-43.1.57`.
- N. M. Katz, *Exponential Sums and Differential Equations*, Annals of Mathematics Studies
  **124**, Princeton University Press, 1990, DOI `10.1515/9781400882434`.
- K. Ono, H. Saad, and N. Saikia, *Distribution of values of Gaussian hypergeometric functions*,
  *Pure Appl. Math. Q.* **19** (2023), no. 1, 371–407, DOI `10.4310/pamq.2023.v19.n1.a14`.
-/

namespace LeanEval.NumberTheory.LegendreFrobeniusTraceMoments

/-- **Power-moment theorem for Legendre elliptic Frobenius traces**
(Birch 1968; Katz 1990; Ono–Saad–Saikia 2023): for every integer `m ≥ 1`, as `p → ∞` over
primes `p > 3`, the `m`-th power moment of the Frobenius trace `(TauCeti.legendre t).frobeniusTrace`
of the Legendre elliptic curve `y² = x (x - 1) (x - t)` over `t ∈ 𝔽_p \ {0, 1}` is
`o_m(p^{m/2 + 1})` when `m` is odd and `catalan (m / 2) * p^{m/2 + 1} + o_m(p^{m/2 + 1})` when
`m` is even. -/
@[eval_problem]
theorem legendre_frobeniusTrace_moment_isLittleO {m : ℕ} (hm : 1 ≤ m) :
    (Odd m →
      (fun p : ℕ ↦
        if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
            ((TauCeti.legendre t).frobeniusTrace : ℝ) ^ m
        else 0)
        =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
        (fun p : ℕ ↦ (p : ℝ) ^ ((m : ℝ) / 2 + 1))) ∧
    (Even m →
      (fun p : ℕ ↦
        (if hp : p.Prime then
          have : Fact p.Prime := ⟨hp⟩
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
            ((TauCeti.legendre t).frobeniusTrace : ℝ) ^ m
        else 0) - (catalan (m / 2) : ℝ) * (p : ℝ) ^ (m / 2 + 1))
        =o[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ 3 < p}]
        (fun p : ℕ ↦ (p : ℝ) ^ (m / 2 + 1))) := by
  sorry

end LeanEval.NumberTheory.LegendreFrobeniusTraceMoments
