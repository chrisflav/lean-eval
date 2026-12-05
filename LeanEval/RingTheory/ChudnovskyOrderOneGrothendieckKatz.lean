import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Primitive
import EvalTools.Markers

/-!
# Chudnovsky–Chudnovsky Order-One Grothendieck–Katz Theorem

This file states the order-one linear case of the Grothendieck–Katz $p$-curvature conjecture,
proved by D. V. Chudnovsky and G. V. Chudnovsky (1985, Theorem 8.1):

If $f \in \mathbb{Q}\llbracket X \rrbracket$ is algebraic over $\mathbb{Q}[X]$ and the first-order
linear differential equation $y' = f y$ has zero $p$-curvature for all sufficiently large primes
$p$ (i.e., $f \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ and
$f^{(p - 1)} + f^p \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$), then the normalized fundamental
solution $y_f = \exp\bigl(\int_0^X f\bigr) \in 1 + X \mathbb{Q}\llbracket X \rrbracket$ is
algebraic over $\mathbb{Q}[X]$.

## References

* D. V. Chudnovsky and G. V. Chudnovsky, *Applications of Padé approximations to the Grothendieck
  conjecture on linear differential equations*, in *Number Theory (New York, 1983–84)*, Lecture
  Notes in Math. **1135**, Springer-Verlag, Berlin, 1985, pp. 52–100, Theorem 8.1,
  doi:10.1007/bfb0074601.
* N. M. Katz, *Algebraic solutions of differential equations ($p$-curvature and the Hodge
  filtration)*, *Invent. Math.* **18** (1972), 1–118, doi:10.1007/bf01389714.
* Y. André, *G-Functions and Geometry*, Aspects of Mathematics **E13**, Vieweg, Braunschweig,
  1989, doi:10.1007/978-3-663-14108-2.
-/

namespace LeanEval.RingTheory.ChudnovskyOrderOneGrothendieckKatz

open PowerSeries
open scoped Polynomial PowerSeries

/-- The subring $\mathbb{Z}_{(p)} = \{x \in \mathbb{Q} \mid \gcd(\mathrm{den}(x), p) = 1\}$ of
rational numbers whose reduced denominator is coprime to `p`. -/
def locSubring (p : ℕ) : Subring ℚ where
  carrier := {x : ℚ | x.den.Coprime p}
  mul_mem' {x y} hx hy := (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd x y)
  one_mem' := by change (1 : ℚ).den.Coprime p; simp
  add_mem' {x y} hx hy := (hx.mul_left hy).coprime_dvd_left (Rat.add_den_dvd x y)
  zero_mem' := by change (0 : ℚ).den.Coprime p; simp
  neg_mem' {x} hx := by change (-x).den.Coprime p; simpa using hx

/-- The normalized fundamental solution
$y_f = \exp\bigl(\int_0^X f\bigr) \in 1 + X \mathbb{Q}\llbracket X \rrbracket$
of the first-order homogeneous linear differential equation $y' = f y$, constructed from the
normalized formal antiderivative `PowerSeries.primitive`. -/
noncomputable def odeFundSol (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (exp ℚ).subst (primitive f)

/-- For $p \in \mathbb{N}$ and $f \in \mathbb{Q}\llbracket X \rrbracket$, the differential equation
$y' = f y$ has *zero $p$-curvature* if $f \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ and
$f^{(p - 1)} + f^p \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
def HasZeroPCurvature (p : ℕ) (f : ℚ⟦X⟧) : Prop :=
  (∀ n : ℕ, coeff n f ∈ locSubring p) ∧
    ∀ n : ℕ, ∃ z ∈ locSubring p, coeff n ((d⁄dX)^[p - 1] f + f ^ p) = (p : ℚ) * z

/-- **Chudnovsky–Chudnovsky order-one Grothendieck–Katz theorem**:
if $f \in \mathbb{Q}\llbracket X \rrbracket$ is algebraic over $\mathbb{Q}[X]$ and the first-order
differential equation $y' = f y$ has zero $p$-curvature for all sufficiently large primes $p$, then
the normalized fundamental solution $y_f = \exp\bigl(\int_0^X f\bigr)$ is algebraic over
$\mathbb{Q}[X]$. -/
@[eval_problem]
theorem chudnovsky_order_one {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f)
    (hcurv : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → HasZeroPCurvature p f) :
    IsAlgebraic ℚ[X] (odeFundSol f) := by
  sorry

end LeanEval.RingTheory.ChudnovskyOrderOneGrothendieckKatz
