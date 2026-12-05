import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Dynamics.ForwardOrbit
import EvalTools.Markers

namespace LeanEval.Dynamics.GhiocaTuckerZieveCommonIterate

/-!
# Ghioca–Tucker–Zieve common-iterate theorem for polynomial orbits

Let $K$ be a field of characteristic zero, let $f, g \in K[X]$ be polynomials of degree at least
$2$, and let $x_0, y_0 \in K$. The **Ghioca–Tucker–Zieve common-iterate theorem** asserts that if
the forward orbits
$$\mathcal{O}_f(x_0) = \{f^{\circ n}(x_0) \mid n \in \mathbb{N}\} \quad \text{and} \quad
  \mathcal{O}_g(y_0) = \{g^{\circ n}(y_0) \mid n \in \mathbb{N}\}$$
have infinite intersection, then $f$ and $g$ share a nontrivial common compositional iterate:
there exist positive integers $r, s \ge 1$ such that $f^{\circ r} = g^{\circ s}$ in $K[X]$.

The equal-degree case ($\deg f = \deg g \ge 2$) was proved by Ghioca, Tucker, and Zieve (2008),
and the general case for arbitrary nonlinear polynomials was proved by Ghioca, Tucker, and Zieve
(2012). The characteristic-zero assumption and the nonlinearity conditions $\deg f > 1$ and
$\deg g > 1$ are all essential (for example, $f = 2X$ and $g = X + 1$ or $g = X^2$ over $\mathbb{Q}$
have orbits with infinite intersection yet share no common iterate).

The forward orbit $\mathcal{O}_f(x_0)$ is expressed directly using `Function.forwardOrbit` from
`TauCeti.Dynamics.ForwardOrbit`, and the $r$-th compositional iterate $f^{\circ r} \in K[X]$ is
expressed using Mathlib's `Polynomial.comp` iteration `f.comp^[r] X`.

## References

* D. Ghioca, T. J. Tucker, and M. E. Zieve, *Linear relations between polynomial orbits*,
  Duke Math. J. **161** (2012), no. 7, 1379–1410 (DOI: `10.1215/00127094-1598098`).
* D. Ghioca, T. J. Tucker, and M. E. Zieve, *Intersections of polynomial orbits, and a dynamical
  Mordell–Lang conjecture*, Invent. Math. **171** (2008), no. 2, 463–483
  (DOI: `10.1007/s00222-007-0087-5`).
-/

open Polynomial

/-- **Ghioca–Tucker–Zieve common-iterate theorem** (Ghioca–Tucker–Zieve 2012, *Duke Math. J.*
**161**(7), Theorem 1.1; equal-degree case in Ghioca–Tucker–Zieve 2008, *Invent. Math.*
**171**(2), Theorem 1.1): over any field `K` of characteristic zero, if two polynomials
`f, g : K[X]` of degree at least `2` have forward orbits `Function.forwardOrbit f.eval x₀` and
`Function.forwardOrbit g.eval y₀` with infinite intersection, then `f` and `g` share a nontrivial
common compositional iterate `f.comp^[r] X = g.comp^[s] X` with `1 ≤ r` and `1 ≤ s`. -/
@[eval_problem]
theorem ghioca_tucker_zieve_common_iterate
    {K : Type*} [Field K] [CharZero K]
    {f g : K[X]} (hf : 1 < f.natDegree) (hg : 1 < g.natDegree)
    {x₀ y₀ : K}
    (hinf : (Function.forwardOrbit f.eval x₀ ∩ Function.forwardOrbit g.eval y₀).Infinite) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ f.comp^[r] X = g.comp^[s] X := by
  sorry

end LeanEval.Dynamics.GhiocaTuckerZieveCommonIterate
