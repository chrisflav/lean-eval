import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.SInteger
import EvalTools.Markers

/-!
# Ghioca–Tucker–Zieve $S$-integral polynomial curve decomposition theorem

Let $K$ be a number field with ring of integers $\mathcal{O}_K$. For any finite set $S$ of nonzero
prime ideals of $\mathcal{O}_K$ (`IsDedekindDomain.HeightOneSpectrum (𝓞 K)`), let
$\mathcal{O}_{K, S} \le K$ denote the ring of $S$-integers (`Set.integer`). Given polynomials
$F, G \in K[X]$ of equal degree $\deg(F) = \deg(G) > 1$ such that the separated-variable equation
$F(x) = G(y)$ admits infinitely many solutions $(x, y) \in \mathcal{O}_{K, S}^2$, the
**Ghioca–Tucker–Zieve $S$-integral curve decomposition theorem** (Ghioca–Tucker–Zieve 2008,
Corollary 2.2, building on Siegel's theorem and Bilu–Tichy 2000) asserts that there exists a finite
set $\mathcal{H} \subset \overline{K}[X]$, depending only on $K$ (and independent of $S$, $F$, and
$G$), such that $(F, G)$ decomposes over $\overline{K}$ with some inner factor $H \in \mathcal{H}$:
there exist $E, a, b, c \in \overline{K}[X]$ with $\deg(a) = \deg(b) = \deg(c) = 1$ such that
$$F_{\overline{K}} = (E \circ H) \circ a \qquad \text{and} \qquad
  G_{\overline{K}} = ((E \circ c) \circ H) \circ b.$$

The equal-degree hypothesis $\deg(F) = \deg(G)$ is essential (for instance, $x^2 = y^3$ has
infinitely many integral solutions $(n^3, n^2)$ over $\mathbb{Q}$ yet admits no such decomposition).

## Main definitions

* `LeanEval.Dynamics.GhiocaTuckerZieveSIntegralDecomp.IsGTZDecomposableWith`: polynomial
  decomposition $F_L = (E \circ H) \circ a$ and $G_L = ((E \circ c) \circ H) \circ b$ over a field
  extension $L / K$ with linear $a, b, c \in L[X]$.

## Main results

* `LeanEval.Dynamics.GhiocaTuckerZieveSIntegralDecomp.ghioca_tucker_zieve_s_integral_decomp`:
  the Ghioca–Tucker–Zieve $S$-integral curve decomposition theorem over algebraic closures of number
  fields.

## References

* D. Ghioca, T. J. Tucker, and M. E. Zieve, *Intersections of polynomial orbits, and a dynamical
  Mordell–Lang conjecture*, Invent. Math. **171** (2008), no. 2, 463–483, Corollary 2.2
  (DOI: `10.1007/s00222-007-0087-5`).
* Yu. Bilu and R. F. Tichy, *The Diophantine equation $f(x) = g(y)$*, Acta Arith. **95** (2000),
  no. 3, 261–288, Theorem 1.1 (DOI: `10.4064/aa-95-3-261-288`).
-/

open Polynomial
open scoped NumberField Polynomial

namespace LeanEval.Dynamics.GhiocaTuckerZieveSIntegralDecomp

/-- Two polynomials `F, G : K[X]` are **Ghioca–Tucker–Zieve decomposable** over an extension
field `L / K` with inner polynomial `H : L[X]` if there exist `E, a, b, c : L[X]` with
`a.natDegree = 1`, `b.natDegree = 1`, and `c.natDegree = 1` such that
`F_L = (E ∘ H) ∘ a` and `G_L = ((E ∘ c) ∘ H) ∘ b`. -/
def IsGTZDecomposableWith {K : Type*} (L : Type*) [Field K] [Field L] [Algebra K L]
    (F G : K[X]) (H : L[X]) : Prop :=
  ∃ E a b c : L[X],
    a.natDegree = 1 ∧ b.natDegree = 1 ∧ c.natDegree = 1 ∧
      F.map (algebraMap K L) = (E.comp H).comp a ∧
      G.map (algebraMap K L) = ((E.comp c).comp H).comp b

/-- **Ghioca–Tucker–Zieve $S$-integral polynomial curve decomposition theorem**
(Ghioca–Tucker–Zieve 2008, *Invent. Math.* **171**(2), Corollary 2.2; proved via Siegel's theorem
and Bilu–Tichy 2000, *Acta Arith.* **95**(3), Theorem 1.1): for every number field `K`, there
exists a finite set `ℋ : Finset (AlgebraicClosure K)[X]` depending only on `K` such that for every
finite set `S` of nonzero prime ideals of `𝓞 K` and all polynomials `F, G : K[X]` with
`1 < F.natDegree` and `F.natDegree = G.natDegree`, if the equation `F(x) = G(y)` has infinitely
many solutions `(x, y)` in the ring of `S`-integers `(S : Set _).integer K`, then `(F, G)` is
Ghioca–Tucker–Zieve decomposable over `AlgebraicClosure K` with some `H ∈ ℋ`. -/
@[eval_problem]
theorem ghioca_tucker_zieve_s_integral_decomp (K : Type*) [Field K] [NumberField K] :
    ∃ ℋ : Finset (AlgebraicClosure K)[X],
      ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (F G : K[X]),
        1 < F.natDegree → F.natDegree = G.natDegree →
        {p : K × K | p.1 ∈ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K ∧
          p.2 ∈ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K ∧
          F.eval p.1 = G.eval p.2}.Infinite →
        ∃ H ∈ ℋ, IsGTZDecomposableWith (AlgebraicClosure K) F G H := by
  sorry

end LeanEval.Dynamics.GhiocaTuckerZieveSIntegralDecomp
