import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Totient
import EvalTools.Markers

/-!
# Maynard's Dense Prime Clusters Theorem

This module formalizes James Maynard's sieve theorem for dense clusters of primes in well-distributed
subsets of integers: for any real $\alpha > 0$, $\theta \in (0, 1)$, and $C_H \ge 0$, there exist
constants $C, c > 0$ depending only on $\alpha, \theta, C_H$ such that for any real $x \ge 2$,
integer $1 \le B \le x^\alpha$, subset $A \subseteq \mathbb{Z}$, set of primes $P \subseteq \mathbb{P}$,
and pairwise distinct admissible family of $k$ linear forms $L_i(n) = u_i n + v_i$ with
$C \le k \le (\log x)^\alpha$, $1 \le u_i \le x^\alpha$, and $0 \le v_i \le x^\alpha$ satisfying
Maynard's three-part well-distribution hypothesis `IsMaynardWellDistributed C_H A P k u v B x θ`,
whenever $\delta > (\log k)^{-1}$ satisfies the average weighted prime density lower bound
\[
  \delta \frac{\mathcal{A}[x]}{\log x}
    \le \frac{1}{k} \frac{\varphi(B)}{B}
        \sum_{i = 0}^{k - 1} \frac{\varphi(u_i)}{u_i} \mathcal{P}_{L_i, \mathcal{A}}[x],
\]
at least $c \mathcal{A}[x] / ((\log x)^k e^{C k})$ integers $n \in A \cap [x, 2x)$ attain at least
$C^{-1} \delta \log k$ distinct values in $P$ among $L_0(n), \dots, L_{k - 1}(n)$.

Reference: J. Maynard, *Dense clusters of primes in subsets*, Compos. Math. **152** (2016),
no. 7, 1517–1554, Theorem 3.1. <https://doi.org/10.1112/s0010437x16007296>
-/

namespace LeanEval.NumberTheory.MaynardDenseClusters

/-- A family of $k$ integer linear forms $L_i(n) = u_i n + v_i$ is admissible if $1 \le u_i$ for
every $i : \mathrm{Fin}\,k$ and for every prime $p \in \mathbb{N}$ there exists $m \in \mathbb{Z}$
such that $p \nmid (u_i m + v_i)$ for all $i : \mathrm{Fin}\,k$. -/
def IsAdmissibleLinearForms (k : ℕ) (u v : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, 1 ≤ u i) ∧ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ u i * m + v i)

/-- The linear-form Euler totient ratio $\varphi_u(q) = \varphi(q u) / \varphi(u)$ governing the
number of residue classes $a \pmod q$ with $\gcd(u a + v, q) = 1$ when $\gcd(u, v) = 1$. -/
def linearFormTotient (u q : ℕ) : ℕ := (q * u).totient / u.totient

/-- The finite set of integers $n \in A$ lying in the half-open dyadic interval $[x, 2x)$,
realized as `(Finset.Ico ⌈x⌉ ⌈2 * x⌉).filter (· ∈ A)`. -/
noncomputable def dyadicFinset (A : Set ℤ) (x : ℝ) : Finset ℤ := by
  classical exact (Finset.Ico ⌈x⌉ ⌈2 * x⌉).filter (· ∈ A)

/-- Dyadic counting function $\mathcal{A}[x] = \#\{n \in A : x \le n < 2x\}$. -/
noncomputable def dyadicCount (A : Set ℤ) (x : ℝ) : ℕ := (dyadicFinset A x).card

/-- Dyadic arithmetic-progression counting function
$\mathcal{A}[x; q, a] = \#\{n \in A : x \le n < 2x,\; n \equiv a \pmod q\}$. -/
noncomputable def dyadicModCount (A : Set ℤ) (x : ℝ) (q : ℕ) (a : ℤ) : ℕ :=
  ((dyadicFinset A x).filter (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)])).card

/-- Prime-value counting function
$\mathcal{P}_{L, \mathcal{A}}[x] = \#\{n \in A : x \le n < 2x,\; u n + v \in P\}$ for the affine
linear form $L(n) = u n + v$. -/
noncomputable def linearFormPrimeCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ) : ℕ := by
  classical
  exact ((dyadicFinset A x).filter (fun n : ℤ ↦ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))).card

/-- Arithmetic-progression prime-value counting function
$\mathcal{P}_{L, \mathcal{A}}[x; q, a] = \#\{n \in A : x \le n < 2x,\; n \equiv a \pmod q,\;
u n + v \in P\}$. -/
noncomputable def linearFormPrimeModCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ)
    (q : ℕ) (a : ℤ) : ℕ := by
  classical
  exact ((dyadicFinset A x).filter
    (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)] ∧ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))).card

/-- The finite set of distinct values in $\{u_0 n + v_0, \dots, u_{k - 1} n + v_{k - 1}\}$ that
belong to $P$ (cast to $\mathbb{Z}$). -/
noncomputable def primeClusterValues (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ)
    (n : ℤ) : Finset ℤ := by
  classical
  exact (Finset.univ.image (fun i : Fin k ↦ (u i : ℤ) * n + v i)).filter
    (fun m : ℤ ↦ ∃ p ∈ P, (p : ℤ) = m)

/-- Number of integers $n \in A \cap [x, 2x)$ for which at least $m$ distinct values among
$\{u_0 n + v_0, \dots, u_{k - 1} n + v_{k - 1}\}$ belong to $P$. -/
noncomputable def primeClusterCount (A : Set ℤ) (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ)
    (v : Fin k → ℤ) (x m : ℝ) : ℕ :=
  ((dyadicFinset A x).filter
    (fun n : ℤ ↦ m ≤ ((primeClusterValues P k u v n).card : ℝ))).card

/-- Maynard's three-part well-distribution hypothesis (Hypothesis 1 of Maynard 2016) for
$(\mathcal{A}, \mathcal{P}, \mathcal{L}, B, x, \theta)$ with implied constant $C_H$:
1. $\mathcal{A}$ has Bombieri--Vinogradov mean discrepancy at most
   $C_H \mathcal{A}[x] / (\log x)^{100 k^2}$ up to level $x^\theta$;
2. For each linear form $L_i(n) = u_i n + v_i$, primes in $L_i(\mathcal{A}) \cap P$ have mean
   discrepancy at most $C_H \mathcal{P}_{L_i, \mathcal{A}}[x] / (\log x)^{100 k^2}$ over moduli
   $q \le x^\theta$ coprime to $B$ and residues $a < q$ with $\gcd(L_i(a), q) = 1$;
3. No arithmetic progression of modulus $q < x^\theta$ contains more than
   $C_H \mathcal{A}[x] / q$ elements of $\mathcal{A} \cap [x, 2x)$. -/
def IsMaynardWellDistributed (C_H : ℝ) (A : Set ℤ) (P : Set ℕ) (k : ℕ)
    (u : Fin k → ℕ) (v : Fin k → ℤ) (B : ℕ) (x θ : ℝ) : Prop :=
  (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      (((Finset.range q).sup fun a : ℕ ↦
        Real.toNNReal |(dyadicModCount A x q a : ℝ) -
          (dyadicCount A x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
    C_H * ((dyadicCount A x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
  (∀ i : Fin k,
    (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(linearFormPrimeModCount P (u i) (v i) A x q a : ℝ) -
            (linearFormPrimeCount P (u i) (v i) A x : ℝ) /
              (linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
      C_H * ((linearFormPrimeCount P (u i) (v i) A x : ℝ) /
        (Real.log x) ^ (100 * k ^ 2))) ∧
  (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ θ → ∀ a : ℤ,
    (dyadicModCount A x q a : ℝ) ≤ C_H * ((dyadicCount A x : ℝ) / (q : ℝ)))

/-- **Maynard's dense prime clusters theorem**: for $\alpha > 0$, $\theta \in (0, 1)$, and
$C_H \ge 0$, there exist constants $C, c > 0$ depending only on $\alpha, \theta, C_H$ such that
for any real $x \ge 2$, integer $1 \le B \le x^\alpha$, subset $A \subseteq \mathbb{Z}$, set of
primes $P \subseteq \mathbb{P}$, and pairwise distinct admissible family of $k$ linear forms
$L_i(n) = u_i n + v_i$ with $C \le k \le (\log x)^\alpha$, $1 \le u_i \le x^\alpha$, and
$0 \le v_i \le x^\alpha$ satisfying `IsMaynardWellDistributed C_H A P k u v B x θ`, whenever
$\delta > (\log k)^{-1}$ bounds the average weighted prime density below, at least
$c \mathcal{A}[x] / ((\log x)^k e^{C k})$ elements $n \in A \cap [x, 2x)$ attain at least
$C^{-1} \delta \log k$ distinct values in $P$.

Reference: J. Maynard, *Dense clusters of primes in subsets*, Compos. Math. **152** (2016),
no. 7, 1517–1554, Theorem 3.1. -/
@[eval_problem]
theorem maynard_dense_clusters
    {alpha theta C_H : ℝ} (halpha : 0 < alpha) (htheta_pos : 0 < theta)
    (htheta_lt : theta < 1) (hC_H : 0 ≤ C_H) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {x : ℝ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
        {u : Fin k → ℕ} {v : Fin k → ℤ},
        2 ≤ x →
        1 ≤ B → (B : ℝ) ≤ x ^ alpha →
        C ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ alpha →
        (∀ p ∈ P, p.Prime) →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ x ^ alpha ∧
          0 ≤ v i ∧ (v i : ℝ) ≤ x ^ alpha) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        IsAdmissibleLinearForms k (fun i ↦ (u i : ℤ)) v →
        IsMaynardWellDistributed C_H A P k u v B x theta →
        ∀ {delta : ℝ}, (Real.log (k : ℝ))⁻¹ < delta →
          delta * ((dyadicCount A x : ℝ) / Real.log x) ≤
            (1 / (k : ℝ)) * ((B.totient : ℝ) / (B : ℝ)) *
              ∑ i : Fin k, (((u i).totient : ℝ) / (u i : ℝ)) *
                (linearFormPrimeCount P (u i) (v i) A x : ℝ) →
          c * ((dyadicCount A x : ℝ) /
              ((Real.log x) ^ k * Real.exp (C * (k : ℝ)))) ≤
            (primeClusterCount A P k u v x (C⁻¹ * delta * Real.log (k : ℝ)) : ℝ) := by
  sorry

end LeanEval.NumberTheory.MaynardDenseClusters
