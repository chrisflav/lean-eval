import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import EvalTools.Markers

/-!
# Complemented-Subspace Dichotomy for Unique-Unconditional-Basis $c_0$-Direct Sums

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) and let $E$ be a Banach space over
$\mathbb{K}$ having a unique normalized unconditional Schauder basis up to equivalence
(`HasUniqueUnconditionalBasis 𝕜 E`). For every normalized unconditional Schauder basis $b$ of $E$,
consider the initial-span $c_0$-direct sum
$$X(b) = \Bigl(\bigoplus_{n=0}^{\infty} \mathrm{span}_{\mathbb{K}}\{b_0, \dots, b_n\}\Bigr)_{c_0}$$
(`c0InitSum b`). Then every closed, topologically complemented, infinite-dimensional subspace $W$
of $X(b)$ is topologically $\mathbb{K}$-linearly isomorphic either to $c_0(\mathbb{N}, \mathbb{K})$
(`C₀(ℕ, 𝕜)`) or to $X(b)$.

By the Lindenstrauss–Zippin classification (1969, Theorem 1.1), $E$ is isomorphic to $c_0$,
$\ell_1$, or $\ell_2$ with $b$ equivalent to the canonical unit-vector basis, so $X(b)$ is
isomorphic to $c_0$, $(\bigoplus_{n=1}^{\infty} \ell_1^n)_{c_0}$, or
$(\bigoplus_{n=1}^{\infty} \ell_2^n)_{c_0}$. In all three cases the complemented-subspace
dichotomy holds by Pełczyński (1960, Theorem 1), Casazza–Kottman–Lin (1977, Theorems 8 and 11),
and Bourgain–Casazza–Lindenstrauss–Tzafriri (1985, §8).

## Main definitions

- `c0DirectSum`: the $c_0$-direct sum of a family of normed spaces as a submodule of `lp X ∞`.
- `initSubspace`: the $n$-th initial span $\mathrm{span}_{\mathbb{K}}\{b_0, \dots, b_n\}$ of an
  unconditional Schauder basis `b`.
- `c0InitSum`: the initial-span $c_0$-direct sum `c0DirectSum 𝕜 (fun n ↦ initSubspace b n)`.
- `IsNormalized`, `EquivalentBases`, `HasUniqueUnconditionalBasis`: normalized unconditional
  Schauder bases, basis equivalence, and uniqueness up to equivalence.

## References

* J. Lindenstrauss and M. Zippin, *Banach spaces with a unique unconditional basis*,
  *J. Funct. Anal.* **3** (1969), 115–125, Theorem 1.1; DOI `10.1016/0022-1236(69)90054-8`.
* A. Pełczyński, *Projections in certain Banach spaces*, *Studia Math.* **19** (1960), 209–228,
  Theorem 1; DOI `10.4064/sm-19-2-209-228`.
* P. G. Casazza, C. A. Kottman, and B.-L. Lin, *On some classes of primary Banach spaces*,
  *Canad. J. Math.* **29** (1977), 856–873, Theorems 8 and 11; DOI `10.4153/CJM-1977-088-7`.
* J. Bourgain, P. G. Casazza, J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a unique
  unconditional basis, up to permutation*, *Mem. Amer. Math. Soc.* **54** (1985), No. 322, §8;
  DOI `10.1090/memo/0322`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977/1996,
  Theorem 2.b.10; ISBN 978-3-540-60628-4, DOI `10.1007/978-3-662-53294-2`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016,
  Theorem 7.3.1; ISBN 978-3-319-31555-3, DOI `10.1007/978-3-319-31557-7`.
-/

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace LeanEval.Analysis.C0InitSumComplementedDichotomy

/-- The **$c_0$-direct sum** $(\bigoplus_{i \in \iota} X_i)_{c_0}$ of a family of normed
`𝕜`-vector spaces, realized as the submodule of `lp X ∞` consisting of bounded families whose
coordinate norms tend to `0` along `Filter.cofinite`. -/
def c0DirectSum (𝕜 : Type*) {ι : Type*} (X : ι → Type*)
    [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    Submodule 𝕜 (lp X ∞) where
  carrier := {x : lp X ∞ | Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0)}
  zero_mem' := by simpa using tendsto_const_nhds
  add_mem' {x y} hx hy := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by simpa using norm_add_le (x i) (y i)) (by simpa using hx.add hy)
  smul_mem' c {x} hx := by
    simpa only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_zero] using
      hx.const_mul ‖c‖

/-- The `n`-th initial finite-dimensional span $\mathrm{span}_{\mathbb{K}}\{b_0, \dots, b_n\}$
of an `ℕ`-indexed unconditional Schauder basis `b`. -/
def initSubspace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : UnconditionalSchauderBasis ℕ 𝕜 E) (n : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (b '' Set.Iic n)

/-- The initial-span $c_0$-direct sum
$(\bigoplus_{n=0}^{\infty} \mathrm{span}_{\mathbb{K}}\{b_0, \dots, b_n\})_{c_0}$ associated to
an `ℕ`-indexed unconditional Schauder basis `b`. -/
def c0InitSum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : UnconditionalSchauderBasis ℕ 𝕜 E) :
    Submodule 𝕜 (lp (fun n : ℕ ↦ initSubspace b n) ∞) :=
  c0DirectSum 𝕜 (fun n : ℕ ↦ initSubspace b n)

/-- An `ℕ`-indexed unconditional Schauder basis `b` is *normalized* if every basis vector has
norm `1`. -/
def IsNormalized {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : UnconditionalSchauderBasis ℕ 𝕜 E) : Prop :=
  ∀ n : ℕ, ‖b n‖ = 1

/-- Two `ℕ`-indexed unconditional Schauder bases `b₁, b₂` of `E` are *equivalent* if there is a
topological `𝕜`-linear automorphism `T : E ≃L[𝕜] E` sending `b₁ n` to `b₂ n` for every `n : ℕ`. -/
def EquivalentBases {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b₁ b₂ : UnconditionalSchauderBasis ℕ 𝕜 E) : Prop :=
  ∃ T : E ≃L[𝕜] E, ∀ n : ℕ, T (b₁ n) = b₂ n

/-- A normed space `E` over `𝕜` has a *unique normalized unconditional basis* (up to equivalence)
if it admits at least one normalized `ℕ`-indexed unconditional Schauder basis and every two
normalized `ℕ`-indexed unconditional Schauder bases of `E` are equivalent. -/
def HasUniqueUnconditionalBasis (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  (∃ b : UnconditionalSchauderBasis ℕ 𝕜 E, IsNormalized b) ∧
    ∀ b₁ b₂ : UnconditionalSchauderBasis ℕ 𝕜 E,
      IsNormalized b₁ → IsNormalized b₂ → EquivalentBases b₁ b₂

/-- **Unified Complemented-Subspace Dichotomy for Unique-Unconditional-Basis $c_0$-Direct Sums.**
Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) and let `E` be a Banach space over
`𝕜` having a unique normalized unconditional Schauder basis up to equivalence
(`HasUniqueUnconditionalBasis 𝕜 E`). For every normalized unconditional Schauder basis `b` of `E`,
every closed, topologically complemented, infinite-dimensional subspace `W` of the initial-span
$c_0$-direct sum `c0InitSum b` ($(\bigoplus_{n=0}^\infty \mathrm{span}_{\mathbb{K}}
\{b_0, \dots, b_n\})_{c_0}$) is topologically `𝕜`-linearly isomorphic either to `C₀(ℕ, 𝕜)` or to
`c0InitSum b`.

References:
* J. Lindenstrauss and M. Zippin, *Banach spaces with a unique unconditional basis*,
  *J. Funct. Anal.* **3** (1969), 115–125, Theorem 1.1; DOI `10.1016/0022-1236(69)90054-8`.
* A. Pełczyński, *Projections in certain Banach spaces*, *Studia Math.* **19** (1960), 209–228,
  Theorem 1; DOI `10.4064/sm-19-2-209-228`.
* P. G. Casazza, C. A. Kottman, and B.-L. Lin, *On some classes of primary Banach spaces*,
  *Canad. J. Math.* **29** (1977), 856–873, Theorems 8 and 11; DOI `10.4153/CJM-1977-088-7`.
* J. Bourgain, P. G. Casazza, J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a unique
  unconditional basis, up to permutation*, *Mem. Amer. Math. Soc.* **54** (1985), No. 322, §8;
  DOI `10.1090/memo/0322`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977/1996,
  Theorem 2.b.10; ISBN 978-3-540-60628-4, DOI `10.1007/978-3-662-53294-2`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016,
  Theorem 7.3.1; ISBN 978-3-319-31555-3, DOI `10.1007/978-3-319-31557-7`. -/
@[eval_problem]
theorem c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E]
    (huniq : HasUniqueUnconditionalBasis 𝕜 E)
    (b : UnconditionalSchauderBasis ℕ 𝕜 E) (hb : IsNormalized b)
    (W : Submodule 𝕜 (c0InitSum b)) (hW : W.ClosedComplemented) (hinf : ¬ FiniteDimensional 𝕜 W) :
    Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0InitSum b) := by
  sorry

end LeanEval.Analysis.C0InitSumComplementedDichotomy
