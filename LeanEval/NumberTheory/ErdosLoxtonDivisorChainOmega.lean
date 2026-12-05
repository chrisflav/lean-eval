import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Multiset.Sort
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import EvalTools.Markers

/-!
# Erdős–Loxton $\Omega$-Theorem for Distinct Divisor-Chain Partition Sums

A *distinct divisor-chain partition* of a natural number $n$ is a partition of $n$ into pairwise
distinct positive integers $a_1 > a_2 > \dots > a_r$ such that $a_{i+1} \mid a_i$ for every
$1 \le i < r$. Let $a(n)$ denote the number of distinct divisor-chain partitions of $n$, and let
$$A(x) = \sum_{1 \le n \le \lfloor x \rfloor} a(n)$$
be its summatory function.

Erdős and Loxton (1979, Theorem 2) showed that $A(x) \sim c_0 x^\rho$ for a positive constant
$c_0 > 0$, where $\rho \approx 1.728647$ is Kalmár's constant (the unique real solution $\rho > 1$
to $\zeta(\rho) = 2$), and proved the accompanying $\Omega$-theorem that no power-saving error
term $O(x^{\rho - \varepsilon})$ with $\varepsilon > 0$ can hold for $A(x) - c x^\rho$ for any
real constant $c$.

## References

- P. Erdős and J. H. Loxton, *Some problems in partitio numerorum*,
  J. Austral. Math. Soc. Ser. A 27 (1979), no. 3, 319–331
  (DOI: 10.1017/S144678870001243X), Theorem 2.
-/

namespace LeanEval.NumberTheory.ErdosLoxtonDivisorChainOmega

open Filter Finset Set
open scoped Topology

/-- A partition `p : Nat.Partition n` is a *divisor-chain partition* if its parts sorted in
descending order `a₁ ≥ a₂ ≥ ... ≥ aᵣ` satisfy `aᵢ₊₁ ∣ aᵢ` at every step. -/
def IsDivisorChain {n : ℕ} (p : Nat.Partition n) : Prop :=
  (p.parts.sort (· ≥ ·)).IsChain fun a b ↦ b ∣ a

/-- A partition `p : Nat.Partition n` is a *distinct divisor-chain partition* if its parts are
pairwise distinct and form a divisor chain. -/
def IsDistinctDivisorChain {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.Nodup ∧ IsDivisorChain p

/-- The number `a(n)` of distinct divisor-chain partitions of `n : ℕ`. -/
noncomputable def distinctDivisorChainCount (n : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter (IsDistinctDivisorChain (n := n))).card

/-- The partial sum `A(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} a(n)` of distinct divisor-chain partition counts. -/
noncomputable def distinctDivisorChainSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (distinctDivisorChainCount n : ℝ)

/-- There exists a unique real number `ρ > 1` such that `riemannZeta (ρ : ℂ) = 2`. -/
theorem existsUnique_riemannZeta_eq_two_gt_one :
    ∃! ρ : ℝ, 1 < ρ ∧ riemannZeta (ρ : ℂ) = 2 := by
  have hmul : Tendsto (fun x : ℝ ↦ (x - 1) * (riemannZeta (x : ℂ)).re) (𝓝[>] 1) (𝓝 1) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      TauCeti.tendsto_sub_one_mul_riemannZeta_nhdsGT
    refine hre.congr fun x ↦ ?_
    simp [Complex.mul_re]
  obtain ⟨a, ha_mul, ha_mem⟩ :=
    ((hmul.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 5 / 4))).exists
  have ha1 : 1 < a := ha_mem.1
  have ha2 : a ≤ 2 := by linarith [ha_mem.2]
  have ha_ge : 2 ≤ (riemannZeta (a : ℂ)).re := by
    have : 1 / 2 < (a - 1) * (riemannZeta (a : ℂ)).re := ha_mul
    nlinarith [ha_mem.1, ha_mem.2]
  have hcont : ContinuousOn (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) (Icc a 2) := fun s hs ↦ by
    have hs1 : (s : ℂ) ≠ 1 := fun h ↦ by linarith [hs.1, Complex.ofReal_inj.mp h]
    exact (Complex.continuous_re.continuousAt.comp
      ((differentiableAt_riemannZeta hs1).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have h2_le : (riemannZeta ((2 : ℝ) : ℂ)).re ≤ 2 :=
    TauCeti.riemannZeta_re_le_two (by norm_num)
  obtain ⟨ρ, hρ_mem, hρ_re⟩ := intermediate_value_Icc' ha2 hcont ⟨h2_le, ha_ge⟩
  dsimp only at hρ_re
  have hρ1 : 1 < ρ := ha1.trans_le hρ_mem.1
  have hρ_eq : riemannZeta (ρ : ℂ) = 2 := by
    rw [← TauCeti.ofReal_riemannZeta_ofReal_re ρ, hρ_re]
    norm_num
  refine ⟨ρ, ⟨hρ1, hρ_eq⟩, fun y ⟨hy1, hy_eq⟩ ↦ ?_⟩
  exact TauCeti.strictAntiOn_riemannZeta_re.injOn hy1 hρ1 (by rw [hy_eq, hρ_eq])

/-- **Kalmár's constant**: the unique real number `ρ > 1` solving `ζ(ρ) = 2`. -/
noncomputable def kalmarConstant : ℝ :=
  Classical.choose existsUnique_riemannZeta_eq_two_gt_one.exists

/-- Kalmár's constant satisfies `1 < kalmarConstant`. -/
theorem one_lt_kalmarConstant : 1 < kalmarConstant :=
  (Classical.choose_spec existsUnique_riemannZeta_eq_two_gt_one.exists).1

/-- Kalmár's constant solves `ζ(kalmarConstant) = 2`. -/
theorem riemannZeta_kalmarConstant : riemannZeta (kalmarConstant : ℂ) = 2 :=
  (Classical.choose_spec existsUnique_riemannZeta_eq_two_gt_one.exists).2

/-- **Erdős–Loxton $\Omega$-theorem for distinct divisor-chain partition sums**
(P. Erdős and J. H. Loxton, *Some problems in partitio numerorum*, J. Austral. Math. Soc. Ser. A
27 (1979), 319–331, Theorem 2): for every `c : ℝ`, there does not exist `ε > 0` such that
`A(x) - c * x ^ ρ =O[atTop] fun x ↦ x ^ (ρ - ε)`, where `ρ = kalmarConstant`. -/
@[eval_problem]
theorem erdos_loxton_divisor_chain_omega (c : ℝ) :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      (fun x : ℝ ↦ distinctDivisorChainSum x - c * x ^ kalmarConstant) =O[atTop]
        fun x : ℝ ↦ x ^ (kalmarConstant - ε) := by
  sorry

end LeanEval.NumberTheory.ErdosLoxtonDivisorChainOmega
