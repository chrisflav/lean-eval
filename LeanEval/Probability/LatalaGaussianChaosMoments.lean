import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Order.Partition.Finpartition
import Mathlib.Probability.Distributions.Gaussian.Real
import EvalTools.Markers

namespace LeanEval.Probability.LatalaGaussianChaosMoments

/-!
# Latała's Gaussian chaos moment inequality

Rafał Latała (*Ann. Probab.* **34** (2006), no. 6, 2315–2331, Theorem 1) established sharp
two-sided moment estimates for decoupled Gaussian chaoses of arbitrary order `q`. For every order
`q ≥ 2`, there exists a constant `L_q > 0` depending only on `q` such that for any shape
`n : Fin q → ℕ`, any real order-`q` tensor `a : (∀ r : Fin q, Fin (n r)) → ℝ`, and any `p ≥ 2`,
the decoupled Gaussian chaos

$$S(a) = \sum_{i_0, \dots, i_{q-1}} a_{i_0, \dots, i_{q-1}} g^{(0)}_{i_0} \cdots g^{(q-1)}_{i_{q-1}}$$

evaluated on independent standard Gaussian vectors `g^{(r)} ~ N(0, I_{n(r)})` belongs to `L^p` and
satisfies

$$\|S(a)\|_{L^p} \le L_q \sum_{\mathcal{P} \in \mathrm{Part}(\mathrm{Fin}\, q)}
  p^{|\mathcal{P}| / 2} \|a\|_{\mathcal{P}},$$

where `‖a‖_P` is Latała's tensor partition norm: the supremum of
`∑ i, a i * ∏ I ∈ P, x_I (i|_I)` over families of unit-Euclidean-norm block tensors `x_I`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Multi-index coordinate type `∏_{r : Fin q} Fin (n r)` for an order-`q` tensor of shape `n`. -/
abbrev TensorCoord {q : ℕ} (n : Fin q → ℕ) : Type :=
  ∀ r : Fin q, Fin (n r)

/-- Block multi-index coordinate type `∏_{r ∈ I} Fin (n r)` on a coordinate subset `I`. -/
abbrev BlockCoord {q : ℕ} (n : Fin q → ℕ) (I : Finset (Fin q)) : Type :=
  ∀ r : I, Fin (n r.1)

/-- Projection of a tensor multi-index `i : TensorCoord n` onto a coordinate block `I`. -/
def tensorBlockRestrict {q : ℕ} {n : Fin q → ℕ} (I : Finset (Fin q)) (i : TensorCoord n) :
    BlockCoord n I :=
  fun r ↦ i r.1

/-- Latała's tensor partition norm `‖a‖_P` of an order-`q` real tensor `a` with respect to a
partition `P` of `Fin q`: the supremum of `∑ i, a i * ∏ I ∈ P, x I (i|_I)` over all families
`x` of block-indexed vectors with `∑ j, (x I j)^2 ≤ 1` for every block `I ∈ P`. -/
noncomputable def tensorPartitionNorm {q : ℕ} {n : Fin q → ℕ} (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) : ℝ :=
  sSup ((fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
      ∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ''
    {x | ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1})

/-- Decoupled Gaussian chaos of order `q`: `∑ i, a i * ∏ r, g r (i r)`. -/
def decoupledGaussianChaos {q : ℕ} {n : Fin q → ℕ} (a : TensorCoord n → ℝ)
    (g : ∀ r : Fin q, Fin (n r) → ℝ) : ℝ :=
  ∑ i, a i * ∏ r, g r (i r)

/-- **Latała's Gaussian chaos moment inequality** (R. Latała, *Ann. Probab.* **34**(6), 2006,
2315–2331, Theorem 1): for every order `q ≥ 2`, there exists a constant `L_q > 0` depending only on
`q` such that for every tensor shape `n : Fin q → ℕ`, real tensor `a : TensorCoord n → ℝ`, and
`p ≥ 2`, the decoupled Gaussian chaos `decoupledGaussianChaos a` belongs to `L^p` under independent
standard Gaussian vectors and satisfies
`‖decoupledGaussianChaos a‖_{L^p} ≤ L_q * ∑ P, p ^ (|P| / 2) * tensorPartitionNorm a P`. -/
@[eval_problem]
theorem latala_gaussian_chaos_moments_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ L_q : ℝ, 0 < L_q ∧
      ∀ (n : Fin q → ℕ) (a : TensorCoord n → ℝ) (p : ℝ), 2 ≤ p →
        MemLp (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
            (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
          (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
              (Measure.pi fun r : Fin q ↦
                Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal ≤
            L_q * ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
              p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P := by
  sorry

end LeanEval.Probability.LatalaGaussianChaosMoments
