import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure
import EvalTools.Markers

namespace LeanEval.Probability.HilarioSaSanchisTeixeiraGeometricDefects

/-!
# Quenched Survival of Oriented Bond Percolation with Geometric Time-Layer Defects

Consider oriented Bernoulli bond percolation on the rotated two-dimensional even space-time
lattice $\widetilde{\mathbb{Z}}^2_+ = \{(x, n) \in \mathbb{Z} \times \mathbb{N} \mid x + n \text{ even}\}$,
where each site $(x, n)$ has two outgoing directed bonds to $(x + 1, n + 1)$ and $(x - 1, n + 1)$.

Given a defect tail parameter $\theta \in [0, 1)$, let $\zeta = (\zeta_n)_{n \in \mathbb{N}}$ be a
sequence of i.i.d. geometric random variables with law
$\mathbb{P}(\zeta_n = k) = (1 - \theta)\theta^k$ for $k \in \mathbb{N}$ (i.e., Mathlib's
`ProbabilityTheory.geometricMeasure (unitInterval.symm θ)`). Conditional on the environment $\zeta$,
for a bond parameter $p \in [0, 1]$, each directed bond outgoing from time layer $n$ is declared
open independently with probability $p^{1 + \zeta_n}$.

Theorem 8.2 of M. R. Hilário, M. Sá, R. Sanchis, and A. Teixeira ("Percolation on stretched
lattices: a static renormalization approach," *Probab. Theory Related Fields* **195** (2026),
451–496; DOI `10.1007/s00440-026-01470-4`) proves via a static multiscale renormalization scheme
that there exists $c \in (0, 1)$ such that whenever $\theta \le c$ and $p \ge 1 - c$, for almost
every defect environment $\zeta$, the quenched probability that there exists an infinite open
oriented bond ray starting at the origin $(0, 0)$ is strictly positive.
-/

open MeasureTheory ProbabilityTheory

/-- The rotated two-dimensional even space-time lattice
$\widetilde{\mathbb{Z}}^2_+ = \{(x, n) \in \mathbb{Z} \times \mathbb{N} \mid x + n \text{ even}\}$.
-/
def EvenLatticeSite : Type :=
  {z : ℤ × ℕ // Even (z.1 + (z.2 : ℤ))}

/-- The space-time origin $(0, 0) \in \widetilde{\mathbb{Z}}^2_+$. -/
def originEvenSite : EvenLatticeSite :=
  ⟨(0, 0), Even.zero⟩

/-- Target site in $\widetilde{\mathbb{Z}}^2_+$ of the directed bond `(z, d)` from `z = (x, n)`,
sending `true` to `(x + 1, n + 1)` and `false` to `(x - 1, n + 1)`. -/
def stepTarget (z : EvenLatticeSite) (d : Bool) : EvenLatticeSite :=
  if d then
    ⟨(z.1.1 + 1, z.1.2 + 1), by
      obtain ⟨k, hk⟩ := z.2
      exact ⟨k + 1, by push_cast; omega⟩⟩
  else
    ⟨(z.1.1 - 1, z.1.2 + 1), by
      obtain ⟨k, hk⟩ := z.2
      exact ⟨k, by push_cast; omega⟩⟩

/-- Existence of an infinite open oriented bond ray starting at `z₀` in bond configuration
`ω : EvenLatticeSite × Bool → Bool`. -/
def HasInfiniteOrientedBondRay (ω : EvenLatticeSite × Bool → Bool) (z₀ : EvenLatticeSite) : Prop :=
  ∃ γ : ℕ → EvenLatticeSite,
    γ 0 = z₀ ∧ ∀ n : ℕ, ∃ d : Bool, γ (n + 1) = stepTarget (γ n) d ∧ ω (γ n, d) = true

/-- Product distribution on `ℕ → ℕ` of i.i.d. geometric time-layer defects with tail parameter
`θ ∈ [0, 1)`, where each coordinate has law `geometricMeasure (unitInterval.symm θ)`, assigning
mass `(1 - θ) * θ ^ k` to `k ∈ ℕ` for every `θ < 1`. -/
noncomputable def geometricDefectMeasure (θ : unitInterval) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ geometricMeasure (unitInterval.symm θ)

/-- Quenched Bernoulli bond percolation law on `EvenLatticeSite × Bool → Bool` in time-layer defect
environment `ζ : ℕ → ℕ`, where each directed bond `(z, d)` outgoing from time layer `n = z.1.2` is
open independently with probability `p ^ (1 + ζ n)`. -/
noncomputable def quenchedDefectBondMeasure (p : unitInterval) (ζ : ℕ → ℕ) :
    Measure (EvenLatticeSite × Bool → Bool) :=
  Measure.infinitePi fun e : EvenLatticeSite × Bool ↦
    bernoulliMeasure true false
      ⟨(p : ℝ) ^ (1 + ζ e.1.1.2), pow_nonneg p.2.1 _, pow_le_one₀ p.2.1 p.2.2⟩

/-- **Quenched Survival of Oriented Bond Percolation with Geometric Time-Layer Defects**
(M. R. Hilário, M. Sá, R. Sanchis, and A. Teixeira, "Percolation on stretched lattices: a static
renormalization approach," *Probab. Theory Related Fields* **195** (2026), 451–496, Theorem 8.2):
there exists `c ∈ (0, 1)` such that for every bond parameter `p ∈ [0, 1]` with `1 - c ≤ p` and
every geometric tail parameter `θ ∈ [0, 1]` with `θ ≤ c`, for `geometricDefectMeasure θ`-almost
every time-layer defect sequence `ζ : ℕ → ℕ`, the quenched bond percolation measure
`quenchedDefectBondMeasure p ζ` assigns strictly positive probability to the existence of an
infinite open oriented bond ray starting at `originEvenSite`. -/
@[eval_problem]
theorem hilario_sa_sanchis_teixeira_geometric_defects :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (p θ : unitInterval),
        (θ : ℝ) ≤ c → 1 - c ≤ (p : ℝ) →
          ∀ᵐ ζ ∂geometricDefectMeasure θ,
            0 < (quenchedDefectBondMeasure p ζ).real
              {ω | HasInfiniteOrientedBondRay ω originEvenSite} := by
  sorry

end LeanEval.Probability.HilarioSaSanchisTeixeiraGeometricDefects
