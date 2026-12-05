import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.ODE.DysonSeries
import EvalTools.Markers

namespace LeanEval.Analysis.EskinNonAbelianRadonUniqueness

/-!
# Eskin's Planar Non-Abelian Radon Transform Uniqueness Theorem

Gregory Eskin (*On non-abelian Radon transform*, Russ. J. Math. Phys. **11** (2004), no. 4,
391–408, arXiv:math/0403447) proved that if two smooth, compactly supported $n \times n$ matrix
connection-plus-Higgs triples $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$ on $\mathbb{R}^2$ have
identical planar non-Abelian Radon transforms (scattering matrices) along every oriented line in
$\mathbb{R}^2$, then they are intertwined by a smooth $\mathrm{GL}_n$-valued gauge transformation
equal to the identity outside a ball.
-/

open scoped Matrix Matrix.Norms.L2Operator

section Definitions

/-- Two-parameter matrix ray propagator $T_{A,x,\xi}(t, s) \in M_n(\mathbb{R})$ along
$\tau \mapsto x + \tau\xi$, defined via `TauCeti.dysonSeriesLeft`. For continuous ray profiles, it
solves $\frac{\partial}{\partial t} T_{A,x,\xi}(t, s) = A(x + t\xi, \xi)\, T_{A,x,\xi}(t, s)$
with $T_{A,x,\xi}(s, s) = I_n$. -/
noncomputable def rayPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E × E → Matrix (Fin n) (Fin n) ℝ) (x ξ : E) (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft (fun u ↦ A (x + (s + u) • ξ, ξ)) (t - s)

/-- Incoming ray fundamental matrix
$\Sigma_A(x, \xi) := \lim_{s_0 \to -\infty} T_{A,x,\xi}(0, s_0)$. -/
noncomputable def rayFundamentalMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ) (x ξ : E) : Matrix (Fin n) (Fin n) ℝ :=
  Filter.limUnder Filter.atBot (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀)

/-- Non-Abelian Radon transform $S(A)(x, \xi) := \lim_{s \to +\infty} \Sigma_A(x + s\xi, \xi)$. -/
noncomputable def nonAbelianRadonTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ) (x ξ : E) : Matrix (Fin n) (Fin n) ℝ :=
  Filter.limUnder Filter.atTop (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ)

/-- Planar affine connection-plus-Higgs potential
$(x, \xi) \mapsto \xi_0 A_1(x) + \xi_1 A_2(x) + A_0(x)$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def planarConnectionHiggsPotential {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ :=
  fun p ↦ p.2 0 • A₁ p.1 + p.2 1 • A₂ p.1 + A₀ p.1

/-- Planar non-Abelian Radon transform $S(A_1, A_2, A_0)(x, \xi)$ of a planar connection-plus-Higgs
triple $(A_1, A_2, A_0)$ on $\mathbb{R}^2$. -/
noncomputable def planarNonAbelianRadonTransform {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin n) (Fin n) ℝ :=
  nonAbelianRadonTransform (planarConnectionHiggsPotential A₁ A₂ A₀) x ξ

/-- Predicate that $g \in C^\infty(\mathbb{R}^2; M_n(\mathbb{R}))$ is an intertwining planar gauge
transformation from $(A_1, A_2, A_0)$ to $(B_1, B_2, B_0)$, taking values in
$\mathrm{GL}_n(\mathbb{R})$, equaling $I_n$ outside a Euclidean ball of positive radius, and
satisfying $B_j = g A_j g^{-1} + (\partial_j g) g^{-1}$ ($j = 1, 2$) and $B_0 = g A_0 g^{-1}$. -/
def IsIntertwiningPlanarGauge {n : ℕ}
    (A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, IsUnit (g x)) ∧ (∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → g x = 1) ∧
    (∀ x, B₁ x = g x * A₁ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 0 1) * (g x)⁻¹) ∧
    (∀ x, B₂ x = g x * A₂ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 1 1) * (g x)⁻¹) ∧
    (∀ x, B₀ x = g x * A₀ x * (g x)⁻¹)

/-- Two planar connection-plus-Higgs triples $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$ on
$\mathbb{R}^2$ are planar gauge equivalent if there exists an intertwining planar gauge
transformation $g$ between them. -/
def IsPlanarGaugeEquivalent {n : ℕ}
    (A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ g, IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g

end Definitions

/-- **Eskin's Planar Non-Abelian Radon Transform Uniqueness Theorem** (Gregory Eskin,
*On non-abelian Radon transform*, Russ. J. Math. Phys. 11(4):391–408 (2004)):
for every matrix rank $n \in \mathbb{N}$, if two triples $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$
of smooth ($C^\infty$), compactly supported real $n \times n$ matrix fields on $\mathbb{R}^2$ have
identical planar non-Abelian Radon transforms
$S(A_1, A_2, A_0)(x, \xi) = S(B_1, B_2, B_0)(x, \xi)$ for all $x \in \mathbb{R}^2$ and unit
directions $\xi \in \mathbb{S}^1$ ($\|\xi\| = 1$), then $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$
are planar gauge equivalent (`IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀`). -/
@[eval_problem]
theorem eskin_planar_nonAbelianRadonTransform_gaugeUnique {n : ℕ}
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀)
    (hcB₁ : HasCompactSupport B₁) (hcB₂ : HasCompactSupport B₂)
    (hcB₀ : HasCompactSupport B₀)
    (hS : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
        planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ := by
  sorry

end LeanEval.Analysis.EskinNonAbelianRadonUniqueness
