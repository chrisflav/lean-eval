import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import EvalTools.Markers

/-!
# Smirnov's Full Decomposition of Normal $1$-Currents

This file formalizes the Smirnov–Paolini–Stepanov decomposition theorem for normal $1$-currents
(divergence-measure vector fields) on $\mathbb{R}^n$:

Every $\mathbb{R}^n$-valued Borel vector measure $F$ on $\mathbb{R}^n$ of finite total variation
whose distributional divergence satisfies $\mathrm{div}(F) = \mu_+ - \mu_-$ for finite Borel
measures $\mu_+, \mu_-$ (i.e. $-\int \nabla \varphi \cdot dF = \int \varphi\,d\mu_+ -
\int \varphi\,d\mu_-$ for all $\varphi \in C^1_c(\mathbb{R}^n)$) decomposes without
total-variation cancellation as
$$F = F_0 + G, \qquad |F| = |F_0| + |G|,$$
where:
- $F_0$ is a divergence-free solenoidal vector measure ($\mathrm{div}(F_0) = 0$) represented
  without cancellation by a finite Borel measure $\nu_0$ on $C([0, 1], \mathbb{R}^n)$
  concentrated on constant-speed-$1$ curves;
- $G$ is an acyclic vector measure with $\mathrm{div}(G) = \mu_+ - \mu_-$ represented without
  cancellation by a finite Borel measure $\eta$ on $C([0, 1], \mathbb{R}^n)$ concentrated on
  simple (injective) or constant constant-speed curves whose initial and terminal endpoint
  marginals are $\mu_+$ and $\mu_-$.

## References

- S. K. Smirnov, *Decomposition of solenoidal vector charges into elementary solenoids, and the
  structure of normal one-dimensional flows*, Algebra i Analiz **5** (1993), no. 4, 206–238;
  English transl. *St. Petersburg Math. J.* **5** (1994), no. 4, 841–867, Theorems A and C.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390, Theorem 5.1,
  doi:10.1016/j.jfa.2012.08.009.
- E. Paolini and E. Stepanov, *Structure of metric cycles and normal one-dimensional currents*,
  J. Funct. Anal. **264** (2013), no. 6, 1269–1295, Theorem 5.1 and Corollary 5.2,
  doi:10.1016/j.jfa.2012.12.007.
- M. Bernot, V. Caselles, and J.-M. Morel, *Optimal Transportation Networks*, Lecture Notes in
  Mathematics **1955**, Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-69315-4.
-/

namespace LeanEval.Geometry.SmirnovNormalFlowDecomposition

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

/-- Predicate asserting that an $\mathbb{R}^n$-valued Borel vector measure $F$ on $\mathbb{R}^n$
has finite total variation and distributional divergence $\mathrm{div}(F) = \mu_+ - \mu_-$ for
finite Borel measures $\mu_+, \mu_-$, in the sense that
$-\int \nabla \varphi \cdot dF = \int \varphi\,d\mu_+ - \int \varphi\,d\mu_-$ for every
$\varphi \in C^1_c(\mathbb{R}^n)$. -/
def HasDistDiv {n : ℕ}
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsFiniteMeasure F.variation ∧ IsFiniteMeasure μp ∧ IsFiniteMeasure μm ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ x, φ x ∂μp - ∫ x, φ x ∂μm

/-- Clamps a continuous curve $\gamma \in C([0, 1], \mathbb{R}^n)$ to a globally defined curve
$\mathbb{R} \to \mathbb{R}^n$ that is constant on $(-\infty, 0]$ and $[1, \infty)$. -/
def clampUnitCurve {n : ℕ} (γ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  fun t ↦ γ ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- The line-integral vector measure $F_\gamma$ induced by a curve
$\gamma : \mathbb{R} \to \mathbb{R}^n$ over $[0, 1]$, defined as the pushforward of the velocity
density measure $(\mathcal{L}^1 \llcorner [0, 1]).\mathrm{withDensity}_v\,(\dot{\gamma})$ along
the clamped parameterization $t \mapsto \gamma(\max(0, \min(1, t)))$. -/
noncomputable def curveVectorMeasure {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)).map
    (fun t ↦ γ (max 0 (min 1 t)))

/-- Predicate asserting that $\gamma \in C([0, 1], \mathbb{R}^n)$ has constant speed on $[0, 1]$
and is either simple (injective) or constant. -/
def IsSimpleOrConstLipCurve {n : ℕ}
    (γ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ K : ℝ≥0, HasConstantSpeedOnWith (clampUnitCurve γ) (Set.Icc (0 : ℝ) 1) K) ∧
    (Function.Injective γ ∨ ∀ s t, γ s = γ t)

/-- A finite Borel measure $\nu$ on $C([0, 1], \mathbb{R}^n)$ is a *zero-cancellation unit-speed
curve superposition* representing a vector measure $F_0$ if $\nu$-almost every curve $\alpha$ has
constant speed $1$ on $[0, 1]$, bounded Borel vector fields pair with $F_0$ by integrating curve
line integrals against $\nu$, and $|F_0|(B) = \int |F_{\widetilde{\alpha}}|(B)\,\mathrm{d}\nu$
for every Borel set $B \subseteq \mathbb{R}^n$. -/
def IsUnitSpeedCurveSuperposition {n : ℕ}
    (F₀ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (ν : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) : Prop :=
  IsFiniteMeasure ν ∧
    (∀ᵐ α ∂ν, HasConstantSpeedOnWith (clampUnitCurve α) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
      ∫ᵛ x, φ x ∂[innerSL ℝ; F₀] =
        ∫ α, (∫ t in Set.Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) ∂ν) ∧
    (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      F₀.variation B = ∫⁻ α, (curveVectorMeasure (clampUnitCurve α)).variation B ∂ν)

/-- A finite Borel measure $\eta$ on $C([0, 1], \mathbb{R}^n)$ is a *zero-cancellation curve
superposition* representing a vector measure $G$ from $\mu_+$ to $\mu_-$ if $\eta$-almost every
curve is a simple or constant constant-speed curve, its initial and terminal endpoint marginals
are $\mu_+$ and $\mu_-$, bounded Borel vector fields pair with $G$ by integrating curve line
integrals against $\eta$, and $|G|(B) = \int |F_{\widetilde{\gamma}}|(B)\,\mathrm{d}\eta$ for
every Borel set $B \subseteq \mathbb{R}^n$. -/
def IsCurveSuperposition {n : ℕ}
    (G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n)))
    (η : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) : Prop :=
  IsFiniteMeasure η ∧
    (∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ) ∧
    Measure.map (fun γ ↦ γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) η = μp ∧
    Measure.map (fun γ ↦ γ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) η = μm ∧
    (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
      ∫ᵛ x, φ x ∂[innerSL ℝ; G] =
        ∫ γ, (∫ t in Set.Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve γ t), deriv (clampUnitCurve γ) t⟫_ℝ) ∂η) ∧
    (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η)

/-- **Smirnov's Full Decomposition Theorem for Normal $1$-Currents** (S. K. Smirnov, *Algebra i
Analiz* **5** (1993), no. 4, 206–238; English transl. *St. Petersburg Math. J.* **5** (1994),
no. 4, 841–867, Theorems A and C; E. Paolini and E. Stepanov, *J. Funct. Anal.* **263** (2012),
no. 11, 3358–3390, Theorem 5.1, doi:10.1016/j.jfa.2012.08.009; E. Paolini and E. Stepanov,
*J. Funct. Anal.* **264** (2013), no. 6, 1269–1295, Theorem 5.1 and Corollary 5.2,
doi:10.1016/j.jfa.2012.12.007): every vector measure $F$ on $\mathbb{R}^n$ of finite total
variation with distributional divergence $\mathrm{div}(F) = \mu_+ - \mu_-$ splits without
total-variation cancellation as $F = F_0 + G$, $|F| = |F_0| + |G|$, with $\mathrm{div}(F_0) = 0$
represented by a zero-cancellation unit-speed curve superposition $\nu_0$ and
$\mathrm{div}(G) = \mu_+ - \mu_-$ represented by a zero-cancellation simple/constant curve
superposition $\eta$ from $\mu_+$ to $\mu_-$. -/
@[eval_problem]
theorem smirnov_normalFlow_decomposition {n : ℕ}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasDistDiv F μp μm) :
    ∃ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (ν₀ η : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))),
      F = F₀ + G ∧
      HasDistDiv F₀ 0 0 ∧
      HasDistDiv G μp μm ∧
      F.variation = F₀.variation + G.variation ∧
      IsUnitSpeedCurveSuperposition F₀ ν₀ ∧
      IsCurveSuperposition G μp μm η := by
  sorry

end LeanEval.Geometry.SmirnovNormalFlowDecomposition
