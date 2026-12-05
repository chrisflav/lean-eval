import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Dynamics.Ergodic.ReturnTime
import EvalTools.Markers

/-!
# Sera–Yano Multiray Joint Arcsine–Darling–Kac Limit Theorem

This file formalizes the statement of the multiray joint distributional limit theorem for
occupation times of infinite ergodic transformations due to Toru Sera and Kouji Yano
(*Transactions of the American Mathematical Society* 372 (2019), no. 5, 3191–3209, Theorem 2.5),
which simultaneously generalizes Lamperti's arcsine law, the Thaler–Zweimüller arcsine and
Darling–Kac limit theorems, and the Barlow–Pitman–Yor multiray arcsine law.

## Main declarations

- `IsSlowlyVarying`: Karamata slow variation at $+\infty$.
- `transferOperator`: canonical Radon–Nikodym Perron–Frobenius transfer operator on a measure
  space.
- `firstReturnLayer`, `wanderingRate`, `separatedWanderingRate`: first-return excursion layers and
  (total and ray-separated) wandering rates built on `TauCeti.positiveReturnTime`.
- `IsUniformlySweeping`: uniform sweeping condition for an observable on a finite-measure
  reference set.
- `DynamicallySeparatesRays`: dynamical separation of $d$ rays by a reference set $A$.
- `TendstoStronglyInDistributionIn`: strong distributional convergence with respect to a
  $\sigma$-finite reference measure, built on `MeasureTheory.TendstoInDistribution`.
- `IsSeraYanoJointLaw`: double Laplace–Stieltjes characterization of the multiray joint
  arcsine–Mittag-Leffler law on $\Delta_d \times [0, \infty)$.
- `sera_yano_multiray_joint_limit`: Sera–Yano (2019), Theorem 2.5.

## References

- Toru Sera and Kouji Yano, "Multiray generalization of the arcsine laws for occupation times of
  infinite ergodic transformations", *Transactions of the American Mathematical Society* 372
  (2019), no. 5, 3191–3209, Theorem 2.5, DOI: `10.1090/tran/7722`.
- Martin T. Barlow, Jim Pitman, and Marc Yor, "Une extension multidimensionnelle de la loi de
  l'arc sinus", *Séminaire de Probabilités XXIII*, Lecture Notes in Mathematics 1372, Springer,
  Berlin, 1989, pp. 294–314, Theorem 1, DOI: `10.1007/BFb0083980`.
- Maximilian Thaler and Roland Zweimüller, "Distributional limit theorems in infinite ergodic
  theory", *Probability Theory and Related Fields* 135 (2006), no. 1, 15–52,
  DOI: `10.1007/s00440-005-0454-3`.
-/

namespace LeanEval.Dynamics.SeraYanoMultirayJointLimit

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- A function $L : \mathbb{R} \to \mathbb{R}$ is slowly varying at $+\infty$ (in the sense of
Karamata) if $L(x) > 0$ eventually as $x \to +\infty$ and $\lim_{x \to +\infty} L(c x) / L(x) = 1$
for every $c > 0$. -/
def IsSlowlyVarying (L : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < L x) ∧ ∀ c > 0, Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1)

/-- Canonical Radon–Nikodym transfer (Perron–Frobenius) operator for $(f, \mu)$ acting on
$\varphi : X \to \mathbb{R}$ via its positive and negative parts:
$\hat{f}\varphi = \frac{d(f_*(\varphi_+ \mu))}{d\mu} - \frac{d(f_*(\varphi_- \mu))}{d\mu}$. -/
noncomputable def transferOperator {X : Type*} [MeasurableSpace X]
    (f : X → X) (μ : Measure X) (φ : X → ℝ) : X → ℝ :=
  fun x ↦
    (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (φ y) 0))).map f).rnDeriv μ x).toReal -
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-φ y) 0))).map f).rnDeriv μ x).toReal

/-- The $n$-th first return (first hitting) layer $A_n$ of $A \subseteq X$ under $\tau$:
$A_0 = A$, and for $n \ge 1$, $A_n$ consists of all points outside $A$ whose positive hitting time
`TauCeti.positiveReturnTime τ A` equals $n$. -/
def firstReturnLayer {X : Type*} (τ : X → X) (A : Set X) : ℕ → Set X
  | 0 => A
  | n + 1 => Aᶜ ∩ {x : X | TauCeti.positiveReturnTime τ A x = ((n + 1 : ℕ) : ℕ∞)}

/-- The wandering rate $w_N(A) = \sum_{n=0}^{N-1} m\{x \in A : \varphi_A(x) > n\}$ of $A \subseteq X$
under $(\tau, m)$ at horizon $N \in \mathbb{N}$. -/
noncomputable def wanderingRate {X : Type*} [MeasurableSpace X]
    (τ : X → X) (m : Measure X) (A : Set X) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, m.real {x ∈ A | (n : ℕ∞) < TauCeti.positiveReturnTime τ A x}

/-- The ray-separated wandering rate
$w_N(A, B) = \sum_{n=0}^{N-1} m\{x \in A \cap \tau^{-1}(B) : \varphi_A(x) > n\}$ counting
excursions from $A$ that immediately enter $B$. -/
noncomputable def separatedWanderingRate {X : Type*} [MeasurableSpace X]
    (τ : X → X) (m : Measure X) (A B : Set X) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, m.real {x ∈ A ∩ τ ⁻¹' B | (n : ℕ∞) < TauCeti.positiveReturnTime τ A x}

/-- A measurable integrable non-negative observable $H : X \to \mathbb{R}$ supported on $A$ is
*uniformly sweeping* on $A$ under $(\tau, m)$ if some finite sum $\sum_{k=0}^K \hat{\tau}^k H$ of
transfer-operator iterates is bounded below by a strictly positive constant almost everywhere on
$(A, m|_A)$. -/
def IsUniformlySweeping {X : Type*} [MeasurableSpace X]
    (τ : X → X) (m : Measure X) (A : Set X) (H : X → ℝ) : Prop :=
  Measurable H ∧ Integrable H m ∧ (∀ x, 0 ≤ H x) ∧ (∀ x ∉ A, H x = 0) ∧
    ∃ K : ℕ, ∃ δ > 0, ∀ᵐ x ∂m.restrict A,
      δ ≤ ∑ k ∈ Finset.range (K + 1), (transferOperator τ m)^[k] H x

/-- A reference set $A \subseteq X$ *dynamically separates* a family of $d$ rays
$A^{(0)}, \dots, A^{(d-1)} \subseteq X$ under $\tau : X \to X$ if each ray is disjoint from $A$,
the rays are pairwise disjoint, and every forward orbit moving between two distinct rays
$A^{(i)}$ and $A^{(j)}$ ($i \ne j$) must visit $A$ at some strictly intermediate time. -/
def DynamicallySeparatesRays {X : Type*} {d : ℕ}
    (τ : X → X) (A : Set X) (rays : Fin d → Set X) : Prop :=
  (∀ j : Fin d, Disjoint (rays j) A) ∧
    Pairwise (Disjoint on rays) ∧
    ∀ (x : X) (k l : ℕ) (i j : Fin d), i ≠ j →
      τ^[k] x ∈ rays i → τ^[l] x ∈ rays j →
      ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A

/-- A sequence of observables $L_N : X \to Y$ into a topological measurable space $Y$ converges
*strongly in distribution* to a Borel probability measure $\mu_{\mathrm{lim}}$ on $Y$ with respect
to a reference measure $m$ on $X$ if $\mu_{\mathrm{lim}}$ is a probability measure, each $L_N$ is
$m$-almost-everywhere measurable, and for every probability measure $m_1 \ll m$ the observables
$L_N$ converge in distribution under $m_1$ to $\mu_{\mathrm{lim}}$ as $N \to \infty$. -/
def TendstoStronglyInDistributionIn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (m : Measure X) (L : ℕ → X → Y) (μ_lim : Measure Y) : Prop :=
  ∃ _ : IsProbabilityMeasure μ_lim,
    (∀ N, AEMeasurable (L N) m) ∧
    ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
      TendstoInDistribution L atTop id (fun _ ↦ m₁) μ_lim

/-- The **Sera–Yano multiray joint arcsine–Mittag-Leffler law** predicate on
$(\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R}$ with return index $\alpha$ and ray weights
$\beta : \mathrm{Fin}\,d \to \mathbb{R}$ (Barlow–Pitman–Yor 1989, Theorem 1; Sera–Yano 2019,
Theorem 2.5 and Eq. (2.8)).

A Borel measure $\nu$ satisfies `IsSeraYanoJointLaw α β ν` when $\nu$ is a probability measure
supported on $\Delta_d \times [0, \infty)$ obeying the double Laplace–Stieltjes transform identity
$$
  \int \left(\int_0^\infty e^{-t}
    \exp\Bigl(-t \sum_j \lambda_j v_j - \mu t^\alpha \frac{y}{\Gamma(1 + \alpha)}\Bigr)\,dt\right)
    d\nu(v, y)
  = \frac{\sum_j \beta_j (1 + \lambda_j)^{\alpha - 1}}{\mu + \sum_j \beta_j (1 + \lambda_j)^\alpha}
$$
for all $\lambda \in [0, \infty)^d$ and $\mu \ge 0$. -/
def IsSeraYanoJointLaw {d : ℕ} (α : ℝ) (β : Fin d → ℝ)
    (ν : Measure ((Fin d → ℝ) × ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧
    (∀ᵐ p ∂ν, (∀ j : Fin d, 0 ≤ p.1 j) ∧ (∑ j : Fin d, p.1 j = 1) ∧ 0 ≤ p.2) ∧
    ∀ (lam : Fin d → ℝ), (∀ j : Fin d, 0 ≤ lam j) → ∀ μ : ℝ, 0 ≤ μ →
      ∫ p, (∫ t in Ioi (0 : ℝ),
        Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin d, lam j * p.1 j) -
            μ * t ^ α * (p.2 / Real.Gamma (1 + α)))) ∂ν =
        (∑ j : Fin d, β j * (1 + lam j) ^ (α - 1)) /
          (μ + ∑ j : Fin d, β j * (1 + lam j) ^ α)

/-- **Sera–Yano Multiray Joint Arcsine–Darling–Kac Theorem** (Toru Sera and Kouji Yano,
"Multiray generalization of the arcsine laws for occupation times of infinite ergodic
transformations", *Transactions of the American Mathematical Society* 372 (2019), no. 5,
3191–3209, Theorem 2.5, DOI: `10.1090/tran/7722`).

Let $(X, \mathcal{B}, m)$ be an infinite $\sigma$-finite measure space ($m(X) = \infty$) and let
$\tau : X \to X$ be a conservative ergodic measure-preserving transformation. Suppose $d \ge 1$ and
$X = A \cup \bigcup_{j=0}^{d-1} A^{(j)}$ is a measurable partition with $0 < m(A) < \infty$ and
$m(A^{(j)}) = \infty$ such that $A$ dynamically separates the rays $A^{(0)}, \dots, A^{(d-1)}$.
Suppose there exist a uniformly sweeping observable $H : X \to \mathbb{R}$ on $A$, measurable
ray-wise renewal limits $H_j : X \to \mathbb{R}$, a return index $\alpha \in (0, 1)$, a measurable
slowly varying function $\psi : \mathbb{R} \to \mathbb{R}$, and strictly positive ray weights
$\beta_0, \dots, \beta_{d-1} > 0$ with $\sum_{j=0}^{d-1} \beta_j = 1$ such that:
1. $w_N(A)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n} \to H$ in $L^\infty(m|_A)$;
2. $w_N(A) / (N^{1 - \alpha} \psi(N)) \to 1$ as $N \to \infty$;
3. for every $j \in \mathrm{Fin}\,d$,
   $w_N(A, A^{(j)})^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n \cap A^{(j)}} \to H_j$ in
   $L^\infty(m|_A)$;
4. for every $j \in \mathrm{Fin}\,d$, $w_N(A, A^{(j)}) / w_N(A) \to \beta_j$ as $N \to \infty$.

Then for every measurable family $B^{(j)} \subseteq X$ with $m(B^{(j)} \triangle A^{(j)}) < \infty$
and every measurable set $E \subseteq X$ with $m(E) < \infty$, there exists a Sera–Yano joint law
$\nu$ (`IsSeraYanoJointLaw α β ν`) such that the joint vector of ray occupation fractions and
Darling–Kac normalized occupation sums of $E$ (with return sequence
$\widehat{a}_N = (\Gamma(1 + \alpha)\,\Gamma(2 - \alpha))^{-1} N / w_N(A)$) converges strongly in
distribution with respect to $m$ to $((v, y) \mapsto (v, m(E)\,y))_* \nu$. -/
@[eval_problem]
theorem sera_yano_multiray_joint_limit
    {X : Type*} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    (hm_inf : m Set.univ = ⊤)
    {τ : X → X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (herg : Ergodic τ m)
    {d : ℕ} (hd : 0 < d)
    {A : Set X} {rays : Fin d → Set X}
    (hA : MeasurableSet A) (hrays : ∀ j : Fin d, MeasurableSet (rays j))
    (hmA_pos : 0 < m A) (hmA_lt : m A < ⊤)
    (hm_rays : ∀ j : Fin d, m (rays j) = ⊤)
    (hpart : A ∪ ⋃ j : Fin d, rays j = Set.univ)
    (hsep : DynamicallySeparatesRays τ A rays)
    {H : X → ℝ} {H_ray : Fin d → X → ℝ}
    (hH_sweep : IsUniformlySweeping τ m A H)
    (hH_ray_meas : ∀ j : Fin d, Measurable (H_ray j))
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ψ : ℝ → ℝ} (hψ_sv : IsSlowlyVarying ψ) (hψ_meas : Measurable ψ)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 - α) * ψ N))
      atTop (𝓝 1))
    (hC3 : ∀ j : Fin d, Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A (rays j) N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ rays j).indicator (1 : X → ℝ)) x) -
        H_ray j x) ∞ (m.restrict A)) atTop (𝓝 0))
    {β : Fin d → ℝ} (hβ_pos : ∀ j : Fin d, 0 < β j) (hβ_sum : ∑ j : Fin d, β j = 1)
    (hC4 : ∀ j : Fin d, Tendsto (fun N : ℕ ↦
      separatedWanderingRate τ m A (rays j) N / wanderingRate τ m A N) atTop (𝓝 (β j)))
    {B : Fin d → Set X} (hB : ∀ j : Fin d, MeasurableSet (B j))
    (hB_diff : ∀ j : Fin d, m (symmDiff (B j) (rays j)) < ⊤)
    {E : Set X} (hE : MeasurableSet E) (hmE_lt : m E < ⊤) :
    ∃ ν : Measure ((Fin d → ℝ) × ℝ),
      IsSeraYanoJointLaw α β ν ∧
      TendstoStronglyInDistributionIn m
        (fun N x ↦
          (fun j : Fin d ↦
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (B j).indicator (1 : X → ℝ) (τ^[n] x),
           ((Real.Gamma (1 + α) * Real.Gamma (2 - α))⁻¹ *
              ((N : ℝ) / wanderingRate τ m A N))⁻¹ *
              ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x)))
        (ν.map (fun p : (Fin d → ℝ) × ℝ ↦ (p.1, m.real E * p.2))) := by
  sorry

end LeanEval.Dynamics.SeraYanoMultirayJointLimit
