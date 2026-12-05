import Mathlib
import TauCeti.Dynamics.ForwardOrbit
import EvalTools.Markers

namespace LeanEval.Dynamics.LogisticCascadeStructure

/-!
# Hyperbolic Density and Period-Doubling Cascade Structure of the Logistic Family

This module formalizes the global hyperbolicity density and period-doubling cascade
structure theorem for the real logistic family $L_r(x) = r x (1 - x)$ ($r \in [0, 4]$)
on $[0, 1]$, combining:

- J. Graczyk and G. Świątek, *Generic hyperbolicity in the logistic family*,
  *Ann. of Math. (2)* **146** (1997), no. 1, 1–52, DOI `10.2307/2951831`;
- M. Lyubich, *Dynamics of quadratic polynomials, I–II*, *Acta Math.* **178** (1997),
  no. 2, 185–297, DOI `10.1007/bf02392694`;
- A. Douady and J. H. Hubbard, *Étude dynamique des polynômes complexes*,
  Publ. Math. Orsay, 1984–1985;
- J. Milnor and W. P. Thurston, *On iterated maps of the interval*,
  *Lecture Notes in Math.* **1342** (1988), 465–563, DOI `10.1007/bfb0082847`;
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Springer-Verlag, Berlin,
  1993, Chapters II–III and VI, DOI `10.1007/978-3-642-78043-1`.
-/

open Filter Set Topology

/-- The **logistic map** $L_r : \mathbb{R} \to \mathbb{R}$ with parameter $r \in \mathbb{R}$,
defined by $L_r(x) = r x (1 - x)$. -/
def logisticMap (r x : ℝ) : ℝ :=
  r * x * (1 - x)

/-- A subset $A \subseteq X$ admits a dense forward orbit under $f : X \to X$ if there exists
$x \in A$ whose forward orbit $\{f^{[n]}(x) \mid n \in \mathbb{N}\}$ has closure containing $A$. -/
def HasDenseForwardOrbitOn {X : Type*} [TopologicalSpace X] (f : X → X) (A : Set X) : Prop :=
  ∃ x ∈ A, A ⊆ closure (Function.forwardOrbit f x)

/-- A subset $A \subseteq D$ of a metric space is a **domain-restricted discrete metric attractor**
for $f : X \to X$ on $D$ if $A$ is compact, $f(A) = A$, $A$ admits a dense forward orbit of $f$,
and there exists an attraction radius $r > 0$ such that every $x \in D \cap \overline{B}_r(A)$
satisfies $\mathrm{infDist}(f^{[n]}(x), A) \to 0$ as $n \to \infty$. -/
def IsDiscreteAttractorOn {X : Type*} [MetricSpace X] (D : Set X) (f : X → X) (A : Set X) :
    Prop :=
  A ⊆ D ∧ IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
    ∃ r > 0, ∀ x ∈ D ∩ Metric.cthickening r A,
      Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0)

/-- A parametric family $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies the
**non-degenerate saddle-node bifurcation condition of period $k > 1$** at $(\mu_0, p_0)$ if
$p_0$ has minimal period $k > 1$ under $f_{\mu_0}$ and the $k$-th return map
$g(\mu, x) = f_\mu^{[k]}(x)$ satisfies $\partial_x g(\mu_0, p_0) = 1$,
$\partial_{xx} g(\mu_0, p_0) \neq 0$, and $\partial_\mu g(\mu_0, p_0) \neq 0$. -/
def HasNondegSaddleNode (f : ℝ → ℝ → ℝ) (k : ℕ) (μ₀ p₀ : ℝ) : Prop :=
  1 < k ∧
  Function.minimalPeriod (f μ₀) p₀ = k ∧
  deriv ((f μ₀)^[k]) p₀ = 1 ∧
  deriv (deriv ((f μ₀)^[k])) p₀ ≠ 0 ∧
  deriv (fun μ ↦ (f μ)^[k] p₀) μ₀ ≠ 0

/-- A subset $A \subseteq [0, 1]$ is a **stable periodic attractor** of `logisticMap r` on $[0, 1]$
if $A$ is finite and is a domain-restricted discrete metric attractor of $L_r$ on $[0, 1]$. -/
def IsLogisticStablePeriodicAttractor (r : ℝ) (A : Set ℝ) : Prop :=
  A.Finite ∧ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) A

/-- The **periodic parameter locus** of the logistic family in $[0, 4]$: the set of parameters
$r \in [0, 4]$ for which $L_r$ admits a stable periodic attractor on $[0, 1]$. -/
def logisticPeriodicParamSet : Set ℝ :=
  {r ∈ Set.Icc (0 : ℝ) 4 | ∃ A : Set ℝ, IsLogisticStablePeriodicAttractor r A}

/-- The **hyperbolic parameter locus** of the logistic family in $[0, 4]$: the set of parameters
$r \in [0, 4]$ admitting a periodic point $p \in [0, 1]$ of period $n \ge 1$ with multiplier
$|(L_r^{[n]})'(p)| < 1$. -/
def logisticHyperbolicParamSet : Set ℝ :=
  {r ∈ Set.Icc (0 : ℝ) 4 | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ n ≥ 1,
    Function.IsPeriodicPt (logisticMap r) n p ∧ |deriv ((logisticMap r)^[n]) p| < 1}

/-- A subset $C \subseteq \mathbb{R}$ is a **period-doubling cascade** of the logistic map if $C$
is a connected component of `logisticPeriodicParamSet`. -/
def IsLogisticCascade (C : Set ℝ) : Prop :=
  ∃ r ∈ logisticPeriodicParamSet, C = connectedComponentIn logisticPeriodicParamSet r

/-- **Hyperbolic Density and Period-Doubling Cascade Structure of the Logistic Family**
(Graczyk–Świątek 1997, Lyubich 1997, Douady–Hubbard 1984–1985, Milnor–Thurston 1988,
de Melo–van Strien 1993):

1. Hyperbolic periodic parameters `logisticHyperbolicParamSet` are dense in $[0, 4]$.
2. Every period-doubling cascade `IsLogisticCascade C` (connected component of
   `logisticPeriodicParamSet`) has a base period $k \ge 1$ and Feigenbaum accumulation
   endpoint $r_{\mathrm{feig}} \in (3, 4)$ at which `logisticMap r_feig` admits no
   `IsDiscreteAttractorOn (Set.Icc 0 1)` attractor; either $k = 1$ and
   $C = [0, r_{\mathrm{feig}})$, or $k \ge 3$ and $C = (r_{\mathrm{sn}}, r_{\mathrm{feig}})$
   for a left endpoint $r_{\mathrm{sn}} \in (3, r_{\mathrm{feig}})$ undergoing a
   non-degenerate period-$k$ saddle-node bifurcation `HasNondegSaddleNode` at $p_0 \in (0, 1)$
   whose semi-stable orbit $W_k$ is not an attractor at $r_{\mathrm{sn}}$ while every attractor
   family on $C$ converges in Hausdorff distance to $W_k$ as $r \to r_{\mathrm{sn}}^+$; and
   inside $C$ there is a unique `IsDiscreteAttractorOn (Set.Icc 0 1)` family $O(r)$, which is
   a Hausdorff-continuous `IsLogisticStablePeriodicAttractor` of minimal period $k \cdot 2^m$. -/
@[eval_problem]
theorem graczykSwiatek_lyubich_logisticCascade_structure :
    Set.Icc (0 : ℝ) 4 ⊆ closure logisticHyperbolicParamSet ∧
    ∀ C : Set ℝ, IsLogisticCascade C →
      ∃ (k : ℕ) (r_feig : ℝ),
        1 ≤ k ∧ 3 < r_feig ∧ r_feig < 4 ∧
        (∀ B : Set ℝ, ¬ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r_feig) B) ∧
        ((k = 1 ∧ C = Set.Ico 0 r_feig) ∨
          (3 ≤ k ∧ ∃ r_sn p₀ : ℝ,
            3 < r_sn ∧ r_sn < r_feig ∧ C = Set.Ioo r_sn r_feig ∧
            p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
            HasNondegSaddleNode logisticMap k r_sn p₀ ∧
            ¬ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r_sn)
              (Set.range fun j : Fin k ↦ (logisticMap r_sn)^[j.1] p₀) ∧
            ∀ A : ℝ → Set ℝ,
              (∀ r ∈ C, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) (A r)) →
              Tendsto (fun r ↦ Metric.hausdorffDist (A r)
                (Set.range fun j : Fin k ↦ (logisticMap r_sn)^[j.1] p₀))
                (𝓝[>] r_sn) (𝓝 0))) ∧
        ∃ O : ℝ → Set ℝ,
          (∀ r ∈ C, IsLogisticStablePeriodicAttractor r (O r) ∧
            (∃ m : ℕ, ∃ p ∈ O r, Function.minimalPeriod (logisticMap r) p = k * 2 ^ m) ∧
            ∀ B : Set ℝ, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) B → B = O r) ∧
          ∀ r₀ ∈ C, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ C, |r - r₀| < δ →
            Metric.hausdorffDist (O r) (O r₀) < ε := by
  sorry

end LeanEval.Dynamics.LogisticCascadeStructure
