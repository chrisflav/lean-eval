import Mathlib
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Contour.Winding.Number.Basic
import EvalTools.Markers

/-!
# Douady–Hubbard Straightening Theorem for Mandelbrot-Like Families

This file states the **Douady–Hubbard Straightening Theorem for Mandelbrot-Like Families**
(A. Douady and J. H. Hubbard, *On the dynamics of polynomial-like mappings*, Ann. Sci. Éc. Norm.
Supér. (4) **18** (1985), no. 2, 287–343, Theorem 1 and Ch. IV / Theorem 4;
DOI: `10.24033/asens.1491`).

## Main definitions

- `quadraticMap`: the complex quadratic map $q_c(z) = z^2 + c$.
- `filledJuliaSet`: the filled Julia set $K(f) = \{z \in \mathbb{C} \mid \{f^{[n]}(z)\}_n \text{ bounded}\}$.
- `mandelbrotSet`: the Mandelbrot set $\mathcal{M} = \{c \in \mathbb{C} \mid 0 \in K(q_c)\}$.
- `filledJuliaSetOn`: the non-escaping set $K(f, U') = \{z \in \mathbb{C} \mid \forall k,\; f^{[k]}(z) \in U'\}$.
- `IsPolynomialLike`: proper holomorphic surjection $f \colon U' \to U$ between bounded simply
  connected domains with $\overline{U'} \subseteq U$.
- `IsPolynomialLikeDegTwo`: degree-$2$ polynomial-like map with a unique critical point and
  $2$-to-$1$ non-critical fibers.
- `nonEscapingParamSet`: the connectedness locus $M(F) = \{\lambda \in W \mid \forall k,\;
  F_\lambda^{[k]}(c(\lambda)) \in U'_\lambda\}$.
- `IsMandelbrotLikeFamily`: analytic Mandelbrot-like family of degree-$2$ polynomial-like maps
  over $\Lambda \supseteq W$ with continuous tubular trivialization, boundary escape, and winding
  number $1$.

## Main theorem

- `douadyHubbard_straightening_mandelbrotLike`: every Mandelbrot-like analytic family admits a
  straightening map $\chi \colon \mathbb{C} \to \mathbb{C}$ conjugating each fiber $F_\lambda$
  ($\lambda \in \Lambda$) on $K(F_\lambda, U'_\lambda)$ to $q_{\chi(\lambda)}$ on
  $K(q_{\chi(\lambda)})$ and restricting to a homeomorphism $M(F) \simeq_t \mathcal{M}$.
-/

namespace LeanEval.Dynamics.DouadyHubbardStraightening

open Function Metric Set Topology

/-- The complex quadratic map $q_c(z) = z^2 + c$. -/
def quadraticMap (c z : ℂ) : ℂ :=
  z ^ 2 + c

/-- The filled Julia set $K(f) = \{z \in \mathbb{C} \mid \{f^{[n]}(z)\}_{n \in \mathbb{N}}
\text{ is bounded}\}$. -/
def filledJuliaSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z)}

/-- The Mandelbrot set $\mathcal{M} = \{c \in \mathbb{C} \mid 0 \in K(q_c)\}$. -/
def mandelbrotSet : Set ℂ :=
  {c : ℂ | (0 : ℂ) ∈ filledJuliaSet (quadraticMap c)}

/-- The non-escaping (filled Julia) set of $f \colon \mathbb{C} \to \mathbb{C}$ relative to a
domain $U' \subseteq \mathbb{C}$, consisting of all points whose forward orbit remains in $U'$. -/
def filledJuliaSetOn (f : ℂ → ℂ) (U' : Set ℂ) : Set ℂ :=
  {z : ℂ | ∀ k : ℕ, f^[k] z ∈ U'}

/-- `filledJuliaSetOn f U'` is forward-invariant under `f`. -/
lemma mapsTo_filledJuliaSetOn (f : ℂ → ℂ) (U' : Set ℂ) :
    Set.MapsTo f (filledJuliaSetOn f U') (filledJuliaSetOn f U') :=
  fun _ hz k ↦ by simpa [Function.iterate_succ_apply] using hz (k + 1)

/-- A Douady–Hubbard **polynomial-like map** $f \colon U' \to U$: a proper holomorphic surjection
between bounded simply connected open subsets $U', U \subset \mathbb{C}$ with
$\overline{U'} \subseteq U$. -/
structure IsPolynomialLike (f : ℂ → ℂ) (U' U : Set ℂ) : Prop where
  /-- The domain $U'$ is open. -/
  isOpen_domain : IsOpen U'
  /-- The codomain $U$ is open. -/
  isOpen_codomain : IsOpen U
  /-- The domain $U'$ is bounded. -/
  isBounded_domain : Bornology.IsBounded U'
  /-- The codomain $U$ is bounded. -/
  isBounded_codomain : Bornology.IsBounded U
  /-- The domain $U'$ is simply connected. -/
  isSimplyConnected_domain : IsSimplyConnected U'
  /-- The codomain $U$ is simply connected. -/
  isSimplyConnected_codomain : IsSimplyConnected U
  /-- The closure of the domain is contained in the codomain. -/
  closure_subset : closure U' ⊆ U
  /-- $f$ is complex differentiable on $U'$. -/
  differentiableOn : DifferentiableOn ℂ f U'
  /-- $f$ maps $U'$ onto $U$. -/
  image_eq : f '' U' = U
  /-- Preimages of compact subsets of $U$ inside $U'$ are compact (properness). -/
  isCompact_preimage : ∀ K : Set ℂ, IsCompact K → K ⊆ U → IsCompact (U' ∩ f ⁻¹' K)

/-- A **degree-$2$ polynomial-like map** $f \colon U' \to U$: a polynomial-like map possessing a
unique critical point $c_0 \in U'$, such that the critical value $f(c_0)$ has singleton fiber
$\{c_0\}$ and every non-critical value $w \in U \setminus \{f(c_0)\}$ has exactly two preimages
in $U'$. -/
structure IsPolynomialLikeDegTwo (f : ℂ → ℂ) (U' U : Set ℂ) : Prop
    extends IsPolynomialLike f U' U where
  /-- Existence and uniqueness of the critical point in $U'$. -/
  existsUnique_critPt : ∃! c₀ : ℂ, c₀ ∈ U' ∧ deriv f c₀ = 0
  /-- The critical value has singleton preimage $\{c_0\}$ in $U'$. -/
  preimage_critVal : ∀ c₀ ∈ U', deriv f c₀ = 0 → U' ∩ f ⁻¹' {f c₀} = {c₀}
  /-- Every non-critical value in $U$ has exactly two preimages in $U'$. -/
  ncard_preimage_ne_critVal :
    ∀ w ∈ U, ∀ c₀ ∈ U', deriv f c₀ = 0 → w ≠ f c₀ → (U' ∩ f ⁻¹' {w}).ncard = 2

/-- The non-escaping parameter set (connectedness locus) of a family $F_\lambda$ with domains
$U'_\lambda$ and critical-point curve $\lambda \mapsto c(\lambda)$ inside a compact parameter
region $W \subseteq \mathbb{C}$. -/
def nonEscapingParamSet (F : ℂ → ℂ → ℂ) (U' : ℂ → Set ℂ) (W : Set ℂ) (critPt : ℂ → ℂ) :
    Set ℂ :=
  {lam ∈ W | ∀ k : ℕ, (F lam)^[k] (critPt lam) ∈ U' lam}

/-- A Douady–Hubbard **Mandelbrot-like analytic family of degree $2$** (Douady–Hubbard 1985,
Ch. IV): a holomorphically varying family $F_\lambda \colon U'_\lambda \to U_\lambda$ of
degree-$2$ polynomial-like maps over an open parameter domain $\Lambda \subseteq \mathbb{C}$,
equipped with a compact closed Jordan parameter disc $W \subseteq \Lambda$, a positively oriented
piecewise-$C^1$ boundary parametrization $\gamma \colon [0, 1] \to \partial W$, a holomorphic
critical-point section $c \colon \Lambda \to \mathbb{C}$, a continuous tubular trivialization of
$(U', U)$ over $\Lambda$, critical-value escape into $U_\lambda \setminus U'_\lambda$ on
$\partial W$, and winding number $1$ of $F_{\gamma(t)}(c(\gamma(t))) - c(\gamma(t))$ around $0$. -/
structure IsMandelbrotLikeFamily (F : ℂ → ℂ → ℂ) (U' U : ℂ → Set ℂ) (Λ W : Set ℂ)
    (critPt : ℂ → ℂ) (γ : ℝ → ℂ) : Prop where
  /-- The parameter domain $\Lambda$ is open. -/
  isOpen_param : IsOpen Λ
  /-- The closed parameter disc $W$ is compact. -/
  isCompact_disc : IsCompact W
  /-- The closed parameter disc $W$ lies inside $\Lambda$. -/
  disc_subset : W ⊆ Λ
  /-- $W$ is the closure of its interior. -/
  disc_eq_closure_interior : W = closure (interior W)
  /-- The interior of $W$ is a Jordan domain. -/
  isJordanDomain_interior : TauCeti.IsJordanDomain (interior W)
  /-- The boundary parametrization $\gamma$ is piecewise $C^1$ on $[0, 1]$. -/
  isPiecewiseC1On_boundary : TauCeti.IsPiecewiseC1On γ 0 1
  /-- The boundary parametrization $\gamma$ is closed. -/
  boundary_closed : γ 0 = γ 1
  /-- The trace of $\gamma$ on $[0, 1]$ equals $\partial W$. -/
  boundary_image_eq : γ '' Set.Icc 0 1 = frontier W
  /-- $\gamma$ has winding number $1$ around every point of $\mathrm{int}(W)$. -/
  windingNumber_interior : ∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1
  /-- $\gamma$ has winding number $0$ around every point outside $W$. -/
  windingNumber_exterior : ∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0
  /-- Each fiber map $F_\lambda \colon U'_\lambda \to U_\lambda$ is degree-$2$ polynomial-like. -/
  fiber_degTwo : ∀ lam ∈ Λ, IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam)
  /-- The critical point $c(\lambda)$ belongs to $U'_\lambda$. -/
  critPt_mem : ∀ lam ∈ Λ, critPt lam ∈ U' lam
  /-- The derivative of $F_\lambda$ vanishes at $c(\lambda)$. -/
  deriv_critPt : ∀ lam ∈ Λ, deriv (F lam) (critPt lam) = 0
  /-- The critical-point section $\lambda \mapsto c(\lambda)$ is holomorphic on $\Lambda$. -/
  differentiableOn_critPt : DifferentiableOn ℂ critPt Λ
  /-- The domain tube $\{(\lambda, z) \mid \lambda \in \Lambda,\; z \in U'_\lambda\}$ is open. -/
  isOpen_domainTube : IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1}
  /-- The codomain tube $\{(\lambda, z) \mid \lambda \in \Lambda,\; z \in U_\lambda\}$ is open. -/
  isOpen_codomainTube : IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1}
  /-- The family map $(\lambda, z) \mapsto F_\lambda(z)$ is jointly holomorphic on the domain tube. -/
  differentiableOn_family :
    DifferentiableOn ℂ (Function.uncurry F) {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1}
  /-- Existence of a continuous tubular trivialization of $(U', U)$ over $\Lambda$. -/
  exists_trivialization :
    ∃ Φ' Φ : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry Φ') (Λ ×ˢ Metric.closedBall 0 1) ∧
      ContinuousOn (Function.uncurry Φ) (Λ ×ˢ Metric.closedBall 0 1) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ' lam) (Metric.closedBall 0 1) ∧
        Φ' lam '' Metric.ball 0 1 = U' lam ∧
        Φ' lam '' Metric.closedBall 0 1 = closure (U' lam)) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ lam) (Metric.closedBall 0 1) ∧
        Φ lam '' Metric.ball 0 1 = U lam ∧
        Φ lam '' Metric.closedBall 0 1 = closure (U lam))
  /-- Along $\partial W$, the critical value escapes into $U_\lambda \setminus U'_\lambda$. -/
  critVal_escape_frontier : ∀ lam ∈ frontier W, F lam (critPt lam) ∈ U lam \ U' lam
  /-- The critical displacement $F_{\gamma(t)}(c(\gamma(t))) - c(\gamma(t))$ winds once around $0$
  along $\partial W$. -/
  windingNumber_critDisp :
    TauCeti.Contour.windingNumber (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1

/-- **Douady–Hubbard Straightening Theorem for Mandelbrot-Like Families**
(A. Douady and J. H. Hubbard, *On the dynamics of polynomial-like mappings*, Ann. Sci. Éc. Norm.
Supér. (4) **18** (1985), no. 2, 287–343, Theorem 1, p. 296, and Ch. IV / Theorem 4, pp. 324–326;
DOI: `10.24033/asens.1491`): for every Mandelbrot-like analytic family of degree $2$, there exists
a straightening map $\chi \colon \mathbb{C} \to \mathbb{C}$ such that:
1. for every parameter $\lambda \in \Lambda$, the fiber map $F_\lambda \colon U'_\lambda \to
   U_\lambda$ is topologically conjugate on its filled Julia set $K(F_\lambda, U'_\lambda)$ to the
   complex quadratic map $q_{\chi(\lambda)}(z) = z^2 + \chi(\lambda)$ on $K(q_{\chi(\lambda)})$;
2. the restriction of $\chi$ to the non-escaping parameter set $M(F, U', W, c)$ is a homeomorphism
   onto the Mandelbrot set $\mathcal{M}$. -/
@[eval_problem]
theorem douadyHubbard_straightening_mandelbrotLike
    {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {critPt : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    ∃ χ : ℂ → ℂ,
      (∀ lam ∈ Λ,
        ∃ φ : filledJuliaSetOn (F lam) (U' lam) ≃ₜ
            filledJuliaSet (quadraticMap (χ lam)),
          ∀ z : filledJuliaSetOn (F lam) (U' lam),
            (φ ⟨F lam z.1, mapsTo_filledJuliaSetOn (F lam) (U' lam) z.2⟩ : ℂ) =
              quadraticMap (χ lam) (φ z : ℂ)) ∧
      ∃ ψ : nonEscapingParamSet F U' W critPt ≃ₜ mandelbrotSet,
        ∀ lam : nonEscapingParamSet F U' W critPt, (ψ lam : ℂ) = χ lam.1 := by
  sorry

end LeanEval.Dynamics.DouadyHubbardStraightening
