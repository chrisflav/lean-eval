import Mathlib
import EvalTools.Markers

namespace LeanEval.SetTheory.TodorcevicMMBanachBiorthogonal

/-!
# Todorčević's Martin's Maximum Theorem on Biorthogonal Systems in Nonseparable Banach Spaces

Under Martin's Maximum ($\mathrm{MM}$), every nonseparable real Banach space $X$ admits an
$\omega_1$-indexed continuous biorthogonal system $(x_\alpha, f_\alpha)_{\alpha < \omega_1}$ with
$x_\alpha \in X$, $f_\alpha \in X^*$, $f_\alpha(x_\alpha) = 1$, and $f_\alpha(x_\beta) = 0$ for
$\alpha \ne \beta$.

This theorem is due to S. Todorčević (*Biorthogonal systems and quotient spaces via Baire category
methods*, *Math. Ann.* **335** (2006), no. 3, 687–715; see also P. Hájek, V. Montesinos Santalucía,
J. Vanderwerff, and V. Zizler, *Biorthogonal Systems in Banach Spaces*, CMS Books in Mathematics,
Springer, New York, 2008, Chapter 4). Together with Kunen's $\mathsf{CH}$ construction of a nonseparable
$C(K, \mathbb{R})$ space with no uncountable biorthogonal system, it establishes the ZFC
independence of the existence of uncountable biorthogonal systems in arbitrary nonseparable Banach
spaces.

## Definitions

- `IsBiorthogonal`: continuous biorthogonal system $(x_i, f_i)$ in a seminormed space over a
  nontrivially normed field.
- `IsDense`, `IsDenseBelow`, `IsGeneric`: standard forcing-preorder notions (with $q \le p$
  meaning $q$ is stronger than $p$).
- `IsForcingClubName`, `PreservesStationaryOmegaOne`: order-theoretic characterization of forcing
  $\omega_1$-club names and stationary-preserving forcing preorders (without metamathematical
  forcing syntax).
- `MartinsMaximumAt`, `MartinsMaximum`: Foreman–Magidor–Shelah's forcing axiom $\mathrm{MM}(\kappa)$
  and $\mathrm{MM} = \mathrm{MM}(\aleph_1)$.
-/

open scoped Cardinal Ordinal

universe u

/-- Continuous **biorthogonality** of a vector family `x : ι → E` and a continuous dual family
`f : ι → StrongDual 𝕜 E`, requiring `f i (x i) = 1` for every `i` and `f i (x j) = 0` whenever
`i ≠ j`. -/
def IsBiorthogonal {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0

/-- A subset `D ⊆ P` of a forcing preorder `(P, ≤)` (where `q ≤ p` means `q` strengthens `p`) is
**dense** if every condition admits a strengthening in `D`. -/
def IsDense {P : Type*} [Preorder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ≤ p, q ∈ D

/-- A subset `D ⊆ P` of a forcing preorder `(P, ≤)` is **dense below** `p : P` if every
strengthening `q ≤ p` admits a further strengthening `r ≤ q` in `D`. -/
def IsDenseBelow {P : Type*} [Preorder P] (p : P) (D : Set P) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, r ∈ D

/-- An order filter `G : Order.PFilter P` is **`𝒟`-generic** for a family `𝒟 : Set (Set P)` if
`G` meets every `D ∈ 𝒟`. -/
def IsGeneric {P : Type*} [Preorder P] (𝒟 : Set (Set P)) (G : Order.PFilter P) : Prop :=
  ∀ D ∈ 𝒟, (D ∩ (G : Set P)).Nonempty

/-- A family `C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P` of subsets of a forcing preorder
`P` is a **forcing `ω₁`-club name** if each `C α` is downward closed (`IsLowerSet`), the union
`⋃ β ≥ α, C β` is dense in `P` for every `α < ω₁`, and for every limit ordinal `α < ω₁` and
condition `p : P`, density below `p` of `⋃ γ ∈ [β, α), C γ` for all `β < α` implies density below
`p` of `C α`. -/
def IsForcingClubName {P : Type u} [Preorder P]
    (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P) : Prop :=
  (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsLowerSet (C α)) ∧
    (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
      IsDense (⋃ (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : α ≤ β), C β)) ∧
    (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), Order.IsSuccLimit α.1 → ∀ p : P,
      (∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), β < α →
        IsDenseBelow p
          (⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : β ≤ γ ∧ γ < α), C γ))
      → IsDenseBelow p (C α))

/-- A forcing preorder `P : Type u` **preserves stationary subsets of `ω₁`** if every stationary
subset `S ⊆ ω₁` meets every forcing `ω₁`-club name `C` below every condition `p : P`. -/
def PreservesStationaryOmegaOne (P : Type u) [Preorder P] : Prop :=
  ∀ (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))), IsStationary S →
    ∀ (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P), IsForcingClubName C →
      ∀ p : P, ∃ q ≤ p, ∃ α ∈ S, q ∈ C α

/-- **Martin's Maximum at `κ`** (`MM(κ)`): for every nonempty forcing preorder `P : Type u`
preserving stationary subsets of `ω₁` and every family `𝒟 : Set (Set P)` of dense subsets of `P`
with `#𝒟 ≤ κ`, there exists a `𝒟`-generic filter `G : Order.PFilter P`. -/
def MartinsMaximumAt (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P], PreservesStationaryOmegaOne P →
    ∀ (𝒟 : Set (Set P)), (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ →
      ∃ G : Order.PFilter P, IsGeneric 𝒟 G

/-- Foreman–Magidor–Shelah's **Martin's Maximum** (`MM`), defined as `MM(ℵ₁)`. -/
def MartinsMaximum : Prop :=
  MartinsMaximumAt (Cardinal.aleph 1 : Cardinal.{u})

/-- **Todorčević's `MM` Nonseparable Banach Space Biorthogonal Theorem** (S. Todorčević,
*Biorthogonal systems and quotient spaces via Baire category methods*, *Math. Ann.* **335** (2006),
no. 3, 687–715, DOI: `10.1007/s00208-006-0762-7`; see also P. Hájek, V. Montesinos Santalucía,
J. Vanderwerff, and V. Zizler, *Biorthogonal Systems in Banach Spaces*, CMS Books in Mathematics,
Springer, New York, 2008, Chapter 4, DOI: `10.1007/978-0-387-68915-9`; and M. Foreman, M. Magidor,
and S. Shelah, *Martin's Maximum, saturated ideals, and non-regular ultrafilters. Part I*,
*Ann. of Math.* (2) **127** (1988), no. 1, 1–47, DOI: `10.2307/1971415`):
under Martin's Maximum (`MM`), every nonseparable real Banach space `X : Type u` admits an
`ω₁`-indexed continuous biorthogonal system. -/
@[eval_problem]
theorem todorcevic_exists_omega_one_isBiorthogonal_of_mm
    (hmm : MartinsMaximum.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hns : ¬ TopologicalSpace.SeparableSpace X) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
      IsBiorthogonal x f := by
  sorry

end LeanEval.SetTheory.TodorcevicMMBanachBiorthogonal
