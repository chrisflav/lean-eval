import Mathlib.Dynamics.Minimal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UniformSpace.Defs
import EvalTools.Markers

/-!
# The Veech–Ellis Structure Theorem for Metrizable Point-Distal Flows

Every minimal continuous action of a countable group `G` on a compact metrizable uniform space `X`
possessing at least one distal point admits a compact metrizable minimal strictly almost-isometric
(`AI`) almost one-to-one extension `π : Y → X`.

## Main Definitions

* `Proximal`: two points `x, y : X` are proximal under `M` if `(m • x, m • y)` visits every
  entourage `V ∈ 𝓤 X`.
* `IsDistalPt`: a point `x : X` is a distal point if no distinct point `y : X` is proximal to `x`.
* `IsFactorMap`: a continuous, surjective, `M`-equivariant map between topological `M`-spaces.
* `IsAlmostOneToOneFactor`: a factor map having at least one singleton fiber (equivalently, for
  minimal compact metrizable group actions, a dense `G_δ` set of singleton fibers).
* `IsIsometricFactor`: a factor map admitting a continuous `M`-invariant fiberwise metric on the
  fibered product `X ×_Y X`.
* `StrictlyAITower` and `IsStrictlyAI`: an ordinal-indexed inverse system of compact metrizable
  minimal `G`-spaces starting from a one-point space, built by almost one-to-one and isometric
  successor extensions and inverse limits at limit ordinals, with top stage `G`-equivariantly
  homeomorphic to `X`.

## References

* W. A. Veech, *Point-distal flows*, Amer. J. Math. **92** (1970), 205–242, Theorem 1.2
  (DOI: `10.2307/2373504`).
* R. Ellis, *The Veech structure theorem*, Trans. Amer. Math. Soc. **186** (1973), 203–218,
  Theorem 7.3 (DOI: `10.1090/S0002-9947-1973-0350712-1`).
* J. de Vries, *Elements of Topological Dynamics*, Mathematics and its Applications, vol. 257,
  Kluwer Academic Publishers, 1993, Theorem VI.4.26 (ISBN: `978-0-7923-2287-0`).
-/

namespace LeanEval.Dynamics.VeechPointDistalStructure

open Function Set TopologicalSpace
open scoped Uniformity

universe u

/-- Two points `x, y : X` in a uniform space are *proximal* under an action of `M` if for every
entourage `V ∈ 𝓤 X` there exists `m : M` such that `(m • x, m • y) ∈ V`. -/
def Proximal (M : Type*) {X : Type*} [UniformSpace X] [SMul M X] (x y : X) : Prop :=
  ∀ V ∈ 𝓤 X, ∃ m : M, (m • x, m • y) ∈ V

/-- A point `x : X` is a *distal point* under `M` if every point `y : X` proximal to `x` under `M`
equals `x`. -/
def IsDistalPt (M : Type*) {X : Type*} [UniformSpace X] [SMul M X] (x : X) : Prop :=
  ∀ y : X, Proximal M x y → x = y

/-- A map `π : X → Y` between topological `M`-spaces is a *factor map* if it is continuous,
surjective, and `M`-equivariant. -/
def IsFactorMap (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (π : X → Y) : Prop :=
  Continuous π ∧ Surjective π ∧ ∀ m : M, ∀ x : X, π (m • x) = m • π x

/-- A factor map `π : X → Y` of `M`-spaces is an *almost one-to-one extension* if there exists at
least one point `y : Y` whose fiber `π ⁻¹' {y}` is a singleton. -/
def IsAlmostOneToOneFactor (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (π : X → Y) : Prop :=
  IsFactorMap M π ∧ ∃ y : Y, ∃! x : X, π x = y

/-- A factor map `π : X → Y` of `M`-spaces is an *isometric extension* if the fibered product
`{(x₁, x₂) : X × X | π x₁ = π x₂}` admits a continuous, `M`-invariant function to `ℝ` restricting
to a metric on each fiber. -/
def IsIsometricFactor (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (π : X → Y) : Prop :=
  IsFactorMap M π ∧ ∃ d : {p : X × X // π p.1 = π p.2} → ℝ,
    Continuous d ∧ (∀ p, 0 ≤ d p) ∧ (∀ x : X, d ⟨(x, x), rfl⟩ = 0) ∧
    (∀ p, d p = 0 → p.1.1 = p.1.2) ∧ (∀ p, d ⟨(p.1.2, p.1.1), p.2.symm⟩ = d p) ∧
    (∀ x₁ x₂ x₃ (h₁₂ : π x₁ = π x₂) (h₂₃ : π x₂ = π x₃),
      d ⟨(x₁, x₃), h₁₂.trans h₂₃⟩ ≤ d ⟨(x₁, x₂), h₁₂⟩ + d ⟨(x₂, x₃), h₂₃⟩) ∧
    (∀ (m : M) (x₁ x₂ : X) (h : π x₁ = π x₂) (hm : π (m • x₁) = π (m • x₂)),
      d ⟨(m • x₁, m • x₂), hm⟩ = d ⟨(x₁, x₂), h⟩)

/-- A transfinite *strictly almost-isometric (`AI`) tower* for a minimal action of a group `G` on a
uniform space `X` is an ordinal-indexed inverse system `(X_β)_{β ≤ α}` of compact metrizable
minimal `G`-spaces starting at a one-point space `X_0`, with almost one-to-one or isometric
successor steps, inverse-limit bijectivity at limit ordinals, and top stage `X_α`
`G`-equivariantly homeomorphic to `X`. -/
structure StrictlyAITower (G : Type*) (X : Type u) [Group G] [UniformSpace X] [MulAction G X] where
  /-- Ordinal height of the inverse tower. -/
  α : Ordinal.{0}
  /-- Underlying carrier space at each ordinal stage `i ≤ α`. -/
  space : Set.Iic α → Type u
  /-- Uniform structure on each stage space. -/
  instUniform : ∀ i, UniformSpace (space i)
  /-- Compactness of each stage space. -/
  instCompact : ∀ i, CompactSpace (space i)
  /-- Metrizability of each stage space. -/
  instMetrizable : ∀ i, MetrizableSpace (space i)
  /-- Group action of `G` on each stage space. -/
  instAction : ∀ i, MulAction G (space i)
  /-- Continuity of each group element translation on each stage space. -/
  instContSMul : ∀ i, ContinuousConstSMul G (space i)
  /-- Minimality of the `G`-action on each stage space. -/
  instMinimal : ∀ i, MulAction.IsMinimal G (space i)
  /-- Bonding factor maps `X_j → X_i` for `i ≤ j ≤ α`. -/
  proj : ∀ ⦃i j : Set.Iic α⦄, i ≤ j → space j → space i
  /-- Every bonding map is a `G`-factor map. -/
  isFactorMap_proj : ∀ ⦃i j : Set.Iic α⦄ (hij : i ≤ j), IsFactorMap G (proj hij)
  /-- Reflexivity of bonding maps. -/
  proj_refl : ∀ (i : Set.Iic α) (x : space i), proj (le_refl i) x = x
  /-- Functoriality of bonding maps under composition. -/
  proj_comp : ∀ ⦃i j k : Set.Iic α⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : space k),
    proj hij (proj hjk x) = proj (hij.trans hjk) x
  /-- Dichotomy at successor stages: every step `X_{β+1} → X_β` is almost one-to-one or
  isometric. -/
  step : ∀ (β : Ordinal.{0}) (hβ : β < α),
    IsAlmostOneToOneFactor G (proj (show (⟨β, hβ.le⟩ : Set.Iic α) ≤
      ⟨Order.succ β, Order.succ_le_of_lt hβ⟩ from Order.le_succ β)) ∨
    IsIsometricFactor G (proj (show (⟨β, hβ.le⟩ : Set.Iic α) ≤
      ⟨Order.succ β, Order.succ_le_of_lt hβ⟩ from Order.le_succ β))
  /-- Inverse-limit bijectivity at limit ordinals `β ≤ α`. -/
  limit_bijective : ∀ (β : Ordinal.{0}) (hβ : β ≤ α), Order.IsSuccLimit β →
    Bijective (fun (x : space ⟨β, hβ⟩) ↦
      (⟨fun (γ : Set.Iio β) ↦
          proj (show (⟨γ.1, γ.2.le.trans hβ⟩ : Set.Iic α) ≤ ⟨β, hβ⟩ from γ.2.le) x,
        fun ⦃γ₁ γ₂ : Set.Iio β⦄ (h₁₂ : γ₁ ≤ γ₂) ↦ proj_comp
          (show (⟨γ₁.1, γ₁.2.le.trans hβ⟩ : Set.Iic α) ≤ ⟨γ₂.1, γ₂.2.le.trans hβ⟩ from h₁₂)
          (show (⟨γ₂.1, γ₂.2.le.trans hβ⟩ : Set.Iic α) ≤ ⟨β, hβ⟩ from γ₂.2.le) x⟩ :
        {f : ∀ γ : Set.Iio β, space ⟨γ.1, γ.2.le.trans hβ⟩ //
          ∀ ⦃γ₁ γ₂ : Set.Iio β⦄ (h₁₂ : γ₁ ≤ γ₂),
            proj (show (⟨γ₁.1, γ₁.2.le.trans hβ⟩ : Set.Iic α) ≤
              ⟨γ₂.1, γ₂.2.le.trans hβ⟩ from h₁₂) (f γ₂) = f γ₁}))
  /-- Base stage `X_0` is nonempty. -/
  nonempty_zero : Nonempty (space ⟨0, Set.mem_Iic.mpr zero_le⟩)
  /-- Base stage `X_0` is a subsingleton (hence a single point). -/
  subsingleton_zero : Subsingleton (space ⟨0, Set.mem_Iic.mpr zero_le⟩)
  /-- Homeomorphism from the top stage `X_α` onto `X`. -/
  topHomeomorph : space ⟨α, Set.mem_Iic.mpr le_rfl⟩ ≃ₜ X
  /-- `G`-equivariance of the top-stage homeomorphism. -/
  topHomeomorph_smul : ∀ (g : G) (z : space ⟨α, Set.mem_Iic.mpr le_rfl⟩),
    topHomeomorph (g • z) = g • topHomeomorph z

/-- A group action of `G` on a uniform space `X` is *strictly almost-isometric (`AI`)* if it admits
a transfinite `StrictlyAITower`. -/
def IsStrictlyAI (G : Type*) (X : Type u) [Group G] [UniformSpace X] [MulAction G X] : Prop :=
  Nonempty (StrictlyAITower G X)

/-- **Veech–Ellis Structure Theorem for Metrizable Point-Distal Flows**: every minimal continuous
action of a countable group `G` on a compact metrizable uniform space `X` possessing at least one
distal point admits a compact metrizable minimal strictly almost-isometric (`AI`) almost one-to-one
extension. -/
@[eval_problem]
theorem veech_ellis_point_distal_structure
    {G : Type*} {X : Type u} [Group G] [Countable G] [UniformSpace X] [CompactSpace X]
    [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (hdist : ∃ x₀ : X, IsDistalPt G x₀) :
    ∃ (Y : Type u) (_ : UniformSpace Y) (_ : CompactSpace Y)
      (_ : MetrizableSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
      MulAction.IsMinimal G Y ∧ IsStrictlyAI G Y ∧ ∃ π : Y → X, IsAlmostOneToOneFactor G π := by
  sorry

end LeanEval.Dynamics.VeechPointDistalStructure
