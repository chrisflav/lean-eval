import Mathlib
import EvalTools.Markers

namespace LeanEval.SetTheory.ShelahPcfCoveringSSH

/-!
# Shelah's PCF Covering Bound at Countable Cofinality under SSH

Under Shelah's Strong Hypothesis ($\mathrm{SSH}$: $\mathrm{pp}(\lambda) = \lambda^+$ for every
singular cardinal $\lambda$), every uncountable cardinal $\tau > \aleph_0$ of countable cofinality
$\mathrm{cf}(\tau) = \aleph_0$ satisfies $\mathrm{cof}([\tau]^{\le \omega}) \le \tau^+$.

This is the countable-cofinality core of Shelah's PCF covering theorem under $\mathrm{SSH}$
(Shelah 1993, *Advances in Cardinal Arithmetic*; Shelah 1994, *Cardinal Arithmetic*, Oxford Logic
Guides 29, Ch. II, Theorem 5.4 and Conclusion 5.5). Combined with an elementary ZFC diagonalization
lower bound ($\tau^+ \le \mathrm{cof}([\tau]^{\le \omega})$ for $\mathrm{cf}(\tau) = \aleph_0$) and
transfinite induction on $\tau$, it determines $\mathrm{cof}([\tau]^{\le \omega})$ for all
uncountable cardinals $\tau > \aleph_0$ under $\mathrm{SSH}$.
-/

open scoped Cardinal Ordinal

universe u

/-- The poset $[X]^{\le \omega}$ of countable subsets of a type $X$, ordered by inclusion. -/
abbrev CountableSubsetPoset (X : Type*) : Type _ :=
  {C : Set X // C.Countable}

/-- Shelah's strict ideal order $f <_J g$ on $\prod_{i \in \iota} \alpha_i$: the set of
coordinates where $f(i) < g(i)$ fails belongs to the ideal $J$. -/
def IdealLt {ι : Type*} {α : ι → Type*} [∀ i, LT (α i)]
    (J : Order.Ideal (Set ι)) (f g : ∀ i, α i) : Prop :=
  {i : ι | ¬ f i < g i} ∈ J

/-- A regular cardinal $\kappa$ is a *true cofinality* of $(\prod_{i \in \iota} \alpha_i, <_J)$
if $J$ is a proper ideal on $\iota$ and there exists a strictly $<_J$-increasing cofinal sequence
$f : \kappa.\mathrm{ord}.\mathrm{ToType} \to \prod_{i \in \iota} \alpha_i$. -/
def IsTrueCofinality {ι : Type*} (J : Order.Ideal (Set ι))
    (α : ι → Type*) [∀ i, Preorder (α i)] (κ : Cardinal.{u}) : Prop :=
  J.IsProper ∧ κ.IsRegular ∧
  ∃ f : κ.ord.ToType → ∀ i, α i,
    (∀ ⦃x y : κ.ord.ToType⦄, x < y → IdealLt J (f x) (f y)) ∧
    ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, IdealLt J g (f x)

/-- **Shelah's pseudo-power** $\mathrm{pp}(\lambda)$ for a cardinal $\lambda$: the supremum of all
true cofinalities $\mathrm{tcf}(\prod_{i \in \iota} a_i / J)$ where $\#\iota \le
\mathrm{cf}(\lambda)$, $\#\iota < \lambda$, each $a_i < \lambda$ is regular, and
$\lim_J a_i = \lambda$ (i.e. $\{i \mid a_i \le \mu\} \in J$ for every $\mu < \lambda$). -/
noncomputable def pseudoPower (lam : Cardinal.{u}) : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} |
    ∃ (ι : Type u) (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)),
      #ι ≤ lam.ord.cof ∧ #ι < lam ∧
      (∀ i, (a i).IsRegular ∧ a i < lam) ∧
      (∀ μ < lam, {i : ι | a i ≤ μ} ∈ J) ∧
      IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ}

/-- **Shelah's Strong Hypothesis** ($\mathrm{SSH}$) in universe `u`: every singular cardinal
$\lambda$ satisfies $\mathrm{pp}(\lambda) = \lambda^+$. -/
def ShelahStrongHypothesis : Prop :=
  ∀ lam : Cardinal.{u}, lam.IsSingular → pseudoPower lam = Order.succ lam

/-- **Shelah's PCF Covering Bound at Countable Cofinality under $\mathrm{SSH}$** (Shelah 1993,
*Advances in Cardinal Arithmetic*; Shelah 1994, *Cardinal Arithmetic*, Oxford Logic Guides 29,
Ch. II, Theorem 5.4 and Conclusion 5.5): under Shelah's Strong Hypothesis
(`ShelahStrongHypothesis`), every uncountable cardinal $\tau > \aleph_0$ of countable cofinality
$\mathrm{cf}(\tau) = \aleph_0$ satisfies $\mathrm{cof}([\tau]^{\le \omega}) \le \tau^+$. -/
@[eval_problem]
theorem shelah_cof_countableSubsetPoset_le_succ_of_ssh {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hτ : ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ := by
  sorry

end LeanEval.SetTheory.ShelahPcfCoveringSSH
