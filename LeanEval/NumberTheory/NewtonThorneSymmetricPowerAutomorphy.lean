import EvalTools.Markers
import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.NumberTheory.LFunctions.Data.Series
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Satake

/-!
# Symmetric-Power Functoriality for Holomorphic Modular Newforms

For every level `N ≥ 1`, integer weight `k ≥ 2`, holomorphic cuspidal newform
`f : HeckeRing.GL2.Newform N k` (of arbitrary nebentypus `f.χ`), and integer `m ≥ 1`, the `m`-th
symmetric-power `L`-function `L(s, Sym^m π_f)` is the `L`-function of an automorphic representation
of `GL_{m+1}(𝔸_ℚ)` (cuspidal when `f` has no CM, by Newton–Thorne 2021; an isobaric sum of unitary
`GL_1` and `GL_2` cuspidal representations when `f` has CM, by Hecke 1920).

Consequently, there exists an `AnalyticLFunctionData` record `L` whose Dirichlet series converges
absolutely on `Re(s) > 1` (Jacquet–Shalika 1981), agrees with the symmetric-power Satake
coefficients `symmPowerCoeff f m n` for all `n` coprime to `N`, and satisfies Dirichlet agreement,
meromorphic continuation, the functional equation, and growth order at most `1` for its entire
completion (Godement–Jacquet 1972). Moreover, when `N` is squarefree, `k` is even, and `f.χ = 1`,
`f` has no CM and is Steinberg twisted by an unramified quadratic character at every prime dividing
`N`, so `L` coincides completely with the explicit entire card `symmPowerLData f m` of conductor
`N ^ m` and archimedean shifts `symmPowerGammaR m` and `symmPowerGammaC k m`.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  *Publ. Math. Inst. Hautes Études Sci.* **134** (2021), 1–116,
  `doi:10.1007/s10240-021-00127-3`.
* J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms, II*,
  *Publ. Math. Inst. Hautes Études Sci.* **134** (2021), 117–152, Theorem A,
  `doi:10.1007/s10240-021-00126-4`.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, *Amer. J. Math.* **103** (1981), 499–558, Theorem 5.3,
  `doi:10.2307/2374103`.
* R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, *Lecture Notes in Math.*
  **260**, Springer, Berlin–New York (1972), `doi:10.1007/BFb0070263`.
* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen.
  Zweite Mitteilung*, *Math. Z.* **6** (1920), 11–51, `doi:10.1007/BF01202991`.
-/

namespace LeanEval.NumberTheory.NewtonThorneSymmetricPowerAutomorphy

noncomputable section

open Complex TauCeti.LFunctions

/-- The unitarily normalized Satake parameters of a newform `f` at `p`, dividing by
`p ^ ((k - 1) / 2)`. -/
def unitarySatakeParameters {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (p : ℕ) : Multiset ℂ :=
  (f.satakeParameters p).map (· / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))

/-- Evaluate a binary function on a two-element list, returning `default` otherwise. -/
def pairListFn {α : Type*} (g : ℂ → ℂ → α) (default : α) : List ℂ → α
  | [x, y] => g x y
  | _ => default

/-- Permutation invariance of `pairListFn` for a symmetric function `g`. -/
lemma pairListFn_perm {α : Type*} (g : ℂ → ℂ → α) (hg : ∀ x y, g x y = g y x)
    (default : α) {l₁ l₂ : List ℂ} (h : List.Perm l₁ l₂) :
    pairListFn g default l₁ = pairListFn g default l₂ := by
  induction h with
  | nil => rfl
  | @cons a l₁ l₂ h _ =>
    cases l₁ with
    | nil => rw [List.perm_nil.mp h.symm]
    | cons b l₁' =>
      cases l₁' with
      | nil => rw [List.perm_singleton.mp h.symm]
      | cons c l₁'' =>
        have hlen := h.length_eq
        cases l₂ with
        | nil => simp at hlen
        | cons b' l₂' =>
          cases l₂' with
          | nil => simp at hlen
          | cons c' l₂'' => rfl
  | swap x y l =>
    cases l with
    | nil =>
      dsimp [pairListFn]
      exact (hg x y).symm
    | cons _ _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical lift of a symmetric binary function on `ℂ` to `Multiset ℂ` via `Quot.lift`,
defaulting to `default` when the cardinality is not `2`. -/
def pairMultisetLift {α : Type*} (g : ℂ → ℂ → α) (hg : ∀ x y, g x y = g y x)
    (default : α) (s : Multiset ℂ) : α :=
  Quot.lift (pairListFn g default) (fun _ _ h ↦ pairListFn_perm g hg default h) s

/-- The local inverse Euler power series of `Sym^m` on an ordered pair `(α, β)`. -/
def symmPowerLocalInvSeriesFn (m : ℕ) (α β : ℂ) : PowerSeries ℂ :=
  ∏ j ∈ Finset.range (m + 1), PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)

/-- Symmetry of `symmPowerLocalInvSeriesFn` in its two Satake parameters. -/
lemma symmPowerLocalInvSeriesFn_comm (m : ℕ) (α β : ℂ) :
    symmPowerLocalInvSeriesFn m α β = symmPowerLocalInvSeriesFn m β α := by
  unfold symmPowerLocalInvSeriesFn
  rw [← Finset.prod_range_reflect]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [show m + 1 - 1 - j = m - j by omega,
      Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm (α ^ j)]

/-- The local inverse Euler power series of `Sym^m` on an unordered pair `s : Multiset ℂ`
(defaulting to `0` when `s.card ≠ 2`), defined canonically via `Quot.lift`. -/
def symmPowerLocalInvSeries (m : ℕ) (s : Multiset ℂ) : PowerSeries ℂ :=
  pairMultisetLift (symmPowerLocalInvSeriesFn m) (symmPowerLocalInvSeriesFn_comm m) 0 s

/-- The `n`-th Dirichlet coefficient of the `m`-th symmetric-power `L`-function of a newform `f`. -/
def symmPowerCoeff {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (m n : ℕ) : ℂ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (symmPowerLocalInvSeries m (unitarySatakeParameters f p)).coeff (n.factorization p)

/-- The conductor `N ^ m` of the `m`-th symmetric-power `L`-function of a squarefree-level,
trivial-nebentypus newform of level `N`. -/
def symmPowerConductor (N m : ℕ) [NeZero N] : ℕ+ :=
  ⟨N ^ m, pow_pos (NeZero.pos N) m⟩

/-- The real archimedean gamma shifts of the `m`-th symmetric-power `L`-function in even weight. -/
def symmPowerGammaR (m : ℕ) : Multiset ℂ :=
  if Even m then {if Even (m / 2) then (0 : ℂ) else 1} else 0

/-- The complex archimedean gamma shifts of the `m`-th symmetric-power `L`-function in weight `k`. -/
def symmPowerGammaC (k : ℤ) (m : ℕ) : Multiset ℂ :=
  if Even m then (Finset.Icc 1 (m / 2)).val.map (fun l : ℕ ↦ (l : ℂ) * ((k : ℂ) - 1))
  else (Finset.range (m / 2 + 1)).val.map (fun l : ℕ ↦ ((l : ℂ) + 1 / 2) * ((k : ℂ) - 1))

/-- The canonical `AnalyticLFunctionData` record attached to the `m`-th symmetric-power
`L`-function of `f` (matching `L(s, Sym^m π_f)` when `N` is squarefree, `k` is even, and
`f.χ = 1`). -/
def symmPowerLData {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (m : ℕ) : AnalyticLFunctionData :=
  AnalyticLFunctionData.ofSeries (symmPowerCoeff f m) (symmPowerConductor N m)
    (symmPowerGammaR m) (symmPowerGammaC k m)
    (if m = 0 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0)

/-- **Newton–Thorne Symmetric-Power Functoriality and Automorphic `L`-Function Theorem**
(Newton and Thorne, *Publ. Math. Inst. Hautes Études Sci.* **134** (2021), 1–116 and 117–152,
Theorem A; Hecke, *Math. Z.* **6** (1920), 11–51; Godement and Jacquet, LNM **260**, Springer
(1972); Jacquet and Shalika, *Amer. J. Math.* **103** (1981), 499–558, Theorem 5.3):

For every level `N ≥ 1`, integer weight `k ≥ 2`, cuspidal newform `f : HeckeRing.GL2.Newform N k`,
and integer `m ≥ 1`, there exists an automorphic `L`-function record `L : AnalyticLFunctionData`
representing `L(s, Sym^m π_f)` whose Dirichlet series converges absolutely on `1 < s.re`, matches
`symmPowerCoeff f m n` for all `n` coprime to `N`, satisfies Dirichlet agreement, meromorphic
continuation, functional equation, and growth order at most `1` for its entire completion, and
coincides with `symmPowerLData f m` whenever `N` is squarefree, `k` is even, and `f.χ = 1`. -/
@[eval_problem]
theorem newform_symmPower_automorphy {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N k) {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : AnalyticLFunctionData,
      (∀ s : ℂ, 1 < s.re → LSeriesSummable L.coeff s) ∧
      (∀ n : ℕ, n.Coprime N → L.coeff n = symmPowerCoeff f m n) ∧
      L.HasDirichletAgreement ∧
      L.HasMeromorphicContinuation ∧
      L.HasFunctionalEquation ∧
      TauCeti.OrderLE L.entireCompletion 1 ∧
      (Squarefree N → Even k → f.χ = 1 → L = symmPowerLData f m) := by
  sorry

end

end LeanEval.NumberTheory.NewtonThorneSymmetricPowerAutomorphy
