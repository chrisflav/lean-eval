import Mathlib
import EvalTools.Markers

/-!
# Faber–Pandharipande $\lambda_g$-Theorem

Let $\overline{\mathcal{M}}_{g,n}$ denote the Deligne–Mumford moduli stack of stable $n$-pointed
curves of genus $g$, equipped with the cotangent line classes $\psi_1, \dots, \psi_n \in
A^1(\overline{\mathcal{M}}_{g,n})$ and the Hodge classes $\lambda_k = c_k(\mathbb{E}) \in
A^k(\overline{\mathcal{M}}_{g,n})$ of the rank-$g$ Hodge bundle $\mathbb{E} = \pi_* \omega_\pi$.

The Faber–Pandharipande $\lambda_g$-theorem (originally conjectured by Faber and Pandharipande in
2000 and proved in 2003) evaluates all top linear Hodge integrals: for every $g, n \in \mathbb{N}$
with $2g + n > 2$ and all $b_1, \dots, b_n \in \mathbb{N}$ satisfying
$\sum_{i=1}^n b_i = 2g - 3 + n$,
$$
  \int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_g
  = \binom{2g - 3 + n}{b_1, \dots, b_n} C_g^{\mathrm{FP}},
$$
where $C_0^{\mathrm{FP}} = 1$ and, for $g \ge 1$,
$$
  C_g^{\mathrm{FP}} = \frac{2^{2g - 1} - 1}{2^{2g - 1}} \frac{|B_{2g}|}{(2g)!}.
$$

In this file, the gravitational descendant correlators
$\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g = \int_{\overline{\mathcal{M}}_{g,n}}
\psi_1^{d_1} \cdots \psi_n^{d_n} \in \mathbb{Q}$ (`wittenKontsevichPsi`) are defined directly via
the Dijkgraaf–Verlinde–Verlinde (DVV) Virasoro recursion—which uniquely determines all $\psi$-class
intersection numbers by the Witten–Kontsevich theorem—and the linear Hodge integrals
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k \in \mathbb{Q}$
(`linearHodgeIntegral`, `linearHodgeIntegralFun`) are defined recursively in $k$ from
`wittenKontsevichPsi` via Mumford's Grothendieck–Riemann–Roch formula for
$\mathrm{ch}_{2m+1}(\mathbb{E})$ and Newton's identities.

## References

* C. Faber and R. Pandharipande, *Hodge integrals, partition matrices, and the $\lambda_g$
  conjecture*, Ann. of Math. (2) 157 (2003), 97–124, Theorem 1,
  DOI: 10.4007/annals.2003.157.97.
* C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139
  (2000), 173–199, Theorem 2, DOI: 10.1007/s002229900028.
* D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and
  Geometry*, Vol. II, Progr. Math. 36, Birkhäuser, Boston, 1983, pp. 271–328.
* M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*,
  Comm. Math. Phys. 147 (1992), 1–23, DOI: 10.1007/BF02099526.
-/

namespace LeanEval.AlgebraicGeometry.FaberPandharipandeLambdaG

open scoped BigOperators Nat

/-- Canonical submultiset of `S : Multiset ℕ` indexed by a subset `T : Finset (Fin S.card)` of
positions in the non-decreasing list `S.sort (· ≤ ·)`, parameterizing the $2^{|S|}$ ordered
marked-point bipartitions `S|_T ⊔ S|_{Tᶜ} = S` in the DVV Virasoro and Mumford GRR recursions. -/
def sortedSubmultiset (S : Multiset ℕ) (T : Finset (Fin S.card)) : Multiset ℕ :=
  T.val.map fun i ↦ (S.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2)

/-- The **higher-genus Witten–Kontsevich gravitational descendant correlator**
`⟨τ_{d_1} ⋯ τ_{d_n}⟩_g ∈ ℚ` for genus `g : ℕ` and exponent multiset `d : Multiset ℕ`, defined by
well-founded recursion on `2 * g + d.card` via the stability and virtual-dimension selection rules,
the base normalizations `⟨τ_0^3⟩_0 = 1` and `⟨τ_1⟩_1 = 1 / 24`, the string ($L_{-1}$) and dilaton
($L_0$) equations, and the Dijkgraaf–Verlinde–Verlinde (DVV) Virasoro ($L_{m-1}$) recursion at
the minimum entry `m ≥ 2` of `d`. -/
def wittenKontsevichPsi (g : ℕ) (d : Multiset ℕ) : ℚ :=
  if hstab : 2 * g + d.card ≤ 2 then 0
  else if hdim : d.sum + 3 ≠ 3 * g + d.card then 0
  else if g = 0 ∧ d = {0, 0, 0} then 1
  else if g = 1 ∧ d = {1} then 1 / 24
  else if h0 : 0 ∈ d then
    ((d.erase 0).attach.map fun ⟨k, hk⟩ ↦
      if 1 ≤ k then
        have _hdec : 2 * g + (((d.erase 0).erase k).cons (k - 1)).card < 2 * g + d.card := by
          rw [Multiset.card_cons]
          have h1 : ((d.erase 0).erase k).card + 1 = (d.erase 0).card :=
            Multiset.card_erase_add_one hk
          have h2 : (d.erase 0).card + 1 = d.card := Multiset.card_erase_add_one h0
          omega
        wittenKontsevichPsi g (((d.erase 0).erase k).cons (k - 1))
      else 0).sum
  else if h1 : 1 ∈ d then
    have _hdec : 2 * g + (d.erase 1).card < 2 * g + d.card := by
      have h2 : (d.erase 1).card + 1 = d.card := Multiset.card_erase_add_one h1
      omega
    (2 * (g : ℚ) - 2 + ((d.erase 1).card : ℚ)) * wittenKontsevichPsi g (d.erase 1)
  else
    have hd_pos : 0 < d.card := by
      by_contra hcard0
      have hd0 : d = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hd0; simp at hstab hdim; omega
    have hd_ne : d.toFinset.Nonempty :=
      Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp hd_pos)
    let m := d.toFinset.min' hd_ne
    have hm : m ∈ d := Multiset.mem_toFinset.mp (Finset.min'_mem d.toFinset hd_ne)
    have hScard : (d.erase m).card + 1 = d.card := Multiset.card_erase_add_one hm
    (((d.erase m).attach.map fun ⟨k, hk⟩ ↦
        have _hdec : 2 * g + (((d.erase m).erase k).cons (m + k - 1)).card < 2 * g + d.card := by
          rw [Multiset.card_cons]
          have h1 : ((d.erase m).erase k).card + 1 = (d.erase m).card :=
            Multiset.card_erase_add_one hk
          omega
        (((2 * m + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
          wittenKontsevichPsi g (((d.erase m).erase k).cons (m + k - 1))).sum +
      (1 / 2 : ℚ) * ∑ a ∈ Finset.range (m - 1),
        (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
          ((if hg : 1 ≤ g then
              have _hdec : 2 * (g - 1) + (a ::ₘ (m - 2 - a) ::ₘ d.erase m).card <
                  2 * g + d.card := by
                simp only [Multiset.card_cons]
                omega
              wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ d.erase m)
            else 0) +
            ∑ g₁ ∈ (Finset.range (g + 1)).attach,
              ∑ T : Finset (Fin (d.erase m).card),
                if hsp : 3 ≤ 2 * g₁.1 + (T.card + 1) ∧
                    3 ≤ 2 * (g - g₁.1) + (Tᶜ.card + 1) then
                  have hTc : T.card + Tᶜ.card = (d.erase m).card := by
                    have hadd := Finset.card_add_card_compl T
                    rwa [Fintype.card_fin] at hadd
                  have hg1_lt : g₁.1 < g + 1 := Finset.mem_range.mp g₁.2
                  have _hdec1 : 2 * g₁.1 + (a ::ₘ sortedSubmultiset (d.erase m) T).card <
                      2 * g + d.card := by
                    simp only [Multiset.card_cons, sortedSubmultiset, Multiset.card_map,
                      Finset.card_val]
                    omega
                  have _hdec2 : 2 * (g - g₁.1) +
                      ((m - 2 - a) ::ₘ sortedSubmultiset (d.erase m) Tᶜ).card <
                      2 * g + d.card := by
                    simp only [Multiset.card_cons, sortedSubmultiset, Multiset.card_map,
                      Finset.card_val]
                    omega
                  wittenKontsevichPsi g₁.1 (a ::ₘ sortedSubmultiset (d.erase m) T) *
                    wittenKontsevichPsi (g - g₁.1)
                      ((m - 2 - a) ::ₘ sortedSubmultiset (d.erase m) Tᶜ)
                else 0)) / ((2 * m + 1)‼ : ℚ)
termination_by 2 * g + d.card
decreasing_by
  all_goals assumption

/-- **Constructive linear Hodge integral**
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k \in \mathbb{Q}$
for genus `g : ℕ`, Hodge degree `k : ℕ`, and $\psi$-exponent multiset `b : Multiset ℕ`, defined by
well-founded recursion on `k` from `wittenKontsevichPsi` ($k = 0$) via Mumford's
Grothendieck–Riemann–Roch expression for $\mathrm{ch}_{2m+1}(\mathbb{E})$ and Newton's identity
$k \lambda_k = \sum_{2m+1 \le k} (2m+1)! \, \mathrm{ch}_{2m+1}(\mathbb{E}) \, \lambda_{k-2m-1}$. -/
noncomputable def linearHodgeIntegral (g k : ℕ) (b : Multiset ℕ) : ℚ :=
  if 2 * g + b.card ≤ 2 then 0
  else if g < k then 0
  else if b.sum + k + 3 ≠ 3 * g + b.card then 0
  else match k with
    | 0 => wittenKontsevichPsi g b
    | k₀ + 1 =>
      (1 / ((k₀ + 1 : ℕ) : ℚ)) *
        (Finset.range (k₀ / 2 + 1)).attach.sum fun m ↦
          have _hk : k₀ - 2 * m.1 < k₀ + 1 := by omega
          let r := 2 * m.1 + 1
          let kp := k₀ - 2 * m.1
          let pref : ℚ :=
            ((r ! : ℕ) : ℚ) * bernoulli' (2 * m.1 + 2) / (((2 * m.1 + 2)! : ℕ) : ℚ)
          let tKap : ℚ := linearHodgeIntegral g kp ((2 * m.1 + 2) ::ₘ b)
          let tPsi : ℚ := (b.map fun bi ↦ linearHodgeIntegral g kp ((bi + r) ::ₘ b.erase bi)).sum
          let tIrr : ℚ :=
            if 1 ≤ g then
              (1 / 2 : ℚ) * ∑ a ∈ Finset.range (2 * m.1 + 1),
                ((-1 : ℚ) ^ a) * linearHodgeIntegral (g - 1) kp (a ::ₘ (2 * m.1 - a) ::ₘ b)
            else 0
          let tSep : ℚ :=
            (1 / 2 : ℚ) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin b.card))),
              ∑ g₁ ∈ Finset.range (g + 1),
                (Finset.range (kp + 1)).attach.sum fun k₁ ↦
                  have _hk1 : k₁.1 < k₀ + 1 := by
                    have := Finset.mem_range.mp k₁.2
                    omega
                  have _hk2 : kp - k₁.1 < k₀ + 1 := by omega
                  ∑ a ∈ Finset.range (2 * m.1 + 1),
                    ((-1 : ℚ) ^ a) *
                      linearHodgeIntegral g₁ k₁.1 (a ::ₘ sortedSubmultiset b T) *
                      linearHodgeIntegral (g - g₁) (kp - k₁.1)
                        ((2 * m.1 - a) ::ₘ sortedSubmultiset b Tᶜ)
          pref * (tKap - tPsi + tIrr + tSep)
termination_by k

/-- Indexed wrapper $\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k$
for `b : Fin n → ℕ`. -/
noncomputable def linearHodgeIntegralFun (g k : ℕ) {n : ℕ} (b : Fin n → ℕ) : ℚ :=
  linearHodgeIntegral g k (Finset.univ.val.map b)

/-- **Faber–Pandharipande $\lambda_g$ Bernoulli constant**
$C_g^{\mathrm{FP}} := \frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!} \in \mathbb{Q}$
(with $C_0^{\mathrm{FP}} = 1$). -/
def faberPandharipandeLambdaGConst (g : ℕ) : ℚ :=
  if g = 0 then 1
  else (((2 : ℚ) ^ (2 * g - 1) - 1) / (2 : ℚ) ^ (2 * g - 1)) *
    (|bernoulli' (2 * g)| / (((2 * g)! : ℕ) : ℚ))

/-- **Faber–Pandharipande $\lambda_g$-Theorem**: for every `g n : ℕ` with `2 < 2 * g + n` and
every exponent tuple `b : Fin n → ℕ` satisfying the codimension identity
`∑ i, b i + 3 = 2 * g + n`, the top Hodge integral
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_g$ equals
$\binom{2g - 3 + n}{b_1, \dots, b_n} C_g^{\mathrm{FP}}$. -/
@[eval_problem]
theorem faber_pandharipande_lambda_g_integral (g n : ℕ) (hstab : 2 < 2 * g + n)
    (b : Fin n → ℕ) (hb : (∑ i : Fin n, b i) + 3 = 2 * g + n) :
    linearHodgeIntegralFun g g b =
      (Nat.multinomial Finset.univ b : ℚ) * faberPandharipandeLambdaGConst g := by
  sorry

end LeanEval.AlgebraicGeometry.FaberPandharipandeLambdaG
