import Mathlib.GroupTheory.Solvable
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import EvalTools.Markers

/-!
# Thompson's Classification of Finite Nonabelian Simple $N$-Groups

A finite group $G$ is an *$N$-group* if the normalizer of every nontrivial solvable subgroup of $G$
is solvable (equivalently, every local subgroup — the normalizer of any nontrivial $p$-subgroup —
is solvable). In a monumental six-part series published between 1968 and 1974, John G. Thompson
classified all finite nonabelian simple $N$-groups: every such group is isomorphic to one of

* $\mathrm{PSL}_2(q)$ for a prime power $q \ge 4$,
* the Suzuki groups $\mathrm{Sz}(2^{2m+1}) = {}^2 B_2(2^{2m+1})$ for $m \ge 1$,
* $\mathrm{PSL}_3(3)$,
* $\mathrm{PSU}_3(3)$,
* the alternating group $A_7$,
* the Tits group ${}^2 F_4(2)'$, or
* the Mathieu sporadic group $M_{11}$.

The concrete group carriers are those of the Tau Ceti project (`TauCeti.CFSGIndex` and
`TauCeti.CFSGIndex.Group`), where the small isomorphisms $\mathrm{PSL}_2(4) \cong \mathrm{PSL}_2(5)
\cong A_5$ and $\mathrm{PSL}_2(9) \cong A_6$ are carried by the alternating indices $n = 5, 6$.

## References

* J. G. Thompson, *Nonsolvable finite groups all of whose local subgroups are solvable* (I–VI):
  - I: *Bull. Amer. Math. Soc.* **74** (1968), 383–437,
    doi:[10.1090/S0002-9904-1968-11953-6](https://doi.org/10.1090/S0002-9904-1968-11953-6);
  - II: *Pacific J. Math.* **33** (1970), 451–536,
    doi:[10.2140/pjm.1970.33.451](https://doi.org/10.2140/pjm.1970.33.451);
  - III: *Pacific J. Math.* **39** (1971), 483–534,
    doi:[10.2140/pjm.1971.39.483](https://doi.org/10.2140/pjm.1971.39.483);
  - IV: *Pacific J. Math.* **48** (1973), 511–592,
    doi:[10.2140/pjm.1973.48.511](https://doi.org/10.2140/pjm.1973.48.511);
  - V: *Pacific J. Math.* **50** (1974), 215–297,
    doi:[10.2140/pjm.1974.50.215](https://doi.org/10.2140/pjm.1974.50.215);
  - VI: *Pacific J. Math.* **51** (1974), 573–630,
    doi:[10.2140/pjm.1974.51.573](https://doi.org/10.2140/pjm.1974.51.573).
-/

namespace LeanEval.GroupTheory.ThompsonNGroupClassification

/-- A group `G` is an *$N$-group* (in the sense of J. G. Thompson) if `G` is finite and for every
nontrivial solvable subgroup `S ≤ G`, its normalizer `N_G(S)` is solvable. -/
def IsNGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧
    ∀ ⦃S : Subgroup G⦄, S ≠ ⊥ → Group.IsSolvable ↥S →
      Group.IsSolvable ↥(Subgroup.normalizer (S : Set G))

/-- Selector on `TauCeti.CFSGIndex` identifying J. G. Thompson's complete seven-family list of
finite nonabelian simple $N$-groups:
- `PSL₂(q)` for prime powers `q ≥ 4` (with `PSL₂(4) ≅ PSL₂(5) ≅ A₅` and `PSL₂(9) ≅ A₆` carried by
  the alternating indices `5` and `6`, and all other `q ≥ 7` by `LieTypeIndex.A 1 q`),
- the Suzuki groups `Sz(2^(2m+1)) = ²B₂(2^(2m+1))` for `m ≥ 1`,
- `PSL₃(3)` (`LieTypeIndex.A 2 q` with `q = 3`),
- `PSU₃(3)` (`LieTypeIndex.twistedA 2 q` with `q = 3`),
- the alternating group `A₇`,
- the Tits group `²F₄(2)'`, and
- the Mathieu sporadic group `M₁₁`. -/
def IsThompsonNGroupIndex : TauCeti.CFSGIndex → Prop
  | .alternating n _ => n = 5 ∨ n = 6 ∨ n = 7
  | .lie ⟨.A 1 _, _⟩ | .lie ⟨.suzuki _, _⟩ | .lie ⟨.tits, _⟩ => True
  | .lie ⟨.A 2 q, _⟩ | .lie ⟨.twistedA 2 q, _⟩ => q.card = 3
  | .sporadic .M11 => True
  | _ => False

/-- **Thompson's $N$-Group Classification Theorem** (J. G. Thompson, 1968–1974): every finite
nonabelian simple $N$-group `G` is isomorphic to one of the groups in Thompson's seven-family list
(`PSL₂(q)` for `q ≥ 4`, `Sz(2^(2m+1))` for `m ≥ 1`, `PSL₃(3)`, `PSU₃(3)`, `A₇`, `²F₄(2)'`, or
`M₁₁`). -/
@[eval_problem]
theorem thompson_ngroup_classification
    (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ¬ IsMulCommutative G) (hN : IsNGroup G) :
    ∃ i : TauCeti.CFSGIndex, IsThompsonNGroupIndex i ∧ Nonempty (G ≃* i.Group) := by
  sorry

end LeanEval.GroupTheory.ThompsonNGroupClassification
