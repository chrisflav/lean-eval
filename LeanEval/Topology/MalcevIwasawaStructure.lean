import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.Real.Lemmas
import EvalTools.Markers

namespace LeanEval.Topology.MalcevIwasawaStructure

/-!
# The Malcev–Iwasawa Structure Theorem for Connected Locally Compact Groups

Every connected locally compact Hausdorff topological group `G` decomposes topologically as a
product of a maximal compact subgroup `K` and finitely many one-parameter subgroups isomorphic to
`ℝ`, and every compact subgroup of `G` is conjugate into `K`.

This combines the connected Lie group case of Malcev (1945) and Iwasawa (1949, Theorem 6) with
Iwasawa's projective-limit lifting theorem (1949, Theorem 13) and the
Gleason–Montgomery–Zippin–Yamabe solution of Hilbert's fifth problem (Montgomery–Zippin 1955,
§4.13).

## References

* A. I. Malcev, "On the theory of the Lie groups in the large", *Mat. Sb. (N.S.)* 16(58) (1945),
  163–190 (MR0013168).
* K. Iwasawa, "On some types of topological groups", *Ann. of Math.* (2) 50 (1949), 507–558,
  Theorems 6 and 13, DOI `10.2307/1969548`.
* D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience Publishers,
  New York, 1955, §4.13, Theorem, p. 188 (MR0073104).
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, Theorem 14.1.3, DOI `10.1007/978-0-387-84794-8`.
* T. Tao, *Hilbert's Fifth Problem and Related Topics*, Graduate Studies in Mathematics 153,
  American Mathematical Society, Providence, RI, 2014, DOI `10.1090/gsm/153`.
-/

/-- A subgroup `K ≤ G` is *maximal compact* if `(K : Set G)` is compact and maximal among compact
subgroups of `G`. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ K' : Subgroup G, IsCompact (K' : Set G) → K ≤ K' → K = K'

/-- **Malcev–Iwasawa Structure Theorem for Connected Locally Compact Groups** (Malcev 1945;
Iwasawa 1949, Theorems 6 and 13; Montgomery–Zippin 1955, §4.13; Hilgert–Neeb 2012, Theorem 14.1.3):
every connected locally compact Hausdorff topological group `G` admits a maximal compact subgroup
`K`, a natural number `r`, and subgroups `H₀, ..., H_{r-1} ≤ G` each isomorphic as a topological
group to `Multiplicative ℝ` such that ordered multiplication `K × (∀ i : Fin r, H i) → G` is a
homeomorphism and every compact subgroup of `G` is conjugate into `K`. -/
@[eval_problem]
theorem malcev_iwasawa_connected_locallyCompact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [ConnectedSpace G] :
    ∃ (K : Subgroup G) (r : ℕ) (H : Fin r → Subgroup G),
      IsMaximalCompact K ∧
      (∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ)) ∧
      IsHomeomorph (fun p : K × ((i : Fin r) → H i) ↦
        (p.1 : G) * (List.ofFn fun i : Fin r ↦ (p.2 i : G)).prod) ∧
      (∀ C : Subgroup G, IsCompact (C : Set G) →
        ∃ g : G, C ≤ K.map (MulAut.conj g).toMonoidHom) := by
  sorry

end LeanEval.Topology.MalcevIwasawaStructure
