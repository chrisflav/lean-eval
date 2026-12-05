import TauCeti.Combinatorics.ComparisonTree.Complexity
import EvalTools.Markers

namespace LeanEval.Combinatorics.DoerrerSelectionSixteenSeven

/-!
# Dörrer et al. Lower Bound for Selection Complexity `V₇(16)`

For `1 ≤ i ≤ n`, Knuth's selection complexity `Vᵢ(n)` is the minimum worst-case number of pairwise
comparisons required to identify the `i`-th smallest element among `n` totally ordered items whose
relative order is unknown. In `TauCeti.Combinatorics.ComparisonTree.Complexity`, a ranking
`σ : Equiv.Perm (Fin n)` assigns each item its `0`-based rank, so selecting the `7`-th smallest of
`16` items corresponds to the correctness relation `fun σ a => σ a = 6` on `Set.univ`.

Dörrer, Gendle, Betz, von Smercek, Steding, and Stober (SEA 2025, LIPIcs vol. 338, pp. 16:1–16:15,
Table 3) proved that every comparison tree solving this selection problem makes at least `28`
comparisons on some input ranking: `V₇(16) ≥ 28`.

The statement uses `TauCeti.CompTree`, `TauCeti.CompTree.Solves`, and `TauCeti.CompTree.cost`
directly from `TauCeti.Combinatorics.ComparisonTree.Complexity`, with no local helper definitions.
-/

/-- **Dörrer et al. (SEA 2025) lower bound for `V₇(16)`** (J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober, *23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1–16:15, Table 3): every comparison tree on `16` items that
identifies the `7`-th smallest element (0-based rank `6`) on every input ranking makes at least `28`
comparisons on some ranking. -/
@[eval_problem]
theorem doerrer_et_al_selection_sixteen_seven (t : TauCeti.CompTree 16 (Fin 16))
    (ht : t.Solves Set.univ fun σ a => σ a = 6) :
    ∃ σ : Equiv.Perm (Fin 16), 28 ≤ t.cost ⇑σ := by
  sorry

end LeanEval.Combinatorics.DoerrerSelectionSixteenSeven
