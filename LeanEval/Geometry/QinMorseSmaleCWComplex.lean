import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import EvalTools.Markers

/-!
# Qin's Morse–Smale CW Complex Decomposition Theorem

For a smooth (`C^∞`) Morse function `f : M → ℝ` on a compact Hausdorff boundaryless smooth
manifold `M` modelled on a finite-dimensional real normed space `E`, and a smooth adapted
pseudo-gradient vector field `X` satisfying the Morse–Smale transversality condition, Lizhen Qin's
theorem (*On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
J. Topol. Anal. **2**(4) (2010), 469–526, Theorems 3.7 and 3.8; see also *An application of
topological equivalence to Morse theory*, J. Fixed Point Theory Appl. **23**(1) (2021), Paper
No. 10, Theorem B, and F. Laudenbach, *On the Thom–Smale complex*, Astérisque **205** (1992),
Proposition 2 and Remark 3) states that `M` admits a finite CW complex structure whose `n`-cells
correspond bijectively to the critical points of `f` of Morse index `n`, with open cells given
precisely by the unstable manifolds `hX.flow.unstableSet p`.

All underlying definitions (`TauCeti.IsMorse`, `TauCeti.IsAdaptedPseudoGradient`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, `TauCeti.IsAdaptedPseudoGradient.flow`,
`Flow.unstableSet`, `TauCeti.criticalPoints`, `TauCeti.manifoldMorseIndex`, and Mathlib's
`Topology.CWComplex` and `Topology.CWComplex.Finite`) are reused directly from TauCeti and Mathlib.
-/

open scoped ContDiff Manifold

namespace LeanEval.Geometry.QinMorseSmaleCWComplex

/-- **Qin's Morse–Smale CW Complex Decomposition Theorem** (L. Qin, *On moduli spaces and CW
structures arising from Morse theory on Hilbert manifolds*, J. Topol. Anal. **2**(4) (2010),
469–526, DOI: 10.1142/S1793525310000409, Theorems 3.7 and 3.8): let `M` be a compact Hausdorff
smooth (`C^∞`) boundaryless manifold modelled on a finite-dimensional real normed space `E`, let
`f : M → ℝ` be a smooth Morse function, and let `X` be a smooth adapted pseudo-gradient vector
field satisfying the Morse–Smale transversality condition. Then `M` admits a finite CW complex
structure `Topology.CWComplex (Set.univ : Set M)` whose `n`-cells correspond bijectively to the
critical points `p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f` of Morse index `n`, with open cells given
precisely by the unstable manifolds `hX.flow.unstableSet p`. -/
@[eval_problem]
theorem exists_finite_cwComplex_unstableSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale) :
    ∃ (cw : Topology.CWComplex (Set.univ : Set M)),
      letI := cw
      Topology.CWComplex.Finite (Set.univ : Set M) ∧
      ∃ (e : ∀ n : ℕ, Topology.CWComplex.cell (Set.univ : Set M) n ≃
          {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = n}),
        ∀ (n : ℕ) (j : Topology.CWComplex.cell (Set.univ : Set M) n),
          Topology.CWComplex.openCell (C := (Set.univ : Set M)) n j =
            hX.flow.unstableSet (e n j).1 := by
  sorry

end LeanEval.Geometry.QinMorseSmaleCWComplex
