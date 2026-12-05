import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import EvalTools.Markers

namespace LeanEval.CategoryTheory.WeaklyIntegralFusionSpherical

/-!
# Canonical positive spherical structure on weakly integral complex fusion categories

A fusion category `C` over `ℂ` is a `ℂ`-linear, abelian, rigid, finite semisimple monoidal
category with `ℂ`-bilinear tensor product, finite-dimensional morphism spaces, simple tensor unit,
and finitely many isomorphism classes of simple objects. Its global Frobenius–Perron dimension is
`FPdim(C) = ∑ S, FPdim(S)²`, summed over the isomorphism classes `TauCeti.SimpleClasses C` of
simple objects (`TauCeti.frobeniusPerronGlobalDim`).

`C` is *weakly integral* when `FPdim(C) ∈ ℕ` (equivalently `FPdim(C) ∈ ℤ`, since `FPdim(C) ≥ 1`).
By Propositions 8.23 and 8.24 of Etingof–Nikshych–Ostrik, *On fusion categories* (Ann. of Math.
**162**, 2005, 581–642), every weakly integral fusion category over `ℂ` is pseudo-unitary and
consequently admits a unique pivotal structure (`TauCeti.PivotalCategory C`) whose categorical
dimensions equal the Frobenius–Perron dimensions on all objects; moreover, this canonical pivotal
structure is spherical (`TauCeti.SphericalCategory C`).

Notice that no ambient pivotal structure on `C` is assumed in the hypotheses: proving the
existence of a pivotal structure at all, as well as equality between global categorical dimension
and global Frobenius–Perron dimension, is part of the theorem.
-/

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

universe w v u

/-- **Etingof–Nikshych–Ostrik positive spherical structure on weakly integral fusion categories**
(Etingof–Nikshych–Ostrik 2005, Propositions 8.23–8.24): every weakly integral complex fusion
category (`FPdim(C) ∈ ℕ`) admits a unique pivotal structure whose left categorical dimensions equal
the Frobenius–Perron dimensions on all objects, and this pivotal structure is spherical. -/
@[eval_problem]
theorem existsUnique_positive_spherical_of_isWeaklyIntegral
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Fintype (TauCeti.SimpleClasses C)]
    (hWI : ∃ n : ℕ, TauCeti.frobeniusPerronGlobalDim.{w} ℂ C = (n : ℝ)) :
    ∃! P : TauCeti.PivotalCategory C,
      let _ := P
      (∀ X : C,
        TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
        TauCeti.SphericalCategory C := by
  sorry

end LeanEval.CategoryTheory.WeaklyIntegralFusionSpherical
