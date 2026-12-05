import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.FieldTheory.RatFunc.Mobius
import EvalTools.Markers

/-!
# van der Put–Singer Difference Picard–Vessiot Existence Criterion

This file states the difference Picard–Vessiot existence criterion of M. van der Put and
M. F. Singer (1997, Proposition 1.21(3), p. 25):

Over $K = C(x)$ with $C$ an algebraically closed field of characteristic zero and shift
automorphism $\sigma(f(x)) = f(x + 1)$, let $G \subseteq \mathrm{GL}_n$ be a linear algebraic
group over $C$ cut out by a Hopf ideal $I$ of $\mathcal{O}(\mathrm{GL}_n)$, and let
$A \in G(K)$. If no $K$-gauge transformation $\sigma(B) A B^{-1}$ with $B \in G(K)$ lies in
$H(K)$ for any proper closed subgroup $H \subsetneq G$ (corresponding to a Hopf ideal $I < J$),
then the linear difference system $\sigma(Y) = A Y$ admits a difference Picard–Vessiot ring
$(R, \sigma_R, Z)$ over $(K, \sigma)$ with $Z \in G(R)$ and difference Galois image
$\tau \mapsto Z^{-1} \tau(Z)$ equal to $G(C) \subseteq \mathrm{GL}_n(R)$.

## References

* M. van der Put and M. F. Singer, *Galois Theory of Difference Equations*, Lecture Notes in
  Mathematics **1666**, Springer-Verlag, Berlin, 1997, Proposition 1.21(3), p. 25,
  doi:10.1007/BFb0096118.
-/

namespace LeanEval.RingTheory.DifferencePicardVessiotExistence

open CategoryTheory

universe u

/-- An ideal $I$ of a semiring $R$ is a *difference ideal* with respect to a ring endomorphism
$\sigma : R \to R$ if $\sigma(a) \in I$ for every $a \in I$. -/
def IsDifferenceIdeal {R : Type*} [Semiring R] (I : Ideal R) (σ : R →+* R) : Prop :=
  ∀ ⦃a : R⦄, a ∈ I → σ a ∈ I

/-- A difference semiring $(R, \sigma)$ is a *simple difference ring* if $R$ is nontrivial
($0 \ne 1$) and every $\sigma$-difference ideal of $R$ equals $\bot$ or $\top$. -/
def IsSimpleDifferenceRing {R : Type*} [Semiring R] (σ : R →+* R) : Prop :=
  Nontrivial R ∧ ∀ I : Ideal R, IsDifferenceIdeal I σ → I = ⊥ ∨ I = ⊤

/-- A difference algebra morphism $(F, \sigma_F) \to (R, \sigma_R)$ has *no new constants* if
every $\sigma_R$-fixed element of $R$ is the image of a $\sigma_F$-fixed element of $F$. -/
def HasNoNewConstants {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (σ_F : F →+* F) (σ_R : R →+* R) : Prop :=
  ∀ r : R, σ_R r = r → ∃ c : F, σ_F c = c ∧ algebraMap F R c = r

/-- An invertible matrix $Z \in \mathrm{GL}_{\iota}(R)$ is a *difference fundamental matrix* for
$A \in M_{\iota}(R)$ with respect to $\sigma_R : R \to R$ if $\sigma_R(Z) = A Z$. -/
def IsDifferenceFundamentalMatrix {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (σ_R : R →+* R) (A : Matrix ι ι R) (Z : Matrix.GeneralLinearGroup ι R) : Prop :=
  (Z : Matrix ι ι R).map σ_R = A * (Z : Matrix ι ι R)

/-- A commutative difference $F$-algebra $(R, \sigma_R)$ with invertible matrix
$Z \in \mathrm{GL}_{\iota}(R)$ is a *difference Picard–Vessiot ring* for $\sigma(Y) = A Y$ over
$(F, \sigma_F)$ if $\sigma_R$ extends $\sigma_F$, $(R, \sigma_R)$ is a simple difference ring,
$Z$ is a fundamental matrix for $A$, $R$ is generated as an $F$-algebra by the entries of $Z$ and
$\det(Z^{-1})$, and $(R, \sigma_R)$ has no new constants over $(F, \sigma_F)$. -/
def IsDifferencePicardVessiotRingFor {F R ι : Type*} [CommRing F] [CommRing R] [Algebra F R]
    [Fintype ι] [DecidableEq ι]
    (σ_R : R →+* R) (σ_F : F →+* F) (A : Matrix ι ι F)
    (Z : Matrix.GeneralLinearGroup ι R) : Prop :=
  (∀ f : F, σ_R (algebraMap F R f) = algebraMap F R (σ_F f)) ∧
    IsSimpleDifferenceRing σ_R ∧
    IsDifferenceFundamentalMatrix σ_R (A.map (algebraMap F R)) Z ∧
    Algebra.adjoin F
      (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ ∧
    HasNoNewConstants σ_F σ_R

/-- An $F$-algebra automorphism of $R$ commuting with $\sigma_R$ in the difference Galois group
$\mathrm{Aut}_{\sigma}(R/F)$. -/
@[ext]
structure DifferenceGal (F : Type*) {R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    (σ_R : R →+* R) : Type _ where
  /-- The underlying $F$-algebra automorphism of $R$. -/
  toAlgEquiv : R ≃ₐ[F] R
  /-- Commutation with the difference endomorphism $\sigma_R$. -/
  commutes' : σ_R.comp (toAlgEquiv : R →+* R) = (toAlgEquiv : R →+* R).comp σ_R

/-- The cocycle matrix $Z^{-1} \tau(Z) \in \mathrm{GL}_{\iota}(R)$ attached to an $F$-algebra
automorphism $\tau$ of $R$ and a matrix $Z \in \mathrm{GL}_{\iota}(R)$. -/
def differenceGalMatrix {F R ι : Type*} [CommRing F] [CommRing R] [Algebra F R]
    [Fintype ι] [DecidableEq ι]
    (Z : Matrix.GeneralLinearGroup ι R) (τ : R ≃ₐ[F] R) :
    Matrix.GeneralLinearGroup ι R :=
  Z⁻¹ * Matrix.GeneralLinearGroup.map (τ : R →+* R) Z

/-- **van der Put–Singer Picard–Vessiot Existence Criterion** (Proposition 1.21(3), p. 25):
over $K = C(x)$ with $C$ algebraically closed of characteristic zero and shift
$\sigma(f(x)) = f(x + 1)$, let $G \subseteq \mathrm{GL}_n$ be a linear algebraic group over $C$
cut out by a Hopf ideal $I$ and let $A \in G(K)$. If no $K$-gauge transformation
$\sigma(B) A B^{-1}$ with $B \in G(K)$ lies in $H(K)$ for any proper closed subgroup
$H \subsetneq G$ (corresponding to a Hopf ideal $I < J$), then $\sigma(Y) = A Y$ admits a
difference Picard–Vessiot ring $(R, \sigma_R, Z)$ over $(K, \sigma)$ with $Z \in G(R)$ and
difference Galois image $\tau \mapsto Z^{-1} \tau(Z)$ equal to $G(C) \subseteq \mathrm{GL}_n(R)$. -/
@[eval_problem]
theorem exists_differencePicardVessiotRingFor_of_no_proper_gauge
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] (n : ℕ)
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hno_gauge :
      ∀ (J : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)),
        I < J →
        ∀ B : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)),
          (TauCeti.GeneralLinear.pointsMulEquiv n).symm
            (Matrix.GeneralLinearGroup.map (RatFunc.translationAut (1 : C)).toRingHom
                (TauCeti.GeneralLinear.pointsMulEquiv n B.1) *
              TauCeti.GeneralLinear.pointsMulEquiv n A.1 *
              (TauCeti.GeneralLinear.pointsMulEquiv n B.1)⁻¹) ∉
            TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) J
              (CommAlgCat.of C (RatFunc C))) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin n) R),
      IsDifferencePicardVessiotRingFor σ_R (RatFunc.translationAut (1 : C)).toRingHom
          (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv n).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C R) ∧
        Set.range (fun τ : DifferenceGal (RatFunc C) σ_R ↦
            differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv n g.1)) := by
  sorry

end LeanEval.RingTheory.DifferencePicardVessiotExistence
