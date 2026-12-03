import Mathlib

/-!
Source: https://mathoverflow.net/questions/211858

The question asks whether the image of an acyclic resolution is chain
homotopy equivalent to the image of an injective resolution, as suggested
by the quoted notes on right derived functors. Even existence of some
injective resolution with this property is the assertion being tested.

The two complexes include the degree-zero augmentation from the object
being resolved, as in the diagrams in the question. A resolution is
a quasi-isomorphism from that object in degree zero to the unaugmented
complex. Acyclicity means that every positive right derived functor
vanishes on each term. The functor is additive and left exact.

The MathOverflow reply links the usual acyclic-resolution theorem,
which identifies cohomology. It does not give a homotopy equivalence
or disprove the stronger comparison claimed in the excerpt.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_211858

open CategoryTheory CategoryTheory.Limits

noncomputable section

structure AcyclicResolution {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (X : C) where
  complex : CochainComplex C ℕ
  ι : (CochainComplex.single₀ C).obj X ⟶ complex
  exactness : QuasiIso ι
  acyclic (j k : ℕ) : IsZero ((F.rightDerived (k + 1)).obj (complex.X j))

def Augmented {C : Type*} [Category C] [Abelian C] {X : C} {R : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ R) : CochainComplex C ℕ :=
  R.augment (CochainComplex.fromSingle₀Equiv R X ι).1
    (CochainComplex.fromSingle₀Equiv R X ι).2

theorem main :
    ∀ (C D : Type 1) [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
      [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
      (X : C) (R : AcyclicResolution F X), ∃ I : InjectiveResolution X,
        Nonempty (HomotopyEquiv
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (Augmented R.ι))
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (Augmented I.ι))) := by
  sorry

end

end OMA.S_mo_211858
