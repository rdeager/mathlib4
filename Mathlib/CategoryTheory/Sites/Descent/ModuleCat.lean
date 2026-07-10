/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AdjPseudofunctor
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.CategoryTheory.Sites.Descent.BenabouRoubaud
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.Algebra.Category.Ring.Colimits

/-!
# Faithfully flat descent for modules

This is the key statement of faithfully flat descent: for a faithfully flat
morphism of commutative rings `A ⟶ B`, the pseudofunctor of module categories
on affine schemes satisfies effective descent along `Spec B ⟶ Spec A`
(`CommRingCat.isStackFor_of_faithfullyFlat`).

The proof is the Bénabou–Roubaud argument: the comparison functor to descent
data is an equivalence because
* the comparison functor to *coalgebra-style* descent data identifies with the
  comonad comparison functor of the adjunction `extendScalars ⊣ restrictScalars`
  (`Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence`), which is an
  equivalence by Beck's comonadicity criterion and faithful flatness
  (`ModuleCat.isEquivalence_comonadComparison_extendRestrictScalarsAdj`);
* coalgebra-style descent data is equivalent to descent data by the
  Bénabou–Roubaud theorem
  (`Pseudofunctor.descentDataAsCoalgebraEquivDescentData`), whose Chevalley
  hypothesis holds unconditionally for module categories
  (the `Chevalley` instance in
  `Mathlib/Algebra/Category/ModuleCat/AdjPseudofunctor.lean`).

## TODO

Extend from a single morphism to finite families `(fᵢ : Spec Bᵢ ⟶ Spec A)`:
either
* (i) reduce descent data for a finite family to descent data for the
  coproduct `Spec (∏ᵢ Bᵢ)` (using
  `ModuleCat.piEquivalence : ModuleCat (∀ i, R i) ≌ ∀ i, ModuleCat (R i)`), or
* (ii) extend `Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence`
  beyond `[Unique ι]` via product comonads.
See `CommRingCat.isStackFor_of_faithfullyFlat_pi` for the single-morphism
statement along the product map, which already follows.
-/

@[expose] public section

universe v' u' w v u

open CategoryTheory Bicategory Opposite Limits

namespace CategoryTheory.Limits

/- TODO(upstream): these generic constructors belong in
`Mathlib/CategoryTheory/Limits/Shapes/Pullback/ChosenPullback.lean`. -/

variable {C : Type u} [Category.{v} C]

/-- A chosen pullback obtained from an `IsPullback` witness. -/
noncomputable def ChosenPullback.ofIsPullback {P X₁ X₂ S : C} {p₁ : P ⟶ X₁} {p₂ : P ⟶ X₂}
    {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S} (h : IsPullback p₁ p₂ f₁ f₂) : ChosenPullback f₁ f₂ where
  pullback := P
  p₁ := p₁
  p₂ := p₂
  condition := h.w
  isLimit := h.isLimit

/-- A chosen pullback obtained from a `HasPullback` instance. -/
noncomputable def ChosenPullback.ofHasPullback {X₁ X₂ S : C} (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
    [HasPullback f₁ f₂] : ChosenPullback f₁ f₂ :=
  .ofIsPullback (IsPullback.of_hasPullback f₁ f₂)

/-- A threefold chosen pullback obtained from a chosen pullback of the middle
projections; the remaining data is filled in by the universal property. -/
noncomputable def ChosenPullback₃.mk' {X₁ X₂ X₃ S : C} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}
    {f₃ : X₃ ⟶ S} {h₁₂ : ChosenPullback f₁ f₂} {h₂₃ : ChosenPullback f₂ f₃}
    {h₁₃ : ChosenPullback f₁ f₃} (c : ChosenPullback h₁₂.p₂ h₂₃.p₁) :
    ChosenPullback₃ h₁₂ h₂₃ h₁₃ where
  chosenPullback := c
  l := (ChosenPullback.LiftStruct.nonempty
    (by rw [Category.assoc, h₁₂.hp₁, ← h₁₂.hp₂, ← Category.assoc, c.condition,
      Category.assoc, h₂₃.hp₁, ← h₂₃.hp₂, ← Category.assoc])
    (by rw [Category.assoc, h₁₂.hp₁])).some

end CategoryTheory.Limits

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})

/-- Single-arrow effective descent criterion: if `F` satisfies the Chevalley
condition and the comonad comparison functor of the adjunction `F.map f` is an
equivalence, then `F` has effective descent along `f`. This chains the
Bénabou–Roubaud theorem with the coalgebra comparison. -/
theorem isStackFor_singleton_of_comonadic [F.Chevalley] [HasPullbacks C]
    {X S : C} (f : X ⟶ S)
    (hf : (Comonad.comparison (Adjunction.ofCat (F.map f.op.toLoc).adj)).IsEquivalence) :
    (F.comp Adj.forget₁).IsStackFor (Presieve.singleton f) := by
  rw [← Presieve.ofArrows_pUnit, isStackFor_ofArrows_iff]
  let sq : ∀ _ _ : PUnit.{1}, ChosenPullback f f := fun _ _ ↦ .ofHasPullback f f
  let sq₃ : ∀ i₁ i₂ i₃ : PUnit.{1}, ChosenPullback₃ (sq i₁ i₂) (sq i₂ i₃) (sq i₁ i₃) :=
    fun _ _ _ ↦ .mk' (.ofHasPullback _ _)
  rw [isEquivalence_toDescentData_iff_isEquivalence_toDescentDataAsCoalgebra F sq sq₃,
    isEquivalence_toDescentDataAsCoalgebra_iff_isEquivalence_comonadComparison]
  exact hf

end CategoryTheory.Pseudofunctor

namespace ModuleCat

open CategoryTheory.Comonad

/-- The comonad comparison functor of `extendScalars f ⊣ restrictScalars f`
for a faithfully flat ring morphism `f` is an equivalence: Beck's
comonadicity criterion applies since extension of scalars along a faithfully
flat morphism preserves finite limits and reflects isomorphisms.
(This restates `ModuleCat.comonadicExtendScalars` at the named adjunction.) -/
lemma isEquivalence_comonadComparison_extendRestrictScalarsAdj
    {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.FaithfullyFlat) :
    (Comonad.comparison (extendRestrictScalarsAdj.{u, u, u} f)).IsEquivalence := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  have : HasEqualizerOfIsCosplitPair (extendScalars f) := ⟨fun _ _ ↦ inferInstance⟩
  have : PreservesLimitOfIsCosplitPair (extendScalars f) := ⟨fun _ _ ↦ inferInstance⟩
  exact (comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (extendRestrictScalarsAdj f)).eqv

end ModuleCat

namespace CommRingCat

open ModuleCat

set_option backward.isDefEq.respectTransparency false in
/-- **Faithfully flat descent for modules**, `CommRingCat`-native form: the
module pseudofunctor on affine schemes has effective descent along
`Spec S ⟶ Spec R` for any faithfully flat `φ : R ⟶ S`. -/
theorem isStackFor_moduleCatAdjPseudofunctor {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ : φ.hom.FaithfullyFlat) :
    (moduleCatAdjPseudofunctor.{u}.comp Adj.forget₁).IsStackFor
      (Presieve.singleton φ.op) :=
  Pseudofunctor.isStackFor_singleton_of_comonadic moduleCatAdjPseudofunctor.{u} φ.op
    (isEquivalence_comonadComparison_extendRestrictScalarsAdj hφ)

/-- **Faithfully flat descent for modules**: for a faithfully flat algebra
`B` over a commutative ring `A`, the module pseudofunctor on affine schemes
has effective descent along `Spec B ⟶ Spec A`. (Statement shape follows the
stub of mathlib PR #24434, with `Pseudofunctor.IsStackFor` in place of its
`HasEffectiveDescentRelativeTo`.) -/
theorem isStackFor_of_faithfullyFlat (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] :
    (moduleCatAdjPseudofunctor.{u}.comp Adj.forget₁).IsStackFor
      (Presieve.singleton (CommRingCat.ofHom (algebraMap A B)).op) :=
  isStackFor_moduleCatAdjPseudofunctor (CommRingCat.ofHom (algebraMap A B))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›)

/-- Faithfully flat descent along the product map of a finite family: if
`∏ᵢ Bᵢ` is faithfully flat over `A`, then the module pseudofunctor has
effective descent along `Spec (∏ᵢ Bᵢ) ⟶ Spec A`. The genuine finite-family
statement (for the presieve `{Spec Bᵢ ⟶ Spec A}`) reduces to this via
`ModuleCat.piEquivalence`; see the module docstring TODO. -/
theorem isStackFor_of_faithfullyFlat_pi {ι : Type u} (A : Type u) (B : ι → Type u)
    [CommRing A] [∀ i, CommRing (B i)] [Algebra A (∀ i, B i)]
    [Module.FaithfullyFlat A (∀ i, B i)] :
    (moduleCatAdjPseudofunctor.{u}.comp Adj.forget₁).IsStackFor
      (Presieve.singleton (CommRingCat.ofHom (algebraMap A (∀ i, B i))).op) :=
  isStackFor_of_faithfullyFlat A (∀ i, B i)

end CommRingCat
