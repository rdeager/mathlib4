/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Sites.Descent.BaseChange
public import Mathlib.RingTheory.IsTensorProduct

/-!
# The Adj-valued module pseudofunctor on affine schemes

We construct `CommRingCat.moduleCatAdjPseudofunctor`, the pseudofunctor from
`LocallyDiscrete (CommRingCatᵒᵖ)ᵒᵖ` (i.e. affine schemes, re-opposed as the
descent machinery in `Mathlib/CategoryTheory/Sites/Descent/` expects) to the
bicategory `Adj Cat`, sending a commutative ring `R` to `ModuleCat R`, with
left adjoints given by extension of scalars and right adjoints by restriction
of scalars. This packages `ModuleCat.extendRestrictScalarsAdj` the way
`AlgebraicGeometry.Scheme.Modules.pseudofunctor` packages
pullback/pushforward of sheaves of modules.

We then prove that this pseudofunctor satisfies the (Beck–)Chevalley
condition `Pseudofunctor.Chevalley` *unconditionally*: for every chosen
pullback square in `CommRingCatᵒᵖ` (i.e. pushout square of commutative
rings), the base change morphism is an isomorphism. The content is
`Algebra.IsPushout.cancelBaseChange`, i.e. the associativity of the tensor
product `C ⊗[A] M ≅ (C ⊗[A] B) ⊗[B] M` (no flatness needed). This is the key
hypothesis of the Bénabou–Roubaud theorem
(`Pseudofunctor.descentDataAsCoalgebraEquivDescentData`), which is applied to
this pseudofunctor in `Mathlib/CategoryTheory/Sites/Descent/ModuleCat.lean`.
-/

@[expose] public section

universe w v u

open CategoryTheory Bicategory Opposite Limits

open scoped ChangeOfRings

namespace CategoryTheory.Bicategory.Adj

lemma eqToHom_τl {B : Type w} [Bicategory.{v, u} B] {a b : Adj B} {α β : a ⟶ b}
    (h : α = β) : (eqToHom h).τl = eqToHom (congrArg Adj.Hom.l h) := by
  subst h; rfl

end CategoryTheory.Bicategory.Adj

namespace ModuleCat

section MateLemmas

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]

lemma conjugateEquiv_extendScalarsId_hom (R : Type u) [CommRing R] :
    conjugateEquiv .id (extendRestrictScalarsAdj (RingHom.id R))
      (extendScalarsId R).hom = (restrictScalarsId R).inv :=
  congr_arg Iso.inv
    ((conjugateIsoEquiv (extendRestrictScalarsAdj (RingHom.id R))
      Adjunction.id).apply_symm_apply (restrictScalarsId R))

lemma conjugateEquiv_extendScalarsComp_hom (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) :
    conjugateEquiv ((extendRestrictScalarsAdj f₁₂).comp (extendRestrictScalarsAdj f₂₃))
      (extendRestrictScalarsAdj (f₂₃.comp f₁₂))
      (extendScalarsComp f₁₂ f₂₃).hom = (restrictScalarsComp f₁₂ f₂₃).inv :=
  congr_arg Iso.hom
    ((conjugateIsoEquiv
      ((extendRestrictScalarsAdj f₁₂).comp (extendRestrictScalarsAdj f₂₃))
      (extendRestrictScalarsAdj (f₂₃.comp f₁₂))).apply_symm_apply
        (restrictScalarsComp f₁₂ f₂₃).symm)

set_option backward.isDefEq.respectTransparency false in
lemma extendScalarsComp_inv_app_one_tmul {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (M : ModuleCat.{u} R₁) (m : M) :
    (extendScalarsComp f₁₂ f₂₃).inv.app M
      ((1 : R₃) ⊗ₜ[R₂,f₂₃] ((1 : R₂) ⊗ₜ[R₁,f₁₂] m)) =
      (1 : R₃) ⊗ₜ[R₁,f₂₃.comp f₁₂] m := by
  set_option backward.isDefEq.respectTransparency false in
    rw [← extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M m, ← comp_apply, Iso.hom_inv_id_app]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a pure tensor across the `eqToHom` induced by an equality of
ring morphisms. -/
lemma eqToHom_extendScalars_obj_apply_tmul {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    {f g : R₁ →+* R₂} (hfg : f = g) (M : ModuleCat.{u} R₁)
    (heq : (extendScalars f).obj M = (extendScalars g).obj M) (s : R₂) (m : M) :
    (ModuleCat.Hom.hom (eqToHom heq)) (s ⊗ₜ[R₁,f] m) = s ⊗ₜ[R₁,g] m := by
  subst hfg
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on generators of the structural isomorphism of a commutative
square of ring morphisms `c ∘ a = d ∘ b`, in the form produced by
`Pseudofunctor.isoMapOfCommSq` for the pseudofunctor of module categories:
crossing the square sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
lemma extendScalars_square_app_one_tmul {R S₁ S₂ T : Type u}
    [CommRing R] [CommRing S₁] [CommRing S₂] [CommRing T]
    (a : R →+* S₁) (b : R →+* S₂) (c : S₁ →+* T) (d : S₂ →+* T)
    (w : c.comp a = d.comp b) (M : ModuleCat.{u} R) (m : M)
    (η : extendScalars a ⋙ extendScalars c ⟶ extendScalars b ⋙ extendScalars d)
    (hη : η = (extendScalarsComp a c).inv ≫
      eqToHom (by rw [w]) ≫ (extendScalarsComp b d).hom) :
    η.app M ((1 : T) ⊗ₜ[S₁,c] ((1 : S₁) ⊗ₜ[R,a] m)) =
      (1 : T) ⊗ₜ[S₂,d] ((1 : S₂) ⊗ₜ[R,b] m) := by
  subst hη
  rw [NatTrans.comp_app, NatTrans.comp_app, comp_apply, comp_apply,
    extendScalarsComp_inv_app_one_tmul, eqToHom_app,
    eqToHom_extendScalars_obj_apply_tmul w, extendScalarsComp_hom_app_one_tmul]

end MateLemmas

end ModuleCat

namespace CommRingCat

open ModuleCat

/-- The pseudofunctor from `LocallyDiscrete (CommRingCatᵒᵖ)ᵒᵖ` to the
bicategory of adjunctions which sends a commutative ring `R` to the category
`ModuleCat R`, a ring morphism to the adjunction
`extendScalars ⊣ restrictScalars`. (The double opposite makes the source the
opposite of the category of affine schemes, as the descent machinery in
`Mathlib/CategoryTheory/Sites/Descent/` expects.) -/
@[simps! obj_obj map_l map_r map_adj
  mapId_hom_τl mapId_hom_τr mapId_inv_τl mapId_inv_τr
  mapComp_hom_τl mapComp_hom_τr mapComp_inv_τl mapComp_inv_τr]
noncomputable def moduleCatAdjPseudofunctor :
    Pseudofunctor (LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ) (Adj Cat.{u, u + 1}) :=
  LocallyDiscrete.mkPseudofunctor
    (fun R ↦ Adj.mk (Cat.of (ModuleCat.{u} R.unop.unop)))
    (fun f ↦ .mk (extendRestrictScalarsAdj f.unop.unop.hom).toCat)
    (fun R ↦ Adj.iso₂Mk (Cat.Hom.isoMk (extendScalarsId R.unop.unop))
      (Cat.Hom.isoMk (restrictScalarsId R.unop.unop).symm)
      (by
        apply Cat.Hom₂.ext
        rw [Bicategory.toNatTrans_conjugateEquiv]
        simp only [Adj.id_adj, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
          Bicategory.Adjunction.ofCat_id, Adjunction.ofCat_toCat, Iso.symm_hom]
        exact conjugateEquiv_extendScalarsId_hom _))
    (fun f g ↦ Adj.iso₂Mk
      (Cat.Hom.isoMk (extendScalarsComp f.unop.unop.hom g.unop.unop.hom))
      (Cat.Hom.isoMk (restrictScalarsComp f.unop.unop.hom g.unop.unop.hom).symm)
      (by
        apply Cat.Hom₂.ext
        rw [Bicategory.toNatTrans_conjugateEquiv]
        simp only [Adj.comp_adj, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
          Bicategory.Adjunction.ofCat_comp, Adjunction.ofCat_toCat, Iso.symm_hom]
        exact conjugateEquiv_extendScalarsComp_hom _ _))
    (fun f g h ↦ by
      apply Adj.hom₂_ext
      apply Cat.Hom₂.ext
      exact extendScalars_assoc' f.unop.unop.hom g.unop.unop.hom h.unop.unop.hom)
    (fun f ↦ by
      apply Adj.hom₂_ext
      apply Cat.Hom₂.ext
      exact extendScalars_id_comp f.unop.unop.hom)
    (fun f ↦ by
      apply Adj.hom₂_ext
      apply Cat.Hom₂.ext
      exact extendScalars_comp_id f.unop.unop.hom)

section Probes

variable {R S : (CommRingCat.{u}ᵒᵖ)ᵒᵖ} (f : R ⟶ S)

/-- The 1-cell of the pseudofunctor is reducibly the bicategorical packaging of
`extendRestrictScalarsAdj`; this defeq is load-bearing for the descent
application. -/
example : (moduleCatAdjPseudofunctor.map f.toLoc).adj =
    (extendRestrictScalarsAdj f.unop.unop.hom).toCat := rfl

example : Adjunction.ofCat (moduleCatAdjPseudofunctor.map f.toLoc).adj =
    extendRestrictScalarsAdj f.unop.unop.hom := rfl

end Probes

section Chevalley

variable {Y₁ Y₂ Z : CommRingCat.{u}ᵒᵖ} {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z}

set_option backward.isDefEq.respectTransparency false in
/-- The Chevalley condition holds unconditionally for the module pseudofunctor
over commutative rings: for any pushout square of commutative rings, the base
change morphism `C ⊗[A] M ⟶ (C ⊗[A] B) ⊗[B] M` is an isomorphism (the content
is `Algebra.IsPushout.cancelBaseChange`, no flatness hypothesis). -/
instance : moduleCatAdjPseudofunctor.{u}.Chevalley where
  isIso {Y₁ Y₂ Z} g₁ g₂ h M := by
    -- Reinterpret `M` as an object of `ModuleCat` so that instance search can
    -- see the carrier through the `Cat`-object spelling.
    let M₀ : ModuleCat.{u} ↑Y₂.unop := M
    change IsIso (moduleCatAdjPseudofunctor.baseChangeApp' h M₀)
    -- Ring-level data: `g₁.unop : Z₀ ⟶ Y₁₀`, `g₂.unop : Z₀ ⟶ Y₂₀`,
    -- projections `p₁.unop : Y₁₀ ⟶ W₀`, `p₂.unop : Y₂₀ ⟶ W₀`.
    algebraize [g₁.unop.hom, g₂.unop.hom, h.p₁.unop.hom, h.p₂.unop.hom,
      (h.p₁.unop.hom).comp g₁.unop.hom]
    -- The second scalar tower, via the commutativity of the square.
    have hsq : (h.p₁.unop.hom).comp g₁.unop.hom = (h.p₂.unop.hom).comp g₂.unop.hom := by
      have h1 : g₁.unop ≫ h.p₁.unop = g₂.unop ≫ h.p₂.unop := by
        rw [← unop_comp, ← unop_comp, h.condition]
      exact congr_arg CommRingCat.Hom.hom h1
    haveI : IsScalarTower ↑Z.unop ↑Y₂.unop ↑h.pullback.unop :=
      IsScalarTower.of_algebraMap_eq' hsq
    -- The square is a pushout of rings.
    haveI hpush : Algebra.IsPushout ↑Z.unop ↑Y₁.unop ↑Y₂.unop ↑h.pullback.unop := by
      rw [← CommRingCat.isPushout_iff_isPushout]
      have := h.isPullback.unop.flip
      simpa [RingHom.algebraMap_toAlgebra] using this
    -- Instances making `M₀` a module over the base ring.
    letI : Module ↑Z.unop ↑M₀ := Module.compHom _ g₂.unop.hom
    haveI : IsScalarTower ↑Z.unop ↑Y₂.unop ↑M₀ :=
      IsScalarTower.of_algebraMap_smul fun r m => rfl
    -- The concrete base-change isomorphism
    -- `Y₁₀ ⊗[Z₀] M ≃ₗ[Y₁₀] W₀ ⊗[Y₂₀] M`.
    let e := (Algebra.IsPushout.cancelBaseChange
      ↑Z.unop ↑Y₁.unop ↑Y₂.unop ↑h.pullback.unop ↑M₀).symm
    suffices key : moduleCatAdjPseudofunctor.baseChangeApp' h M₀ = e.toModuleIso.hom by
      rw [key]; infer_instance
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul y m =>
      -- Reduce to the generator `1 ⊗ₜ m'` by `Y₁₀`-linearity.
      have hgen : ∀ m' : ↑((restrictScalars g₂.unop.hom).obj M₀),
          (ModuleCat.Hom.hom (moduleCatAdjPseudofunctor.baseChangeApp' h M₀))
            ((1 : ↑Y₁.unop) ⊗ₜ[↑Z.unop] m') =
          (ModuleCat.Hom.hom e.toModuleIso.hom) ((1 : ↑Y₁.unop) ⊗ₜ[↑Z.unop] m') := by
        intro m'
        -- The structural isomorphism of the square is the clean composite of
        -- the two `extendScalarsComp` isomorphisms and the `eqToHom` induced
        -- by the commutativity of the square.
        have hη : (((moduleCatAdjPseudofunctor.comp Adj.forget₁).isoMapOfCommSq
            (Pseudofunctor.pbCommSq' h)).hom.toNatTrans :
              (extendScalars g₁.unop.hom ⋙ extendScalars h.p₁.unop.hom : _ ⥤ _) ⟶
                extendScalars g₂.unop.hom ⋙ extendScalars h.p₂.unop.hom) =
            (extendScalarsComp g₁.unop.hom h.p₁.unop.hom).inv ≫
              eqToHom (by rw [hsq]) ≫
                (extendScalarsComp g₂.unop.hom h.p₂.unop.hom).hom := by
          rw [show ((moduleCatAdjPseudofunctor.comp Adj.forget₁).isoMapOfCommSq
              (Pseudofunctor.pbCommSq' h)).hom =
            ((moduleCatAdjPseudofunctor.comp Adj.forget₁).mapComp g₁.op.toLoc
                h.p₁.op.toLoc).inv ≫
              (moduleCatAdjPseudofunctor.comp Adj.forget₁).map₂
                (eqToHom (by rw [(Pseudofunctor.pbCommSq' h).w])) ≫
              ((moduleCatAdjPseudofunctor.comp Adj.forget₁).mapComp g₂.op.toLoc
                h.p₂.op.toLoc).hom from rfl,
            Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_comp]
          refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) ?_ rfl)
          change ((eqToHom (show moduleCatAdjPseudofunctor.map
                (g₁.op.toLoc ≫ h.p₁.op.toLoc) =
              moduleCatAdjPseudofunctor.map (g₂.op.toLoc ≫ h.p₂.op.toLoc) from by
                rw [(Pseudofunctor.pbCommSq' h).w])).τl).toNatTrans = _
          rw [Bicategory.Adj.eqToHom_τl, Cat.Hom₂.eqToHom_toNatTrans]
        have hiso := extendScalars_square_app_one_tmul g₁.unop.hom g₂.unop.hom
          h.p₁.unop.hom h.p₂.unop.hom hsq ((restrictScalars g₂.unop.hom).obj M₀) m' _ hη
        -- Left-hand side: definitionally the counit applied after crossing the
        -- square, then evaluate on the generator.
        have hL : (ModuleCat.Hom.hom (moduleCatAdjPseudofunctor.baseChangeApp' h M₀))
            ((1 : ↑Y₁.unop) ⊗ₜ[↑Z.unop] m') =
            (1 : ↑h.pullback.unop) ⊗ₜ[↑Y₂.unop,h.p₂.unop.hom] m' := by
          refine Eq.trans (congrArg (fun t => ((extendScalars h.p₂.unop.hom).map
            ((extendRestrictScalarsAdj g₂.unop.hom).counit.app M₀)) t) hiso) ?_
          rw [ExtendScalars.map_tmul]
          exact congrArg (fun t => (1 : ↑h.pullback.unop) ⊗ₜ[↑Y₂.unop,h.p₂.unop.hom] t)
            (extendRestrictScalarsAdj_counit_app_apply_one_tmul g₂.unop.hom M₀ m')
        -- Right-hand side: `cancelBaseChange.symm` sends the generator to the
        -- generator.
        have hR : (ModuleCat.Hom.hom e.toModuleIso.hom)
            ((1 : ↑Y₁.unop) ⊗ₜ[↑Z.unop] m') =
            (1 : ↑h.pullback.unop) ⊗ₜ[↑Y₂.unop,h.p₂.unop.hom] m' := by
          refine Eq.trans
            (Algebra.IsPushout.cancelBaseChange_symm_tmul
              ↑Z.unop ↑Y₁.unop ↑Y₂.unop ↑h.pullback.unop ↑M₀ 1 m') ?_
          rw [map_one]
        exact hL.trans hR.symm
      let y₀ : ↑Y₁.unop := y
      rw [show (y ⊗ₜ[↑Z.unop] m :
            ↑((extendScalars g₁.unop.hom).obj ((restrictScalars g₂.unop.hom).obj M₀))) =
          y₀ • ((1 : ↑Y₁.unop) ⊗ₜ[↑Z.unop] m) from by
            rw [ExtendScalars.smul_tmul, mul_one],
        map_smul, map_smul, hgen]
      rfl

end Chevalley

end CommRingCat
