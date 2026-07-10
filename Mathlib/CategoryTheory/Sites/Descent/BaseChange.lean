/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Base change morphisms for descent data

Given a pseudofunctor `F` from `LocallyDiscrete Cᵒᵖ` to `Adj Cat` (i.e. a
bifibration-like situation where each `F.map g` carries an adjunction
`g^* ⊣ g_*`), a family of morphisms `f i : X i ⟶ S` and chosen pullbacks
`sq i j`, we define the base change morphism
`baseChangeApp F sq i₁ i₂ M : (f i₁)^* ((f i₂)_* M) ⟶ (p₁)_* ((p₂)^* M)`
(Kahn, *Descent: an approach via 2-category theory*, Eq. (1.2)).

The Beck–Chevalley condition asserts that these morphisms are isomorphisms;
it is the key hypothesis of the Bénabou–Roubaud theorem, which is proved in
`Mathlib/CategoryTheory/Sites/Descent/BenabouRoubaud.lean`.

This file also provides the coherence infrastructure for pulling back
`Pseudofunctor.isoMapOfCommSq` along factorizations
(`pullHom_isoMapOfCommSq_hom_app`), through which all coherence obligations
of the Bénabou–Roubaud comparison factor.

## References

* [B. Kahn, *Descent: an approach via 2-category theory*][kahn2024]
* [J. Bénabou, J. Roubaud, *Monades et descente*][benabou-roubaud1970]

-/

@[expose] public section

universe w₁ w₂ v₁ v₂ u₁ u₂ t v' v u' u

namespace CategoryTheory

open Opposite Limits Bicategory

namespace Limits.ChosenPullback

/- TODO(upstream): this constructor belongs in
`Mathlib/CategoryTheory/Limits/Shapes/Pullback/ChosenPullback.lean`; it is
stated here to keep this branch's build surface to new files only. -/

variable {C : Type u} [Category.{v} C] {A B Z W : C} {u : A ⟶ B} {v : B ⟶ Z}
  {w : W ⟶ Z}

/-- Pasting a chosen pullback `ht` of `(u, hb.p₁)` on top of a chosen pullback
`hb` of `(v, w)`: the pullback of `ht` is a chosen pullback of `(u ≫ v, w)`.
The composite legs are taken as explicit arguments so that callers can supply
their preferred spellings. -/
noncomputable def paste (hb : ChosenPullback v w) (ht : ChosenPullback u hb.p₁)
    (uv : A ⟶ Z) (q : ht.pullback ⟶ W)
    (huv : u ≫ v = uv := by cat_disch)
    (hq : ht.p₂ ≫ hb.p₂ = q := by cat_disch) :
    ChosenPullback uv w where
  pullback := ht.pullback
  p₁ := ht.p₁
  p₂ := q
  condition := by
    subst huv hq
    simp only [← Category.assoc, ht.condition]
    simp only [Category.assoc, hb.condition]
  isLimit := by
    subst huv hq
    exact (ht.isPullback.paste_vert hb.isPullback).isLimit

end Limits.ChosenPullback

namespace Pseudofunctor

open LocallyDiscreteOpToCat

section StrictBicategory

/- TODO(upstream): the lemmas in this section belong in
`Mathlib/CategoryTheory/Bicategory/Strict/Pseudofunctor.lean`, next to
`isoMapOfCommSq_horiz_id`; they are stated here to keep this branch's
build surface to new files only. -/

variable {B : Type u₁} {B' : Type u₂} [Bicategory.{w₁, v₁} B]
  [Strict B] [Bicategory.{w₂, v₂} B'] (F : B ⥤ᵖ B')

/-- The structural isomorphism of a commutative square whose parallel sides
are equal is the identity. -/
lemma isoMapOfCommSq_self {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}
    (sq : CommSq f f g g) :
    F.isoMapOfCommSq sq = Iso.refl _ := by
  rw [F.isoMapOfCommSq_eq sq (f ≫ g) rfl]
  exact Iso.symm_self_id _

/-- The structural isomorphisms of two commutative squares glued along a
common side compose to the structural isomorphism of the composite square. -/
lemma isoMapOfCommSq_trans {X Y₁ Y₂ Y₃ Z : B}
    {t₁ : X ⟶ Y₁} {t₂ : X ⟶ Y₂} {t₃ : X ⟶ Y₃}
    {r₁ : Y₁ ⟶ Z} {r₂ : Y₂ ⟶ Z} {r₃ : Y₃ ⟶ Z}
    (sq : CommSq t₁ t₂ r₁ r₂) (sq' : CommSq t₂ t₃ r₂ r₃)
    (sq'' : CommSq t₁ t₃ r₁ r₃) :
    F.isoMapOfCommSq sq ≪≫ F.isoMapOfCommSq sq' = F.isoMapOfCommSq sq'' := by
  rw [F.isoMapOfCommSq_eq sq (t₁ ≫ r₁) rfl,
    F.isoMapOfCommSq_eq sq' (t₁ ≫ r₁) (by rw [sq.w]),
    F.isoMapOfCommSq_eq sq'' (t₁ ≫ r₁) rfl]
  ext
  simp

/-- The structural isomorphism of a horizontally pasted commutative square
is the pasting of the structural isomorphisms of the two component squares,
conjugated by the structural isomorphisms of the composite functors. -/
@[to_app (attr := reassoc)]
lemma isoMapOfCommSq_paste {X Y₁ Y₂ Z₁ Z₂ Z₃ : B}
    {t₁ : X ⟶ Y₁} {t₂ : Y₁ ⟶ Y₂} {l₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₂} {r₂ : Y₂ ⟶ Z₃}
    {b₁ : Z₁ ⟶ Z₂} {b₂ : Z₂ ⟶ Z₃}
    (sq₁ : CommSq t₁ l₁ m b₁) (sq₂ : CommSq t₂ m r₂ b₂)
    (t : X ⟶ Y₂) (b : Z₁ ⟶ Z₃) (htc : t₁ ≫ t₂ = t) (hbc : b₁ ≫ b₂ = b)
    (sq : CommSq t l₁ r₂ b) :
    (F.isoMapOfCommSq sq).hom =
      (F.mapComp' t₁ t₂ t htc).hom ▷ F.map r₂ ≫ (α_ _ _ _).hom ≫
      F.map t₁ ◁ (F.isoMapOfCommSq sq₂).hom ≫ (α_ _ _ _).inv ≫
      (F.isoMapOfCommSq sq₁).hom ▷ F.map b₂ ≫ (α_ _ _ _).hom ≫
      F.map l₁ ◁ (F.mapComp' b₁ b₂ b hbc).inv := by
  subst htc hbc
  rw [F.isoMapOfCommSq_eq sq ((t₁ ≫ t₂) ≫ r₂) rfl,
    F.isoMapOfCommSq_eq sq₁ (t₁ ≫ m) rfl,
    F.isoMapOfCommSq_eq sq₂ (t₂ ≫ r₂) rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc]
  rw [← F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_assoc t₁ t₂ r₂ (t₁ ≫ t₂)
      (t₂ ≫ r₂) ((t₁ ≫ t₂) ≫ r₂) rfl rfl rfl,
    ← F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_assoc t₁ m b₂ (t₁ ≫ m)
      (t₂ ≫ r₂) ((t₁ ≫ t₂) ≫ r₂) rfl sq₂.w.symm (by simp),
    ← F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom l₁ b₁ b₂ (t₁ ≫ m)
      (b₁ ≫ b₂) ((t₁ ≫ t₂) ≫ r₂) sq₁.w.symm rfl
      (by simp only [Category.assoc, ← sq₂.w]),
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- Component version of `isoMapOfCommSq_paste` for pseudofunctors to `Cat`,
stated by hand without the (definitionally trivial) associator components: the
`@[to_app]`-generated `isoMapOfCommSq_paste_app` interleaves `eqToHom`s between
the four factors, which this version removes. -/
@[reassoc]
lemma isoMapOfCommSq_paste_app' (G : B ⥤ᵖ Cat.{v', u'})
    {X Y₁ Y₂ Z₁ Z₂ Z₃ : B}
    {t₁ : X ⟶ Y₁} {t₂ : Y₁ ⟶ Y₂} {l₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₂} {r₂ : Y₂ ⟶ Z₃}
    {b₁ : Z₁ ⟶ Z₂} {b₂ : Z₂ ⟶ Z₃}
    (sq₁ : CommSq t₁ l₁ m b₁) (sq₂ : CommSq t₂ m r₂ b₂)
    (t : X ⟶ Y₂) (b : Z₁ ⟶ Z₃) (htc : t₁ ≫ t₂ = t) (hbc : b₁ ≫ b₂ = b)
    (sq : CommSq t l₁ r₂ b) (N : (G.obj X)) :
    (G.isoMapOfCommSq sq).hom.toNatTrans.app N =
      (G.map r₂).toFunctor.map ((G.mapComp' t₁ t₂ t htc).hom.toNatTrans.app N) ≫
      (G.isoMapOfCommSq sq₂).hom.toNatTrans.app ((G.map t₁).toFunctor.obj N) ≫
      (G.map b₂).toFunctor.map ((G.isoMapOfCommSq sq₁).hom.toNatTrans.app N) ≫
      (G.mapComp' b₁ b₂ b hbc).inv.toNatTrans.app ((G.map l₁).toFunctor.obj N) := by
  have h := G.isoMapOfCommSq_paste_app sq₁ sq₂ t b htc hbc sq N
  -- `respectTransparency false`: the `eqToHom`s left by `to_app` have rfl-defeq
  -- endpoints whose spellings differ at the `instances` transparency.
  set_option backward.isDefEq.respectTransparency false in
    simpa using h

end StrictBicategory

variable {C : Type u} [Category.{v} C]

section Coherence

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/- TODO(upstream): the two `pullHom` calculus lemmas below belong in
`Mathlib/CategoryTheory/Sites/Descent/IsPrestack.lean`, next to `pullHom_id`
and `pullHom_pullHom`. -/

/- `respectTransparency false`: same root cause as `pullHom_id` and
`pullHom_pullHom` in `IsPrestack.lean` (unfolding `pullHom` exposes the
rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category`). -/
set_option backward.isDefEq.respectTransparency false in
/-- `pullHom` is compatible with composition. -/
@[reassoc]
lemma pullHom_comp ⦃X₁ X₂ X₃ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃M₃ : F.obj (.mk (op X₃))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄ ⦃f₃ : Y ⟶ X₃⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (hgf₁ : g ≫ f₁ = gf₁ := by cat_disch) (hgf₂ : g ≫ f₂ = gf₂ := by cat_disch)
    (hgf₃ : g ≫ f₃ = gf₃ := by cat_disch) :
    pullHom (φ ≫ ψ) g gf₁ gf₃ hgf₁ hgf₃ =
      pullHom φ g gf₁ gf₂ hgf₁ hgf₂ ≫ pullHom ψ g gf₂ gf₃ hgf₂ hgf₃ := by
  dsimp only [pullHom]
  simp

/- `respectTransparency false`: same root cause as `pullHom_comp` above. -/
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a morphism of the form `f₁^*(δ)` along `g` yields `(g ≫ f₁)^*(δ)`. -/
@[reassoc]
lemma pullHom_map ⦃X₁ : C⦄ ⦃M₁ M₂ : F.obj (.mk (op X₁))⦄ (δ : M₁ ⟶ M₂)
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁)
    (hgf₁ : g ≫ f₁ = gf₁ := by cat_disch) :
    pullHom ((F.map f₁.op.toLoc).toFunctor.map δ) g gf₁ gf₁ hgf₁ hgf₁ =
      (F.map gf₁.op.toLoc).toFunctor.map δ := by
  simp [pullHom]

/- `respectTransparency false`: unfolding `pullHom` exposes the rfl-defeq
`F.obj { as := op T } : Cat` vs `Bundled Category`, which the default
transparency does not unfold (same hatch as `pullHom_pullHom` in
`IsPrestack.lean`). -/
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the structural isomorphism `Pseudofunctor.isoMapOfCommSq` of a
commutative square over `S` along any morphism `g` factoring both legs yields
the structural isomorphism of the induced commutative square. Every coherence
obligation of the Bénabou–Roubaud comparison factors through this lemma. -/
@[reassoc]
lemma pullHom_isoMapOfCommSq_hom_app
    {S X₁ X₂ W : C} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S} {a₁ : W ⟶ X₁} {a₂ : W ⟶ X₂}
    (sq : CommSq f₁.op.toLoc f₂.op.toLoc a₁.op.toLoc a₂.op.toLoc)
    (M : F.obj (.mk (op S))) ⦃T : C⦄ (g : T ⟶ W) (q₁ : T ⟶ X₁) (q₂ : T ⟶ X₂)
    (sq' : CommSq f₁.op.toLoc f₂.op.toLoc q₁.op.toLoc q₂.op.toLoc)
    (hq₁ : g ≫ a₁ = q₁ := by cat_disch) (hq₂ : g ≫ a₂ = q₂ := by cat_disch) :
    pullHom ((F.isoMapOfCommSq sq).hom.toNatTrans.app M) g q₁ q₂ =
      (F.isoMapOfCommSq sq').hom.toNatTrans.app M := by
  rw [F.isoMapOfCommSq_eq sq (a₁ ≫ f₁).op.toLoc (by simp),
    F.isoMapOfCommSq_eq sq' (q₁ ≫ f₁).op.toLoc (by simp)]
  simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc]
  have exp₁ := F.mapComp'₀₁₃_inv_app
    f₁.op.toLoc a₁.op.toLoc g.op.toLoc
    (a₁ ≫ f₁).op.toLoc q₁.op.toLoc (q₁ ≫ f₁).op.toLoc
    (by simp) (by rw [← hq₁]; simp) (by simp) M
  have exp₂ := F.mapComp'₀₂₃_inv_app
    f₂.op.toLoc a₂.op.toLoc g.op.toLoc
    (a₁ ≫ f₁).op.toLoc q₂.op.toLoc (q₁ ≫ f₁).op.toLoc
    (by rw [← sq.w]; simp) (by rw [← hq₂]; simp) (by rw [← hq₁]; simp) M
  conv_rhs => rw [exp₁]
  simp only [Category.assoc]
  conv_rhs => rw [exp₂]
  simp only [Category.assoc]
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app]
  simp

/-- Degenerate case of `pullHom_isoMapOfCommSq_hom_app`: pulling back the
structural isomorphism of a square with equal horizontal legs along a morphism
equalizing the two vertical legs yields the identity. -/
lemma pullHom_isoMapOfCommSq_hom_app_of_eq
    {S X W : C} {f₀ : X ⟶ S} {a₁ a₂ : W ⟶ X}
    (sq : CommSq f₀.op.toLoc f₀.op.toLoc a₁.op.toLoc a₂.op.toLoc)
    (M : F.obj (.mk (op S))) ⦃T : C⦄ (g : T ⟶ W) (q : T ⟶ X)
    (hq₁ : g ≫ a₁ = q := by cat_disch) (hq₂ : g ≫ a₂ = q := by cat_disch) :
    pullHom ((F.isoMapOfCommSq sq).hom.toNatTrans.app M) g q q = 𝟙 _ := by
  rw [pullHom_isoMapOfCommSq_hom_app sq M g q q ⟨rfl⟩ hq₁ hq₂,
    F.isoMapOfCommSq_self]
  rfl

end Coherence

section BaseChangeSquare

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})
  {Y₁ Y₂ Z : C} {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z}

/-- The commutative square in `LocallyDiscrete Cᵒᵖ` associated to an arbitrary
chosen pullback square. -/
abbrev pbCommSq' (h : ChosenPullback g₁ g₂) :
    CommSq g₁.op.toLoc g₂.op.toLoc h.p₁.op.toLoc h.p₂.op.toLoc :=
  h.isPullback.toCommSq.op.flip.toLoc

/-- The base change morphism `g₁^* (g₂_* M) ⟶ (p₁)_* ((p₂)^* M)` associated to
an arbitrary chosen pullback square `h` for a cospan `g₁ : Y₁ ⟶ Z ⟵ Y₂ : g₂`,
where `p₁`, `p₂` are the projections of `h`. This is the morphism `χ` of
[Kahn, Eq. (1.2)]: the unit of the `p₁`-adjunction followed by `(p₁)_*`
applied to the structural isomorphism of the square and the counit of the
`g₂`-adjunction. `baseChangeApp` is the specialization to a square of a chosen
family over a fixed base (see `baseChangeApp_eq`). -/
noncomputable def baseChangeApp' (h : ChosenPullback g₁ g₂)
    (M : (F.obj (.mk (op Y₂))).obj) :
    (F.map g₁.op.toLoc).l.toFunctor.obj
      ((F.map g₂.op.toLoc).r.toFunctor.obj M) ⟶
    (F.map h.p₁.op.toLoc).r.toFunctor.obj
      ((F.map h.p₂.op.toLoc).l.toFunctor.obj M) :=
  (F.map h.p₁.op.toLoc).adj.unit.toNatTrans.app _ ≫
    (F.map h.p₁.op.toLoc).r.toFunctor.map
      (((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' h)).hom.toNatTrans.app
          ((F.map g₂.op.toLoc).r.toFunctor.obj M) ≫
        ((F.comp Adj.forget₁).map h.p₂.op.toLoc).toFunctor.map
          ((F.map g₂.op.toLoc).adj.counit.toNatTrans.app M))

/-- Expanding `p₁^*(χ) ≫ ε^{p₁}`: the unit inside `baseChangeApp'` cancels via
the left triangle identity, leaving the structural isomorphism of the square
followed by `p₂^*` of the counit of the `g₂`-adjunction. -/
@[reassoc]
lemma map_baseChangeApp'_counit (h : ChosenPullback g₁ g₂)
    (M : (F.obj (.mk (op Y₂))).obj) :
    (F.map h.p₁.op.toLoc).l.toFunctor.map (baseChangeApp' F h M) ≫
      (F.map h.p₁.op.toLoc).adj.counit.toNatTrans.app
        ((F.map h.p₂.op.toLoc).l.toFunctor.obj M) =
    ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' h)).hom.toNatTrans.app
      ((F.map g₂.op.toLoc).r.toFunctor.obj M) ≫
    ((F.comp Adj.forget₁).map h.p₂.op.toLoc).toFunctor.map
      ((F.map g₂.op.toLoc).adj.counit.toNatTrans.app M) := by
  dsimp only [baseChangeApp']
  -- `respectTransparency false`: unfolding `baseChangeApp'` exposes the
  -- rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same root
  -- cause as the hatch on `pullHom_isoMapOfCommSq_hom_app`), under which the
  -- unfolded goal is not type-correct at the `instances` transparency `rw`
  -- uses for its motive.
  set_option backward.isDefEq.respectTransparency false in
    rw [Functor.map_comp, Category.assoc, Adj.counit_naturality,
      Adj.left_triangle_components_assoc]
  exact Category.id_comp _

/- `respectTransparency false`: unfolding `baseChangeApp'` exposes the
rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same root cause
as the hatch on `pullHom_isoMapOfCommSq_hom_app`). -/
set_option backward.isDefEq.respectTransparency false in
/-- [Kahn §2.1] Naturality of the base change morphism in the module argument.
For `g : M₁ ⟶ M₂`, the base change commutes with functorial actions:
`χ(M₁) ≫ (p₁)_*(p₂^*(g)) = g₁^*(g₂_*(g)) ≫ χ(M₂)`. -/
@[reassoc]
lemma baseChangeApp'_naturality (h : ChosenPullback g₁ g₂)
    {M₁ M₂ : (F.obj (.mk (op Y₂))).obj} (g : M₁ ⟶ M₂) :
    baseChangeApp' F h M₁ ≫
      (F.map h.p₁.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).map h.p₂.op.toLoc).toFunctor.map g) =
    (F.map g₁.op.toLoc).l.toFunctor.map
      ((F.map g₂.op.toLoc).r.toFunctor.map g) ≫
    baseChangeApp' F h M₂ := by
  dsimp only [baseChangeApp']
  rw [Category.assoc, ← Functor.map_comp, ← Category.assoc,
    ← Adj.unit_naturality_assoc, ← Functor.map_comp]
  congr 1; congr 1
  -- Inner: `(iso₁ ≫ p₂^*(ε₁)) ≫ p₂^*(g) = p₁^*(g₁^*(g₂_*(g))) ≫ iso₂ ≫ p₂^*(ε₂)`
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Adj.counit_naturality, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  -- `iso₁ ≫ target.map (g₂_*(g)) = source.map (g₂_*(g)) ≫ iso₂`: bridge the
  -- `(F.map _).l` spellings to `(F.comp Adj.forget₁).map`, fold the composite,
  -- and conclude by naturality of the structural isomorphism.
  rw [show (F.map h.p₁.op.toLoc).l.toFunctor.map
        ((F.map g₁.op.toLoc).l.toFunctor.map
          ((F.map g₂.op.toLoc).r.toFunctor.map g)) =
      ((F.comp Adj.forget₁).map h.p₁.op.toLoc).toFunctor.map
        (((F.comp Adj.forget₁).map g₁.op.toLoc).toFunctor.map
          ((F.map g₂.op.toLoc).r.toFunctor.map g)) from rfl,
    ← Cat.Hom.comp_map]
  exact (((F.comp Adj.forget₁).isoMapOfCommSq
    (pbCommSq' h)).hom.toNatTrans.naturality
    ((F.map g₂.op.toLoc).r.toFunctor.map g)).symm

/- `respectTransparency false`: unfolding `baseChangeApp'` exposes the
rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same root cause
as the hatch on `pullHom_isoMapOfCommSq_hom_app`). -/
set_option backward.isDefEq.respectTransparency false in
/-- Composing `g₁^*` of the unit of the `g₂`-adjunction with the base change
morphism of `g₂^* M` yields the unit of the `p₁`-adjunction followed by
`(p₁)_*` of the structural isomorphism of the square: the counit inside
`baseChangeApp'` cancels the unit via the left triangle identity. -/
@[reassoc]
lemma map_unit_baseChangeApp' (h : ChosenPullback g₁ g₂)
    (M : (F.obj (.mk (op Z))).obj) :
    (F.map g₁.op.toLoc).l.toFunctor.map
        ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M) ≫
      baseChangeApp' F h ((F.map g₂.op.toLoc).l.toFunctor.obj M) =
    (F.map h.p₁.op.toLoc).adj.unit.toNatTrans.app
        ((F.map g₁.op.toLoc).l.toFunctor.obj M) ≫
      (F.map h.p₁.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' h)).hom.toNatTrans.app M) := by
  -- The adjunct `p₁^*(LHS) ≫ ε` of the left-hand side is the structural
  -- isomorphism at `M`: bridge the `(F.map _).l` spelling to
  -- `(F.comp Adj.forget₁).map`, fold the separated functors into the
  -- composite, move the unit across the structural isomorphism by
  -- naturality, and collapse `g₂^*(η₂) ≫ ε₂(g₂^*)` via the left triangle
  -- identity.
  have key : (F.map h.p₁.op.toLoc).l.toFunctor.map
      ((F.map g₁.op.toLoc).l.toFunctor.map
          ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M) ≫
        baseChangeApp' F h ((F.map g₂.op.toLoc).l.toFunctor.obj M)) ≫
      (F.map h.p₁.op.toLoc).adj.counit.toNatTrans.app
        ((F.map h.p₂.op.toLoc).l.toFunctor.obj
          ((F.map g₂.op.toLoc).l.toFunctor.obj M)) =
      ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' h)).hom.toNatTrans.app M := by
    rw [Functor.map_comp, Category.assoc, map_baseChangeApp'_counit,
      show (F.map h.p₁.op.toLoc).l.toFunctor.map
          ((F.map g₁.op.toLoc).l.toFunctor.map
            ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M)) =
        ((F.comp Adj.forget₁).map h.p₁.op.toLoc).toFunctor.map
          (((F.comp Adj.forget₁).map g₁.op.toLoc).toFunctor.map
            ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M)) from rfl,
      ← Cat.Hom.comp_map,
      -- `.app` arguments are term positions: bridge the nested `r₂(l₂(—))`
      -- spelling to the composite `(l₂ ≫ r₂)(—)` spelling that the unit's
      -- naturality produces.
      show ((F.comp Adj.forget₁).isoMapOfCommSq
          (pbCommSq' h)).hom.toNatTrans.app
            ((F.map g₂.op.toLoc).r.toFunctor.obj
              ((F.map g₂.op.toLoc).l.toFunctor.obj M)) =
        ((F.comp Adj.forget₁).isoMapOfCommSq
          (pbCommSq' h)).hom.toNatTrans.app
            (((F.map g₂.op.toLoc).l ≫ (F.map g₂.op.toLoc).r).toFunctor.obj M)
        from rfl,
      ((F.comp Adj.forget₁).isoMapOfCommSq
        (pbCommSq' h)).hom.toNatTrans.naturality_assoc
        ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M),
      Cat.Hom.comp_map, ← Functor.map_comp,
      show ((F.comp Adj.forget₁).map g₂.op.toLoc).toFunctor.map
          ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M) =
        (F.map g₂.op.toLoc).l.toFunctor.map
          ((F.map g₂.op.toLoc).adj.unit.toNatTrans.app M) from rfl,
      Adj.left_triangle_components (F.map g₂.op.toLoc) M,
      -- A bare `Functor.map_id` here has an ill-typed motive; the explicitly
      -- spelled equation keeps the abstraction well-typed.
      show ((F.comp Adj.forget₁).map h.p₂.op.toLoc).toFunctor.map
          (𝟙 ((F.map g₂.op.toLoc).l.toFunctor.obj M)) =
        𝟙 (((F.comp Adj.forget₁).map h.p₂.op.toLoc).toFunctor.obj
          ((F.map g₂.op.toLoc).l.toFunctor.obj M)) from Functor.map_id _ _]
    -- The leftover `𝟙^*`-spelled application argument is rfl-defeq to `M`.
    exact (Category.comp_id _).trans rfl
  -- Transpose in term mode: the left-hand side is the image of its adjunct
  -- under `homEquiv`, `key` rewrites the adjunct, and the right-hand side is
  -- definitionally the image of the structural isomorphism.
  exact (((Adjunction.ofCat (F.map h.p₁.op.toLoc).adj).homEquiv _ _).apply_symm_apply
      _).symm.trans
    (congrArg (fun t => (Adjunction.ofCat (F.map h.p₁.op.toLoc).adj).homEquiv _ _ t) key)

end BaseChangeSquare

/-- The Chevalley condition (condition (C) of [Bénabou–Roubaud
1970][benabou-roubaud1970], the exchange condition of [Kahn, Def. 2.1]): the
base change morphism of every chosen pullback square in `C` is an isomorphism.

Since `IsIso (baseChangeApp' F h M)` transports across the canonical
isomorphism between any two chosen pullbacks of the same cospan, the
quantification over the choices `h` is harmless. -/
class Chevalley (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}) : Prop where
  isIso : ∀ ⦃Y₁ Y₂ Z : C⦄ ⦃g₁ : Y₁ ⟶ Z⦄ ⦃g₂ : Y₂ ⟶ Z⦄ (h : ChosenPullback g₁ g₂)
    (M : (F.obj (.mk (op Y₂))).obj), IsIso (baseChangeApp' F h M)

attribute [instance] Chevalley.isIso

section BaseChangePaste

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})
  {A B' Z W : C} {u : A ⟶ B'} {v : B' ⟶ Z} {w : W ⟶ Z}

/-- [Kahn, Eq. (1.5)] The pasting law for base change morphisms: the base
change morphism of a vertically pasted rectangle is the base change morphism
of the bottom square under `u^*`, followed by the base change morphism of the
top square, conjugated by the structural isomorphisms of the composite
functors. -/
@[reassoc]
lemma baseChangeApp'_paste (hb : ChosenPullback v w) (ht : ChosenPullback u hb.p₁)
    (uv : A ⟶ Z) (q : ht.pullback ⟶ W)
    (huv : u ≫ v = uv) (hq : ht.p₂ ≫ hb.p₂ = q)
    (M : (F.obj (.mk (op W))).obj) :
    baseChangeApp' F (hb.paste ht uv q huv hq) M =
      ((F.comp Adj.forget₁).mapComp' v.op.toLoc u.op.toLoc uv.op.toLoc
          (by subst huv; rfl)).hom.toNatTrans.app
        ((F.map w.op.toLoc).r.toFunctor.obj M) ≫
      (F.map u.op.toLoc).l.toFunctor.map (baseChangeApp' F hb M) ≫
      baseChangeApp' F ht ((F.map hb.p₂.op.toLoc).l.toFunctor.obj M) ≫
      (F.map ht.p₁.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
            (by subst hq; rfl)).inv.toNatTrans.app M) := by
  -- The adjunct `p₁^*(—) ≫ ε` of the right-hand side: counit naturality
  -- peels off the final conjugation, the two `map_baseChangeApp'_counit`
  -- collapse both base change morphisms, and the structural isomorphisms of
  -- the two squares paste to the structural isomorphism of the rectangle.
  have key : (F.map ht.p₁.op.toLoc).l.toFunctor.map
      (((F.comp Adj.forget₁).mapComp' v.op.toLoc u.op.toLoc uv.op.toLoc
          (by subst huv; rfl)).hom.toNatTrans.app
          ((F.map w.op.toLoc).r.toFunctor.obj M) ≫
        (F.map u.op.toLoc).l.toFunctor.map (baseChangeApp' F hb M) ≫
        baseChangeApp' F ht ((F.map hb.p₂.op.toLoc).l.toFunctor.obj M) ≫
        (F.map ht.p₁.op.toLoc).r.toFunctor.map
          (((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
              (by subst hq; rfl)).inv.toNatTrans.app M)) ≫
      (F.map ht.p₁.op.toLoc).adj.counit.toNatTrans.app
        ((F.map q.op.toLoc).l.toFunctor.obj M) =
      ((F.comp Adj.forget₁).isoMapOfCommSq (t := uv.op.toLoc) (l := w.op.toLoc)
          (r := ht.p₁.op.toLoc) (b := q.op.toLoc)
          (pbCommSq' (hb.paste ht uv q huv hq))).hom.toNatTrans.app
        ((F.map w.op.toLoc).r.toFunctor.obj M) ≫
      ((F.comp Adj.forget₁).map q.op.toLoc).toFunctor.map
        ((F.map w.op.toLoc).adj.counit.toNatTrans.app M) := by
    -- Counit naturality peels the final conjugation off the counit.
    have hcn : (F.map ht.p₁.op.toLoc).l.toFunctor.map
        ((F.map ht.p₁.op.toLoc).r.toFunctor.map
          (((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
              (by subst hq; rfl)).inv.toNatTrans.app M)) ≫
        (F.map ht.p₁.op.toLoc).adj.counit.toNatTrans.app
          ((F.map q.op.toLoc).l.toFunctor.obj M) =
        (F.map ht.p₁.op.toLoc).adj.counit.toNatTrans.app
          ((F.map ht.p₂.op.toLoc).l.toFunctor.obj
            ((F.map hb.p₂.op.toLoc).l.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
            (by subst hq; rfl)).inv.toNatTrans.app M :=
      Adj.counit_naturality _ _
    -- Naturality of the top structural isomorphism at the bottom base change.
    have hnt : (F.map ht.p₁.op.toLoc).l.toFunctor.map
        ((F.map u.op.toLoc).l.toFunctor.map (baseChangeApp' F hb M)) ≫
        ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' ht)).hom.toNatTrans.app
          ((F.map hb.p₁.op.toLoc).r.toFunctor.obj
            ((F.map hb.p₂.op.toLoc).l.toFunctor.obj M)) =
        ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' ht)).hom.toNatTrans.app
          ((F.map v.op.toLoc).l.toFunctor.obj
            ((F.map w.op.toLoc).r.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
          ((F.map hb.p₁.op.toLoc).l.toFunctor.map (baseChangeApp' F hb M)) :=
      ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' ht)).hom.toNatTrans.naturality
        (baseChangeApp' F hb M)
    -- The bottom `map_baseChangeApp'_counit`, functored under `ht.p₂^*`.
    have hcb : ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
        ((F.map hb.p₁.op.toLoc).l.toFunctor.map (baseChangeApp' F hb M)) ≫
        ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
          ((F.map hb.p₁.op.toLoc).adj.counit.toNatTrans.app
            ((F.map hb.p₂.op.toLoc).l.toFunctor.obj M)) =
        ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
          (((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' hb)).hom.toNatTrans.app
            ((F.map w.op.toLoc).r.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
          (((F.comp Adj.forget₁).map hb.p₂.op.toLoc).toFunctor.map
            ((F.map w.op.toLoc).adj.counit.toNatTrans.app M)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact Functor.congr_map _ (map_baseChangeApp'_counit F hb M)
    -- Naturality of the bottom compositor at the `w`-counit.
    have hnq : ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
        (((F.comp Adj.forget₁).map hb.p₂.op.toLoc).toFunctor.map
          ((F.map w.op.toLoc).adj.counit.toNatTrans.app M)) ≫
        ((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
            (by subst hq; rfl)).inv.toNatTrans.app M =
        ((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
            (by subst hq; rfl)).inv.toNatTrans.app
          ((F.map w.op.toLoc).l.toFunctor.obj
            ((F.map w.op.toLoc).r.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).map q.op.toLoc).toFunctor.map
          ((F.map w.op.toLoc).adj.counit.toNatTrans.app M) :=
      ((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
        (by subst hq; rfl)).inv.toNatTrans.naturality
        ((F.map w.op.toLoc).adj.counit.toNatTrans.app M)
    -- The four structural factors paste to the structural isomorphism of the
    -- rectangle (`isoMapOfCommSq_paste_app'`), stated with the spellings the
    -- rewrites above leave in the goal.
    have hfold : ((F.comp Adj.forget₁).isoMapOfCommSq (t := uv.op.toLoc)
        (l := w.op.toLoc) (r := ht.p₁.op.toLoc) (b := q.op.toLoc)
        (pbCommSq' (hb.paste ht uv q huv hq))).hom.toNatTrans.app
          ((F.map w.op.toLoc).r.toFunctor.obj M) =
        (F.map ht.p₁.op.toLoc).l.toFunctor.map
          (((F.comp Adj.forget₁).mapComp' v.op.toLoc u.op.toLoc uv.op.toLoc
              (by subst huv; rfl)).hom.toNatTrans.app
            ((F.map w.op.toLoc).r.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' ht)).hom.toNatTrans.app
          ((F.map v.op.toLoc).l.toFunctor.obj
            ((F.map w.op.toLoc).r.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).map ht.p₂.op.toLoc).toFunctor.map
          (((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq' hb)).hom.toNatTrans.app
            ((F.map w.op.toLoc).r.toFunctor.obj M)) ≫
        ((F.comp Adj.forget₁).mapComp' hb.p₂.op.toLoc ht.p₂.op.toLoc q.op.toLoc
            (by subst hq; rfl)).inv.toNatTrans.app
          ((F.map w.op.toLoc).l.toFunctor.obj
            ((F.map w.op.toLoc).r.toFunctor.obj M)) :=
      (F.comp Adj.forget₁).isoMapOfCommSq_paste_app' (pbCommSq' hb) (pbCommSq' ht)
        uv.op.toLoc q.op.toLoc (by subst huv; rfl) (by subst hq; rfl)
        (pbCommSq' (hb.paste ht uv q huv hq)) ((F.map w.op.toLoc).r.toFunctor.obj M)
    -- Hatch (see Implementation notes): splitting the composite exposes the
    -- mixed spellings.
    set_option backward.isDefEq.respectTransparency false in
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
        Category.assoc, Category.assoc, hcn,
        map_baseChangeApp'_counit_assoc F ht ((F.map hb.p₂.op.toLoc).l.toFunctor.obj M)]
    set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc]
    set_option backward.isDefEq.respectTransparency false in
      rw [reassoc_of% hnt, reassoc_of% hcb, hnq, hfold]
    set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc]
  -- Transpose in term mode: both sides have the same adjunct.
  exact (((Adjunction.ofCat (F.map ht.p₁.op.toLoc).adj).homEquiv _ _).apply_symm_apply
      _).symm.trans
    ((congrArg (fun t => (Adjunction.ofCat (F.map ht.p₁.op.toLoc).adj).homEquiv _ _ t)
      ((map_baseChangeApp'_counit F (hb.paste ht uv q huv hq) M).trans key.symm)).trans
    (((Adjunction.ofCat (F.map ht.p₁.op.toLoc).adj).homEquiv _ _).apply_symm_apply _))

end BaseChangePaste

section BaseChange

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})
  (sq : ∀ i j, ChosenPullback (f i) (f j))

/-- The commutative square in `LocallyDiscrete Cᵒᵖ` associated to a
chosen pullback square. -/
abbrev pbCommSq (i₁ i₂ : ι) :
    CommSq (f i₁).op.toLoc (f i₂).op.toLoc
      (sq i₁ i₂).p₁.op.toLoc (sq i₁ i₂).p₂.op.toLoc :=
  (sq i₁ i₂).isPullback.toCommSq.op.flip.toLoc

/-- The base change morphism `(f i₁)^* ((f i₂)_* M) ⟶ (p₁)_* ((p₂)^* M)`
associated to a chosen pullback square, where `p₁`, `p₂` are the projections
of the chosen pullback of `f i₁` and `f i₂`. This is the morphism `χ` of
[Kahn, Eq. (1.2)]: the unit of the `p₁`-adjunction followed by `(p₁)_*`
applied to the structural isomorphism of the square and the counit of the
`f i₂`-adjunction. The Beck–Chevalley condition asserts this is an
isomorphism. -/
noncomputable def baseChangeApp (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj) :
    (F.map (f i₁).op.toLoc).l.toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M) ⟶
    (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.obj
      ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj M) :=
  (F.map (sq i₁ i₂).p₁.op.toLoc).adj.unit.toNatTrans.app _ ≫
    (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
      (((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
          ((F.map (f i₂).op.toLoc).r.toFunctor.obj M) ≫
        ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app M))

/-- The family base change morphism is the general one, evaluated at the
chosen pullback square of the family. -/
lemma baseChangeApp_eq (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj) :
    baseChangeApp F sq i₁ i₂ M = baseChangeApp' F (sq i₁ i₂) M :=
  rfl

/-- Under the global Chevalley condition, the Beck–Chevalley hypothesis holds
for every square of the chosen family. -/
instance isIso_baseChangeApp [F.Chevalley] (i₁ i₂ : ι)
    (M : (F.obj (.mk (op (X i₂)))).obj) :
    IsIso (baseChangeApp F sq i₁ i₂ M) :=
  baseChangeApp_eq F sq i₁ i₂ M ▸ Chevalley.isIso (sq i₁ i₂) M

/-- Expanding `p₁^*(χ) ≫ ε^{p₁}`: the unit inside `baseChangeApp` cancels via
the left triangle identity, leaving the structural isomorphism of the square
followed by `p₂^*` of the counit of the `f i₂`-adjunction. -/
@[reassoc]
lemma map_baseChangeApp_counit (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj) :
    (F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.map (baseChangeApp F sq i₁ i₂ M) ≫
      (F.map (sq i₁ i₂).p₁.op.toLoc).adj.counit.toNatTrans.app
        ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj M) =
    ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M) ≫
    ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app M) := by
  dsimp only [baseChangeApp]
  -- `respectTransparency false`: unfolding `baseChangeApp` exposes the
  -- rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same root
  -- cause as the hatch on `pullHom_isoMapOfCommSq_hom_app`), under which the
  -- unfolded goal is not type-correct at the `instances` transparency `rw`
  -- uses for its motive.
  set_option backward.isDefEq.respectTransparency false in
    rw [Functor.map_comp, Category.assoc, Adj.counit_naturality,
      Adj.left_triangle_components_assoc]
  exact Category.id_comp _

/- `respectTransparency false`: unfolding `baseChangeApp` exposes the
rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same root cause
as the hatch on `pullHom_isoMapOfCommSq_hom_app`). -/
set_option backward.isDefEq.respectTransparency false in
/-- [Kahn §2.1] Naturality of the base change morphism in the module argument.
For `g : M₁ ⟶ M₂`, the base change commutes with functorial actions:
`χ(M₁) ≫ (p₁)_*(p₂^*(g)) = (f i₁)^*((f i₂)_*(g)) ≫ χ(M₂)`. -/
@[reassoc]
lemma baseChangeApp_naturality (i₁ i₂ : ι)
    {M₁ M₂ : (F.obj (.mk (op (X i₂)))).obj} (g : M₁ ⟶ M₂) :
    baseChangeApp F sq i₁ i₂ M₁ ≫
      (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map g) =
    (F.map (f i₁).op.toLoc).l.toFunctor.map
      ((F.map (f i₂).op.toLoc).r.toFunctor.map g) ≫
    baseChangeApp F sq i₁ i₂ M₂ := by
  dsimp only [baseChangeApp]
  rw [Category.assoc, ← Functor.map_comp, ← Category.assoc,
    ← Adj.unit_naturality_assoc, ← Functor.map_comp]
  congr 1; congr 1
  -- Inner: `(iso₁ ≫ p₂^*(ε₁)) ≫ p₂^*(g) = p₁^*(f₁^*(f₂,*(g))) ≫ iso₂ ≫ p₂^*(ε₂)`
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Adj.counit_naturality, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  -- `iso₁ ≫ target.map (f₂,*(g)) = source.map (f₂,*(g)) ≫ iso₂`: bridge the
  -- `(F.map _).l` spellings to `(F.comp Adj.forget₁).map`, fold the composite,
  -- and conclude by naturality of the structural isomorphism.
  rw [show (F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.map
        ((F.map (f i₁).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map g)) =
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        (((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map g)) from rfl,
    ← Cat.Hom.comp_map]
  exact (((F.comp Adj.forget₁).isoMapOfCommSq
    (pbCommSq sq i₁ i₂)).hom.toNatTrans.naturality
    ((F.map (f i₂).op.toLoc).r.toFunctor.map g)).symm

variable {F sq} in
/-- The forward comparison `ξ` of [Kahn, Eq. (1.3)]: given a
coalgebra-shaped morphism `φ : M₁ ⟶ (f i₁)^* ((f i₂)_* M₂)`, this is the
descent-data-shaped morphism `p₁^* M₁ ⟶ p₂^* M₂` given by
`p₁^*(φ)` followed by the structural isomorphism of the pullback square
and the counit of the `f i₂`-adjunction. -/
noncomputable def forwardHom (i₁ i₂ : ι)
    {M₁ : (F.obj (.mk (op (X i₁)))).obj} {M₂ : (F.obj (.mk (op (X i₂)))).obj}
    (φ : M₁ ⟶ (F.map (f i₁).op.toLoc).l.toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂)) :
    ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.obj M₂ :=
  ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map φ ≫
    ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂) ≫
    ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app M₂)

variable {F sq} in
/-- The backward comparison `ζ`: given a descent-data-shaped morphism
`ψ : p₁^* M₁ ⟶ p₂^* M₂` and assuming the Beck–Chevalley condition for the
square `(i₁, i₂)`, this is the coalgebra-shaped morphism
`M₁ ⟶ (f i₁)^* ((f i₂)_* M₂)` given by the unit of the `p₁`-adjunction,
`(p₁)_*(ψ)` and the inverse of the base change morphism. -/
noncomputable def backwardHom (i₁ i₂ : ι)
    {M₁ : (F.obj (.mk (op (X i₁)))).obj} {M₂ : (F.obj (.mk (op (X i₂)))).obj}
    (ψ : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.obj M₂)
    [hBC : IsIso (baseChangeApp F sq i₁ i₂ M₂)] :
    M₁ ⟶ (F.map (f i₁).op.toLoc).l.toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂) :=
  (F.map (sq i₁ i₂).p₁.op.toLoc).adj.unit.toNatTrans.app M₁ ≫
    (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map ψ ≫
    -- `(I := hBC)`: the expected hom type flowing in from `≫` is spelled via
    -- `(F.comp Adj.forget₁).map`, while `hBC`'s subject is spelled via
    -- `(F.map _).l`; these are defeq only by unfolding `Adj.forget₁`, which
    -- instance resolution does not do, so the instance must be passed by hand.
    inv (baseChangeApp F sq i₁ i₂ M₂) (I := hBC)

/- `respectTransparency false`: unfolding `forwardHom`/`backwardHom` exposes
the rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same root
cause as the hatch on `pullHom_isoMapOfCommSq_hom_app`), under which the
unfolded goal is not type-correct at the transparency `rw` uses. -/
set_option backward.isDefEq.respectTransparency false in
variable {F sq} in
/-- Round trip `ξ ∘ ζ = id`: the forward comparison applied to the backward
comparison of a descent-data-shaped morphism `ψ` gives back `ψ`. -/
lemma forwardHom_backwardHom (i₁ i₂ : ι)
    {M₁ : (F.obj (.mk (op (X i₁)))).obj} {M₂ : (F.obj (.mk (op (X i₂)))).obj}
    (ψ : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.obj M₂)
    [hBC : IsIso (baseChangeApp F sq i₁ i₂ M₂)] :
    forwardHom i₁ i₂ (backwardHom i₁ i₂ ψ) = ψ := by
  dsimp only [forwardHom, backwardHom]
  rw [show ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map _ =
    (F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.map _ from rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [show (F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.map
        (inv (baseChangeApp F sq i₁ i₂ M₂)) ≫
      ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
        ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app M₂) =
    (F.map (sq i₁ i₂).p₁.op.toLoc).adj.counit.toNatTrans.app
      ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj M₂) from by
    rw [← map_baseChangeApp_counit, ← Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, Functor.map_id, Category.id_comp]]
  -- Bridge the `(F.map _).l` vs `(F.comp Adj.forget₁).map` spellings of the
  -- counit's object arguments so that `Adj.counit_naturality` (whose implicit
  -- objects come from `ψ`'s composite-spelled type) and
  -- `Adj.left_triangle_components` can pattern-match.
  rw [show (F.map (sq i₁ i₂).p₁.op.toLoc).adj.counit.toNatTrans.app
        ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj M₂) =
      (F.map (sq i₁ i₂).p₁.op.toLoc).adj.counit.toNatTrans.app
        (((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.obj M₂)
      from rfl,
    Adj.counit_naturality, Adj.left_triangle_components_assoc]
  exact Category.id_comp _

/- `respectTransparency false`: same root cause as `forwardHom_backwardHom`. -/
set_option backward.isDefEq.respectTransparency false in
variable {F sq} in
/-- The forward comparison intertwines post-composition with
`(f i₁)^*((f i₂)_*(g))` and post-composition with `p₂^*(g)`. -/
@[reassoc]
lemma forwardHom_comp_map (i₁ i₂ : ι)
    {M₁ : (F.obj (.mk (op (X i₁)))).obj} {M₂ M₂' : (F.obj (.mk (op (X i₂)))).obj}
    (φ : M₁ ⟶ (F.map (f i₁).op.toLoc).l.toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂))
    (g : M₂ ⟶ M₂') :
    forwardHom i₁ i₂ (φ ≫ (F.map (f i₁).op.toLoc).l.toFunctor.map
        ((F.map (f i₂).op.toLoc).r.toFunctor.map g)) =
      forwardHom i₁ i₂ φ ≫
        ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map g := by
  dsimp only [forwardHom]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  -- Bridge the `(F.map _).l` spelling to `(F.comp Adj.forget₁).map`, fold the
  -- separated functors into the composite, move `f₁^*(f₂_*(g))` across the
  -- structural isomorphism by naturality, and conclude by counit naturality.
  rw [show ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        ((F.map (f i₁).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map g)) =
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        (((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map g)) from rfl,
    ← Cat.Hom.comp_map,
    ((F.comp Adj.forget₁).isoMapOfCommSq
      (pbCommSq sq i₁ i₂)).hom.toNatTrans.naturality_assoc
      ((F.map (f i₂).op.toLoc).r.toFunctor.map g),
    Cat.Hom.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact Adj.counit_naturality _ _

/- `respectTransparency false`: same root cause as `forwardHom_backwardHom`. -/
set_option backward.isDefEq.respectTransparency false in
variable {F sq} in
/-- Composing with the unit of the `f i₂`-adjunction under `(f i₁)^*` and
applying the forward comparison yields the structural isomorphism of the
pullback square: the counit inside `forwardHom` cancels the unit via the left
triangle identity. -/
@[reassoc]
lemma forwardHom_comp_unit (i₁ i₂ : ι)
    {M₁ : (F.obj (.mk (op (X i₁)))).obj} {N : (F.obj (.mk (op S))).obj}
    (φ : M₁ ⟶ (F.map (f i₁).op.toLoc).l.toFunctor.obj N) :
    forwardHom i₁ i₂ (φ ≫ (F.map (f i₁).op.toLoc).l.toFunctor.map
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app N)) =
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map φ ≫
        ((F.comp Adj.forget₁).isoMapOfCommSq
          (pbCommSq sq i₁ i₂)).hom.toNatTrans.app N := by
  dsimp only [forwardHom]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  -- Bridge the `(F.map _).l` spelling to `(F.comp Adj.forget₁).map`, fold the
  -- separated functors into the composite, move the unit across the
  -- structural isomorphism by naturality, and collapse `l₂(η₂) ≫ ε₂(l₂)` via
  -- the left triangle identity.
  rw [show ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        ((F.map (f i₁).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app N)) =
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        (((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app N)) from rfl,
    ← Cat.Hom.comp_map,
    -- `.app` arguments are term positions: bridge the nested `r₂(l₂(—))`
    -- spelling to the composite `(l₂ ≫ r₂)(—)` spelling that the unit's
    -- naturality produces.
    show ((F.comp Adj.forget₁).isoMapOfCommSq
        (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
          ((F.map (f i₂).op.toLoc).r.toFunctor.obj
            ((F.map (f i₂).op.toLoc).l.toFunctor.obj N)) =
      ((F.comp Adj.forget₁).isoMapOfCommSq
        (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
          (((F.map (f i₂).op.toLoc).l ≫ (F.map (f i₂).op.toLoc).r).toFunctor.obj N)
      from rfl,
    ((F.comp Adj.forget₁).isoMapOfCommSq
      (pbCommSq sq i₁ i₂)).hom.toNatTrans.naturality_assoc
      ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app N),
    Cat.Hom.comp_map, ← Functor.map_comp,
    show ((F.comp Adj.forget₁).map (f i₂).op.toLoc).toFunctor.map
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app N) =
      (F.map (f i₂).op.toLoc).l.toFunctor.map
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app N) from rfl,
    Adj.left_triangle_components (F.map (f i₂).op.toLoc) N,
    -- A bare `Functor.map_id` here has an ill-typed motive; the explicitly
    -- spelled equation keeps the abstraction well-typed.
    show ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        (𝟙 ((F.map (f i₂).op.toLoc).l.toFunctor.obj N)) =
      𝟙 (((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.obj
        ((F.map (f i₂).op.toLoc).l.toFunctor.obj N)) from Functor.map_id _ _]
  -- The leftover `𝟙^*`-spelled application argument is rfl-defeq to `N`.
  exact (Category.comp_id _).trans rfl

/- `respectTransparency false`: same root cause as `forwardHom_backwardHom`. -/
set_option backward.isDefEq.respectTransparency false in
variable {F sq} in
/-- Round trip `ζ ∘ ξ = id`: the backward comparison applied to the forward
comparison of a coalgebra-shaped morphism `φ` gives back `φ`. -/
lemma backwardHom_forwardHom (i₁ i₂ : ι)
    {M₁ : (F.obj (.mk (op (X i₁)))).obj} {M₂ : (F.obj (.mk (op (X i₂)))).obj}
    (φ : M₁ ⟶ (F.map (f i₁).op.toLoc).l.toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂))
    [hBC : IsIso (baseChangeApp F sq i₁ i₂ M₂)] :
    backwardHom i₁ i₂ (forwardHom (F := F) (sq := sq) i₁ i₂ φ) = φ := by
  dsimp only [forwardHom, backwardHom]
  rw [show ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map φ =
      (F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.map φ from rfl,
    Functor.map_comp, Category.assoc, Adj.unit_naturality_assoc, Category.assoc,
    -- The residue after pulling `φ` out is `baseChangeApp` by definition.
    show (F.map (sq i₁ i₂).p₁.op.toLoc).adj.unit.toNatTrans.app
        ((F.map (f i₁).op.toLoc).l.toFunctor.obj
          ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂)) ≫
      (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
            ((F.map (f i₂).op.toLoc).r.toFunctor.obj M₂) ≫
          ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
            ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app M₂)) ≫
      inv (baseChangeApp F sq i₁ i₂ M₂) =
    baseChangeApp F sq i₁ i₂ M₂ ≫ inv (baseChangeApp F sq i₁ i₂ M₂) from by
      rw [← Category.assoc]; rfl,
    IsIso.hom_inv_id]
  exact Category.comp_id _

end BaseChange

end Pseudofunctor

end CategoryTheory
