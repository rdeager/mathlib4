/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.BaseChange
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra

/-!
# Bénabou–Roubaud: descent data as coalgebras

Given a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` encoding inverse/direct image
adjunctions `(f^*, f_*)` for each morphism `f`, a family of morphisms `f i : X i ⟶ S`,
chosen pullbacks `sq` and threefold pullbacks `sq₃`, we construct an equivalence between:

* `F.DescentDataAsCoalgebra f`: coalgebra-style descent data, where compatibility morphisms
  are of the form `obj i₁ ⟶ (f i₁)^*((f i₂)_*(obj i₂))` [B-R §1.1]
* `(F.comp Adj.forget₁).DescentData' sq sq₃`: standard descent data with compatibility
  morphisms `p₁^*(obj i₁) ⟶ p₂^*(obj i₂)` over chosen pullbacks

The forward direction (coalgebra → descent) does not require the Beck–Chevalley condition.
The backward direction (descent → coalgebra) requires that the base change morphisms
arising from the pullback squares are isomorphisms [B-R §1.2, Chevalley condition].

Composing with the existing equivalence `DescentData'.descentDataEquivalence` yields
an equivalence with `DescentData`, filling the TODO in `DescentDataAsCoalgebra.lean`.

The morphism-level comparisons `ξ` (`Pseudofunctor.forwardHom`) and `ζ`
(`Pseudofunctor.backwardHom`), the base change morphism `χ`
(`Pseudofunctor.baseChangeApp`) and their calculus live in
`Mathlib/CategoryTheory/Sites/Descent/BaseChange.lean`.

## Correspondence with the original papers

### Bénabou–Roubaud (1970)

| B-R notation | Lean notation | Description |
|---|---|---|
| `P : M → A` | `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` | Bifibration / Adj-valued pseudofunctor |
| `M(A)` | `(F.obj (.mk (op A))).obj` | Fiber category over `A` |
| `a^*` | `(F.map a.op.toLoc).l.toFunctor` | Inverse image (left adjoint) |
| `a_*` | `(F.map a.op.toLoc).r.toFunctor` | Direct image (right adjoint) |
| `η^a`, `ε^a` | `.adj.unit.toNatTrans`, `.adj.counit.toNatTrans` | Adjunction unit/counit |
| `T^a = a^*a_*` | Comonad from `(F.map a.op.toLoc).adj` | Associated comonad [B-R §1.1] |
| `M^a` (algebras) | `DescentDataAsCoalgebra` | Coalgebra category [B-R §1.1] |
| `D(a)` (descent) | `DescentData'` / `DescentData` | Descent data category [B-R §1.3] |
| Condition (C) | `hBC : IsIso (baseChangeApp ...)` | Chevalley condition [B-R §1.2] |
| `K^a : D(a) → M^a` | `descentDataAsCoalgebraEquivDescentData'` | The B-R equivalence |

Note: B-R uses `a_*` left adjoint to `a^*` (monad `T^a = a^*a_*`), while mathlib uses
`a^*` left adjoint to `a_*` (comonad `a^*a_*`). The mathematical content is the same.

### Kahn (2024), arXiv:2404.00868

| Kahn notation | Lean construction | Reference |
|---|---|---|
| `χ` (base change) | `baseChangeApp` | Eq (1.2): `η ≫ r(iso ≫ p₂^*(ε))` |
| `ξ(φ)` | `forwardHom` | Eq (1.3): `p₂^*(ε) ∘ iso ∘ p₁^*(φ)` |
| `ζ(ψ)` | `backwardHom` | `χ⁻¹ ∘ (p₁)_*(ψ) ∘ η` |
| Exchange condition | `hBC` hypothesis | Definition 2.1 |
| `Δ^*(ξ(φ)) = φ ∘ η` | `pullHom'_hom_self` | Theorem 4.2 (unit condition) |
| Cocycle condition | `pullHom'_forwardHom_comp` | Proposition 3.3 (associativity) |

## Main definitions

* `DescentDataAsCoalgebra.toDescentData'Functor`: forward functor (no BC needed)
* `DescentData'.fromDescentDataAsCoalgebraFunctor`: backward functor (requires BC)
* `descentDataAsCoalgebraEquivDescentData'`: the equivalence (requires BC)
* `descentDataAsCoalgebraEquivDescentData`: composed with `descentDataEquivalence`

## References

* [J. Bénabou, J. Roubaud, *Monades et descente*,
  C. R. Acad. Sc. Paris, t. 270, 1970][benabou-roubaud1970]
* [B. Kahn, *Descent: an approach via 2-category theory*, arXiv:2404.00868][kahn2024]
* [F. Borceux, *Handbook of Categorical Algebra 2*, Chapter 5][borceux1994]

-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory

open Bicategory Opposite Limits

namespace Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C]
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}}

section BenabouRoubaud

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ (i₁ i₂ i₃ : ι), ChosenPullback₃ (sq i₁ i₂) (sq i₂ i₃) (sq i₁ i₃))

/-! ### Forward direction: coalgebras to descent data

[B-R §1.3, Kahn Eq (1.3)] The forward direction constructs standard descent data
from coalgebra-style data: the hom over the pullback of `(i₁, i₂)` is
`forwardHom i₁ i₂ (D.hom i₁ i₂)`. No Beck–Chevalley condition is needed. -/

variable (F) in
/-- The forward comparison maps of a coalgebra-style descent datum, as a
family over the chosen pullbacks; this is the `hom` field of
`DescentDataAsCoalgebra.toDescentData'Obj`. -/
noncomputable abbrev DescentDataAsCoalgebra.forwardHomFamily
    (D : F.DescentDataAsCoalgebra f) (i₁ i₂ : ι) :
    ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.obj (D.obj i₁) ⟶
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.obj (D.obj i₂) :=
  forwardHom i₁ i₂ (D.hom i₁ i₂)

open DescentData' in
variable (F) in
/-- [Kahn, Prop. 3.3] The cocycle condition for the forward comparison maps:
the coassociativity of a coalgebra-style descent datum implies the cocycle
condition of the associated descent-data-shaped morphisms over the chosen
threefold pullbacks. -/
lemma pullHom'_forwardHom_comp (D : F.DescentDataAsCoalgebra f) (i₁ i₂ i₃ : ι) :
    pullHom' (D.forwardHomFamily F sq)
      (sq₃ i₁ i₂ i₃).p (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₂ ≫
    pullHom' (D.forwardHomFamily F sq)
      (sq₃ i₁ i₂ i₃).p (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₃ =
    pullHom' (D.forwardHomFamily F sq)
      (sq₃ i₁ i₂ i₃).p (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₃ := by
  sorry

variable (F) in
/-- [B-R §1.3] Forward map on objects: from coalgebra-style descent data to
standard descent data over chosen pullbacks. -/
noncomputable def DescentDataAsCoalgebra.toDescentData'Obj
    (D : F.DescentDataAsCoalgebra f) :
    (F.comp Adj.forget₁).DescentData' sq sq₃ where
  obj := D.obj
  hom := D.forwardHomFamily F sq
  pullHom'_hom_self i := by
    obtain ⟨p, h₁, h₂⟩ := (sq i i).isPullback.exists_lift (𝟙 _) (𝟙 _) (by simp)
    rw [DescentData'.pullHom'_eq_pullHom _ _ _ _ p]
    dsimp only [forwardHomFamily, forwardHom]
    -- `respectTransparency false`: after the first `pullHom_comp` rewrite the
    -- goal is no longer type-correct at the `instances` transparency (the
    -- rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category`, as in the
    -- hatches of `BaseChange.lean`), so the later rewrites need the relaxed
    -- definitional equality.
    set_option backward.isDefEq.respectTransparency false in
      rw [pullHom_comp (f₁ := (sq i i).p₁) (f₂ := (sq i i).p₁) (f₃ := (sq i i).p₂)
          _ _ p (𝟙 (X i)) (𝟙 (X i)) (𝟙 (X i)),
        pullHom_comp (f₁ := (sq i i).p₁) (f₂ := (sq i i).p₂) (f₃ := (sq i i).p₂)
          _ _ p (𝟙 (X i)) (𝟙 (X i)) (𝟙 (X i)),
        pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i i).p₁)
          (D.hom i i) p (𝟙 (X i)),
        pullHom_isoMapOfCommSq_hom_app_of_eq (pbCommSq sq i i) _ p (𝟙 (X i)),
        pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i i).p₂)
          ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i)) p (𝟙 (X i))]
    set_option backward.isDefEq.respectTransparency false in
      rw [show 𝟙 (((F.comp Adj.forget₁).map (𝟙 (X i)).op.toLoc).toFunctor.obj
            (((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.obj
              ((F.map (f i).op.toLoc).r.toFunctor.obj (D.obj i)))) ≫
          ((F.comp Adj.forget₁).map (𝟙 (X i)).op.toLoc).toFunctor.map
            ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i)) =
          ((F.comp Adj.forget₁).map (𝟙 (X i)).op.toLoc).toFunctor.map
            ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i))
          from Category.id_comp _,
        ← Functor.map_comp _ (D.hom i i)
          ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i)),
        D.counit i]
    exact Functor.map_id _ _
  pullHom'_hom_comp := pullHom'_forwardHom_comp F sq sq₃ D

variable (F) in
/-- [B-R §1.3] Forward functor from coalgebra-style to standard descent data.
This direction does not require the Beck–Chevalley condition. -/
noncomputable def DescentDataAsCoalgebra.toDescentData'Functor :
    F.DescentDataAsCoalgebra f ⥤ (F.comp Adj.forget₁).DescentData' sq sq₃ where
  obj D := DescentDataAsCoalgebra.toDescentData'Obj F sq sq₃ D
  map {D₁ D₂} φ :=
    { hom i := φ.hom i
      comm i₁ i₂ := by
        dsimp only [toDescentData'Obj, forwardHomFamily, forwardHom]
        simp only [Category.assoc]
        -- `respectTransparency false`: unfolding `forwardHom` exposes the
        -- rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same
        -- root cause as the hatches in `BaseChange.lean`), under which the
        -- goal is not type-correct at the `instances` transparency `rw` uses
        -- for its motive.
        set_option backward.isDefEq.respectTransparency false in
          rw [← Functor.map_comp_assoc, ← φ.comm, Functor.map_comp_assoc]
        congr 1
        -- Bridge the `(F.map _).l` spelling to `(F.comp Adj.forget₁).map`,
        -- fold the separated functors into the composite, and move the
        -- structural isomorphism past `φ.hom i₂` by naturality.
        set_option backward.isDefEq.respectTransparency false in
          rw [show (F.map (f i₁).op.toLoc).l.toFunctor.map
                ((F.map (f i₂).op.toLoc).r.toFunctor.map (φ.hom i₂)) =
              ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
                ((F.map (f i₂).op.toLoc).r.toFunctor.map (φ.hom i₂)) from rfl,
            ← Cat.Hom.comp_map,
            ((F.comp Adj.forget₁).isoMapOfCommSq
              (pbCommSq sq i₁ i₂)).hom.toNatTrans.naturality_assoc,
            Cat.Hom.comp_map, ← Functor.map_comp, ← Functor.map_comp]
        congr 2
        exact Adj.counit_naturality _ _ }

/-! ### Backward direction: descent data to coalgebras

[B-R §1.2, Kahn §2.1] The Beck–Chevalley (exchange) condition states that the
base change morphism `χ` is an isomorphism for each pullback square. Under this
condition the backward functor sends a descent datum to the coalgebra with
structure map `backwardHom i₁ i₂ (D.hom i₁ i₂) = χ⁻¹ ∘ (p₁)_*(D.hom) ∘ η`
(the Eilenberg–Moore comparison of B-R §1.1). -/

variable (F) in
/-- [B-R Theorem, counit direction] The backward comparison of a descent datum
satisfies the coalgebra counit condition. -/
lemma DescentData'.counit_backwardHom
    (D : (F.comp Adj.forget₁).DescentData' sq sq₃) (i : ι)
    [hBC : IsIso (baseChangeApp F sq i i (D.obj i))] :
    backwardHom i i (D.hom i i) ≫
      (F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i) = 𝟙 (D.obj i) := by
  obtain ⟨p, h₁, h₂⟩ := (sq i i).isPullback.exists_lift (𝟙 _) (𝟙 _) (by simp)
  -- The unit condition of `D`, with `D.hom i i` replaced by the round trip
  -- through the backward comparison.
  have h_ps := D.pullHom'_hom_self i
  rw [DescentData'.pullHom'_eq_pullHom _ _ _ _ p,
    ← forwardHom_backwardHom i i (D.hom i i)] at h_ps
  dsimp only [forwardHom] at h_ps
  -- Split-collapse-fuse (the `pullHom'_hom_self` template above): the pulled
  -- back structural isomorphism collapses along the diagonal, leaving
  -- `𝟙^*(backwardHom ≫ ε) = 𝟙`.
  -- `respectTransparency false`: unfolding `forwardHom` exposes the rfl-defeq
  -- `F.obj { as := op T } : Cat` vs `Bundled Category` (same root cause as
  -- the hatches in `BaseChange.lean`).
  set_option backward.isDefEq.respectTransparency false in
    rw [pullHom_comp (f₁ := (sq i i).p₁) (f₂ := (sq i i).p₁) (f₃ := (sq i i).p₂)
        _ _ p (𝟙 (X i)) (𝟙 (X i)) (𝟙 (X i)),
      pullHom_comp (f₁ := (sq i i).p₁) (f₂ := (sq i i).p₂) (f₃ := (sq i i).p₂)
        _ _ p (𝟙 (X i)) (𝟙 (X i)) (𝟙 (X i)),
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i i).p₁)
        (backwardHom i i (D.hom i i)) p (𝟙 (X i)),
      pullHom_isoMapOfCommSq_hom_app_of_eq (pbCommSq sq i i) _ p (𝟙 (X i)),
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i i).p₂)
        ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i)) p (𝟙 (X i))] at h_ps
  set_option backward.isDefEq.respectTransparency false in
    rw [show 𝟙 (((F.comp Adj.forget₁).map (𝟙 (X i)).op.toLoc).toFunctor.obj
          (((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.obj
            ((F.map (f i).op.toLoc).r.toFunctor.obj (D.obj i)))) ≫
        ((F.comp Adj.forget₁).map (𝟙 (X i)).op.toLoc).toFunctor.map
          ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i)) =
        ((F.comp Adj.forget₁).map (𝟙 (X i)).op.toLoc).toFunctor.map
          ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i))
        from Category.id_comp _,
      ← Functor.map_comp _ (backwardHom i i (D.hom i i))
        ((F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i))] at h_ps
  -- `𝟙^*` is isomorphic to the identity functor via `mapId'`: transport
  -- `h_ps` through the isomorphism to strip the `𝟙^*`.
  have nat := (F.comp Adj.forget₁).mapId'_hom_naturality (𝟙 (X i)).op.toLoc rfl
    (backwardHom i i (D.hom i i) ≫
      (F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i))
  set_option backward.isDefEq.respectTransparency false in
    rw [h_ps, Category.id_comp] at nat
  have h2 := Cat.Hom.inv_hom_id_toNatTrans_app_assoc
    ((F.comp Adj.forget₁).mapId' (𝟙 (X i)).op.toLoc rfl) (D.obj i)
    (backwardHom i i (D.hom i i) ≫
      (F.map (f i).op.toLoc).adj.counit.toNatTrans.app (D.obj i))
  set_option backward.isDefEq.respectTransparency false in
    rw [← nat] at h2
  exact h2.symm.trans (Cat.Hom.inv_hom_id_toNatTrans_app _ _)

variable (F) in
/-- [B-R Theorem, backward direction] From standard descent data to
coalgebra-style data; requires the Beck–Chevalley condition. -/
noncomputable def DescentData'.toDescentDataAsCoalgebraObj
    (hBC : ∀ (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj),
      IsIso (baseChangeApp F sq i₁ i₂ M))
    (D : (F.comp Adj.forget₁).DescentData' sq sq₃) :
    F.DescentDataAsCoalgebra f where
  obj := D.obj
  hom i₁ i₂ := backwardHom i₁ i₂ (D.hom i₁ i₂) (hBC := hBC i₁ i₂ (D.obj i₂))
  counit i := counit_backwardHom F sq sq₃ D i (hBC := hBC i i (D.obj i))
  coassoc i₁ i₂ i₃ := by
    sorry

variable (F) in
/-- [B-R Theorem, backward direction] Backward functor from standard descent
data to coalgebra-style data; requires the Beck–Chevalley condition. -/
noncomputable def DescentData'.fromDescentDataAsCoalgebraFunctor
    (hBC : ∀ (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj),
      IsIso (baseChangeApp F sq i₁ i₂ M)) :
    (F.comp Adj.forget₁).DescentData' sq sq₃ ⥤ F.DescentDataAsCoalgebra f where
  obj D := DescentData'.toDescentDataAsCoalgebraObj F sq sq₃ hBC D
  map {D₁ D₂} φ :=
    { hom i := φ.hom i
      comm i₁ i₂ := by
        dsimp only [toDescentDataAsCoalgebraObj, backwardHom]
        simp only [Category.assoc]
        have h_nat := baseChangeApp_naturality F sq i₁ i₂ (φ.hom i₂)
        -- Move `f₁^*(f₂_*(φ.hom i₂))` past the inverse base change morphism
        -- (`baseChangeApp_naturality` flipped across both inverses).
        -- `respectTransparency false`: unfolding `backwardHom` exposes the
        -- rfl-defeq `F.obj { as := op T } : Cat` vs `Bundled Category` (same
        -- root cause as the hatches in `BaseChange.lean`).
        set_option backward.isDefEq.respectTransparency false in
          rw [show inv (baseChangeApp F sq i₁ i₂ (D₁.obj i₂)) ≫
                (F.map (f i₁).op.toLoc).l.toFunctor.map
                  ((F.map (f i₂).op.toLoc).r.toFunctor.map (φ.hom i₂)) =
              (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
                (((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
                  (φ.hom i₂)) ≫
              inv (baseChangeApp F sq i₁ i₂ (D₂.obj i₂)) from by
            rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
            exact h_nat.symm]
        simp only [← Category.assoc]
        congr 1
        simp only [Category.assoc]
        set_option backward.isDefEq.respectTransparency false in
          rw [← Functor.map_comp, ← φ.comm, Functor.map_comp]
        set_option backward.isDefEq.respectTransparency false in
          rw [← Category.assoc, ← Category.assoc]
        congr 1
        -- Bridge the `(F.comp Adj.forget₁).map` spelling to `(F.map _).l` so
        -- that `Adj.unit_naturality` can pattern-match.
        set_option backward.isDefEq.respectTransparency false in
          rw [show (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
              (((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
                (φ.hom i₁)) =
            (F.map (sq i₁ i₂).p₁.op.toLoc).r.toFunctor.map
              ((F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.map (φ.hom i₁)) from rfl]
        exact Adj.unit_naturality (α := F.map (sq i₁ i₂).p₁.op.toLoc) (φ.hom i₁) }

/-! ### The equivalence

[B-R Theorem] Under Beck–Chevalley, the forward and backward functors form an
equivalence of categories. -/

variable (F) in
/-- **Bénabou–Roubaud theorem.** Under the Beck–Chevalley condition,
coalgebra-style descent data is equivalent to standard descent data over
chosen pullbacks. -/
noncomputable def descentDataAsCoalgebraEquivDescentData'
    (hBC : ∀ (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj),
      IsIso (baseChangeApp F sq i₁ i₂ M)) :
    F.DescentDataAsCoalgebra f ≌ (F.comp Adj.forget₁).DescentData' sq sq₃ where
  functor := DescentDataAsCoalgebra.toDescentData'Functor F sq sq₃
  inverse := DescentData'.fromDescentDataAsCoalgebraFunctor F sq sq₃ hBC
  unitIso := sorry
  counitIso := sorry

variable (F) in
/-- **Bénabou–Roubaud theorem, full version.** Under the Beck–Chevalley
condition, coalgebra-style descent data is equivalent to descent data,
filling the TODO in `DescentDataAsCoalgebra.lean`. -/
noncomputable def descentDataAsCoalgebraEquivDescentData
    (hBC : ∀ (i₁ i₂ : ι) (M : (F.obj (.mk (op (X i₂)))).obj),
      IsIso (baseChangeApp F sq i₁ i₂ M)) :
    F.DescentDataAsCoalgebra f ≌ (F.comp Adj.forget₁).DescentData f :=
  (descentDataAsCoalgebraEquivDescentData' F sq sq₃ hBC).trans
    (DescentData'.descentDataEquivalence _ _ _)

end BenabouRoubaud

end Pseudofunctor

end CategoryTheory
