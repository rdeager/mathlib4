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
The backward direction (descent → coalgebra) requires that the base change morphisms are
isomorphisms [B-R §1.2, Chevalley condition]: at the morphism level for the squares of the
chosen family (the `[IsIso (baseChangeApp ...)]` binders), and, for the coassociativity of
the comparison, also for the derived squares of the threefold pullbacks — whence the
functor-level statements assume the global condition `Pseudofunctor.Chevalley`.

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
| Condition (C) | `Pseudofunctor.Chevalley` | Chevalley condition [B-R §1.2] |
| `K^a : D(a) → M^a` | `descentDataAsCoalgebraEquivDescentData'` | The B-R equivalence |

Note: B-R uses `a_*` left adjoint to `a^*` (monad `T^a = a^*a_*`), while mathlib uses
`a^*` left adjoint to `a_*` (comonad `a^*a_*`). The mathematical content is the same.

### Kahn (2024), arXiv:2404.00868

| Kahn notation | Lean construction | Reference |
|---|---|---|
| `χ` (base change) | `baseChangeApp` | Eq (1.2): `η ≫ r(iso ≫ p₂^*(ε))` |
| `ξ(φ)` | `forwardHom` | Eq (1.3): `p₂^*(ε) ∘ iso ∘ p₁^*(φ)` |
| `ζ(ψ)` | `backwardHom` | `χ⁻¹ ∘ (p₁)_*(ψ) ∘ η` |
| Exchange condition | `Pseudofunctor.Chevalley` | Definition 2.1 |
| `Δ^*(ξ(φ)) = φ ∘ η` | `pullHom'_hom_self` | Theorem 4.2 (unit condition) |
| Cocycle condition | `pullHom'_forwardHom_comp` | Proposition 3.3 (associativity) |

## Main definitions

* `DescentDataAsCoalgebra.toDescentData'Functor`: forward functor (no BC needed)
* `DescentData'.fromDescentDataAsCoalgebraFunctor`: backward functor (requires `F.Chevalley`)
* `descentDataAsCoalgebraEquivDescentData'`: the equivalence (requires `F.Chevalley`)
* `descentDataAsCoalgebraEquivDescentData`: composed with `descentDataEquivalence`

## Implementation notes

All `set_option backward.isDefEq.respectTransparency false in` escape
hatches in this file share a single root cause: unfolding `forwardHom` /
`backwardHom` (or cleaning up over the fiber categories) exposes the
rfl-defeq spellings `F.obj { as := op T } : Cat` vs `Bundled Category`,
under which the goal is not type-correct at the `instances` transparency
that `rw` uses for its motive (and `simp only` for its congruence lemmas).
This is the same root cause as the hatches in `BaseChange.lean` (first
analyzed at `pullHom_isoMapOfCommSq_hom_app`). Each hatch is scoped to the
single step that needs it; the site comments name only the local trigger.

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
  -- The three face squares of the threefold pullback (`CommSq` is a `Prop`,
  -- so these can be built from the projection identities).
  have face₁₂ : CommSq (f i₁).op.toLoc (f i₂).op.toLoc
      (sq₃ i₁ i₂ i₃).p₁.op.toLoc (sq₃ i₁ i₂ i₃).p₂.op.toLoc :=
    (CommSq.mk ((sq₃ i₁ i₂ i₃).w₁.trans (sq₃ i₁ i₂ i₃).w₂.symm)).op.flip.toLoc
  have face₂₃ : CommSq (f i₂).op.toLoc (f i₃).op.toLoc
      (sq₃ i₁ i₂ i₃).p₂.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc :=
    (CommSq.mk ((sq₃ i₁ i₂ i₃).w₂.trans (sq₃ i₁ i₂ i₃).w₃.symm)).op.flip.toLoc
  have face₁₃ : CommSq (f i₁).op.toLoc (f i₃).op.toLoc
      (sq₃ i₁ i₂ i₃).p₁.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc :=
    (CommSq.mk ((sq₃ i₁ i₂ i₃).w₁.trans (sq₃ i₁ i₂ i₃).w₃.symm)).op.flip.toLoc
  -- Reduce the three `pullHom'`s to `pullHom`s along the three projections
  -- to the chosen twofold pullbacks.
  rw [pullHom'₁₂_eq_pullHom_of_chosenPullback₃,
    pullHom'₂₃_eq_pullHom_of_chosenPullback₃,
    pullHom'₁₃_eq_pullHom_of_chosenPullback₃]
  dsimp only [DescentDataAsCoalgebra.forwardHomFamily, forwardHom]
  -- Split each pulled-back `forwardHom` into its three factors and collapse
  -- them: `pullHom_map` for the outer `p₁^*`/`p₂^*` factors, the workhorse
  -- `pullHom_isoMapOfCommSq_hom_app` for the middle structural isomorphism.
  -- Hatch (see Implementation notes): unfolding `forwardHom`.
  set_option backward.isDefEq.respectTransparency false in
    rw [pullHom_comp (f₁ := (sq i₁ i₂).p₁) (f₂ := (sq i₁ i₂).p₁)
        (f₃ := (sq i₁ i₂).p₂) _ _ (sq₃ i₁ i₂ i₃).p₁₂
        (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₂,
      pullHom_comp (f₁ := (sq i₁ i₂).p₁) (f₂ := (sq i₁ i₂).p₂)
        (f₃ := (sq i₁ i₂).p₂) _ _ (sq₃ i₁ i₂ i₃).p₁₂
        (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₂,
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i₁ i₂).p₁)
        (D.hom i₁ i₂) (sq₃ i₁ i₂ i₃).p₁₂ (sq₃ i₁ i₂ i₃).p₁,
      pullHom_isoMapOfCommSq_hom_app (pbCommSq sq i₁ i₂) _
        (sq₃ i₁ i₂ i₃).p₁₂ (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₂ face₁₂,
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i₁ i₂).p₂)
        ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app (D.obj i₂))
        (sq₃ i₁ i₂ i₃).p₁₂ (sq₃ i₁ i₂ i₃).p₂,
      pullHom_comp (f₁ := (sq i₂ i₃).p₁) (f₂ := (sq i₂ i₃).p₁)
        (f₃ := (sq i₂ i₃).p₂) _ _ (sq₃ i₁ i₂ i₃).p₂₃
        (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₃,
      pullHom_comp (f₁ := (sq i₂ i₃).p₁) (f₂ := (sq i₂ i₃).p₂)
        (f₃ := (sq i₂ i₃).p₂) _ _ (sq₃ i₁ i₂ i₃).p₂₃
        (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₃ (sq₃ i₁ i₂ i₃).p₃,
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i₂ i₃).p₁)
        (D.hom i₂ i₃) (sq₃ i₁ i₂ i₃).p₂₃ (sq₃ i₁ i₂ i₃).p₂,
      pullHom_isoMapOfCommSq_hom_app (pbCommSq sq i₂ i₃) _
        (sq₃ i₁ i₂ i₃).p₂₃ (sq₃ i₁ i₂ i₃).p₂ (sq₃ i₁ i₂ i₃).p₃ face₂₃,
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i₂ i₃).p₂)
        ((F.map (f i₃).op.toLoc).adj.counit.toNatTrans.app (D.obj i₃))
        (sq₃ i₁ i₂ i₃).p₂₃ (sq₃ i₁ i₂ i₃).p₃,
      pullHom_comp (f₁ := (sq i₁ i₃).p₁) (f₂ := (sq i₁ i₃).p₁)
        (f₃ := (sq i₁ i₃).p₂) _ _ (sq₃ i₁ i₂ i₃).p₁₃
        (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₃,
      pullHom_comp (f₁ := (sq i₁ i₃).p₁) (f₂ := (sq i₁ i₃).p₂)
        (f₃ := (sq i₁ i₃).p₂) _ _ (sq₃ i₁ i₂ i₃).p₁₃
        (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₃ (sq₃ i₁ i₂ i₃).p₃,
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i₁ i₃).p₁)
        (D.hom i₁ i₃) (sq₃ i₁ i₂ i₃).p₁₃ (sq₃ i₁ i₂ i₃).p₁,
      pullHom_isoMapOfCommSq_hom_app (pbCommSq sq i₁ i₃) _
        (sq₃ i₁ i₂ i₃).p₁₃ (sq₃ i₁ i₂ i₃).p₁ (sq₃ i₁ i₂ i₃).p₃ face₁₃,
      pullHom_map (F := F.comp Adj.forget₁) (f₁ := (sq i₁ i₃).p₂)
        ((F.map (f i₃).op.toLoc).adj.counit.toNatTrans.app (D.obj i₃))
        (sq₃ i₁ i₂ i₃).p₁₃ (sq₃ i₁ i₂ i₃).p₃]
  simp only [Category.assoc]
  -- `ε₂` meets `D.hom i₂ i₃` under `q₂^*`: fuse, apply counit naturality,
  -- and split again.
  set_option backward.isDefEq.respectTransparency false in
    rw [← Functor.map_comp_assoc
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor
        ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app (D.obj i₂))
        (D.hom i₂ i₃),
      ← Adj.counit_naturality (F.map (f i₂).op.toLoc) (D.hom i₂ i₃),
      Functor.map_comp]
  simp only [Category.assoc]
  -- Move `q₂^*(f₂^*(f₂_*(D.hom i₂ i₃)))` left through the structural
  -- isomorphism (naturality of `isoMapOfCommSq face₁₂` at `f₂_*`-level),
  -- fuse with `q₁^*(D.hom i₁ i₂)`, and apply the coassociativity of `D`.
  set_option backward.isDefEq.respectTransparency false in
    rw [show ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).l.toFunctor.map
            ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃))) =
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor.map
          (((F.comp Adj.forget₁).map (f i₂).op.toLoc).toFunctor.map
            ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃))) from rfl,
      ← Cat.Hom.comp_map ((F.comp Adj.forget₁).map (f i₂).op.toLoc)
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc)
        ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃)),
      ← ((F.comp Adj.forget₁).isoMapOfCommSq face₁₂).hom.toNatTrans.naturality_assoc
        ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃)),
      Cat.Hom.comp_map ((F.comp Adj.forget₁).map (f i₁).op.toLoc)
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁.op.toLoc)
        ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃)),
      ← Functor.map_comp_assoc
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁.op.toLoc).toFunctor
        (D.hom i₁ i₂)
        (((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃))),
      show ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃)) =
        (F.map (f i₁).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃)) from rfl,
      D.coassoc i₁ i₂ i₃]
  -- Split off `q₁^*(D.hom i₁ i₃)` and move `q₁^*(f₁^*(η₂))` right through
  -- the structural isomorphism (naturality of `isoMapOfCommSq face₁₂` at
  -- the unit).
  set_option backward.isDefEq.respectTransparency false in
    rw [Functor.map_comp
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁.op.toLoc).toFunctor
        (D.hom i₁ i₃)
        ((F.map (f i₁).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))),
      Category.assoc,
      show ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁.op.toLoc).toFunctor.map
          ((F.map (f i₁).op.toLoc).l.toFunctor.map
            ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
              ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))) =
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁.op.toLoc).toFunctor.map
          (((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
            ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
              ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))) from rfl,
      ← Cat.Hom.comp_map ((F.comp Adj.forget₁).map (f i₁).op.toLoc)
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁.op.toLoc)
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
          ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))),
      -- `.app` arguments are term positions: bridge the nested `r₂(l₂(—))`
      -- spelling to the composite `(l₂ ≫ r₂)(—)` spelling that the unit's
      -- naturality produces.
      show ((F.comp Adj.forget₁).isoMapOfCommSq face₁₂).hom.toNatTrans.app
          ((F.map (f i₂).op.toLoc).r.toFunctor.obj
            ((F.map (f i₂).op.toLoc).l.toFunctor.obj
              ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))) =
        ((F.comp Adj.forget₁).isoMapOfCommSq face₁₂).hom.toNatTrans.app
          (((F.map (f i₂).op.toLoc).l ≫ (F.map (f i₂).op.toLoc).r).toFunctor.obj
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))) from rfl,
      ((F.comp Adj.forget₁).isoMapOfCommSq face₁₂).hom.toNatTrans.naturality_assoc
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
          ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))),
      Cat.Hom.comp_map ((F.comp Adj.forget₁).map (f i₂).op.toLoc)
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc)
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
          ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))]
  -- `q₂^*(f₂^*(η₂)) ≫ q₂^*(ε₂)` collapses by the triangle identity; the
  -- leftover identities disappear and the two structural isomorphisms glue
  -- to the one of the outer face (`isoMapOfCommSq_trans`).
  have htrans : ((F.comp Adj.forget₁).isoMapOfCommSq face₁₂).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) ≫
      ((F.comp Adj.forget₁).isoMapOfCommSq face₂₃).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) =
      ((F.comp Adj.forget₁).isoMapOfCommSq face₁₃).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) := by
    rw [← (F.comp Adj.forget₁).isoMapOfCommSq_trans face₁₂ face₂₃ face₁₃]
    simp only [Iso.trans_hom, Cat.Hom₂.comp_app]
  -- The same gluing, restated with the first application argument in the
  -- identity-`Cat`-hom spelling that the unit's naturality leaves in the
  -- goal (defeq coercion; a `rfl`-rewrite would make the motive ill-typed).
  have htrans' : ((F.comp Adj.forget₁).isoMapOfCommSq face₁₂).hom.toNatTrans.app
        ((Cat.Hom.toFunctor (𝟙 ((F.obj (.mk (op S))).obj))).obj
          ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))) ≫
      ((F.comp Adj.forget₁).isoMapOfCommSq face₂₃).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) =
      ((F.comp Adj.forget₁).isoMapOfCommSq face₁₃).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) := htrans
  set_option backward.isDefEq.respectTransparency false in
    rw [← Functor.map_comp_assoc
        ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor
        (((F.comp Adj.forget₁).map (f i₂).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))))
        ((F.map (f i₂).op.toLoc).adj.counit.toNatTrans.app
          ((F.map (f i₂).op.toLoc).l.toFunctor.obj
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))),
      show ((F.comp Adj.forget₁).map (f i₂).op.toLoc).toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))) =
        (F.map (f i₂).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))) from rfl,
      Adj.left_triangle_components (F.map (f i₂).op.toLoc)
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)),
      show ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor.map
          (𝟙 ((F.map (f i₂).op.toLoc).l.toFunctor.obj
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))) =
        𝟙 (((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor.obj
          ((F.map (f i₂).op.toLoc).l.toFunctor.obj
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃))))
        from Functor.map_id _ _,
      show 𝟙 (((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂.op.toLoc).toFunctor.obj
            ((F.map (f i₂).op.toLoc).l.toFunctor.obj
              ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))) ≫
          ((F.comp Adj.forget₁).isoMapOfCommSq face₂₃).hom.toNatTrans.app
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) ≫
          ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₃.op.toLoc).toFunctor.map
            ((F.map (f i₃).op.toLoc).adj.counit.toNatTrans.app (D.obj i₃)) =
        ((F.comp Adj.forget₁).isoMapOfCommSq face₂₃).hom.toNatTrans.app
            ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) ≫
          ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₃.op.toLoc).toFunctor.map
            ((F.map (f i₃).op.toLoc).adj.counit.toNatTrans.app (D.obj i₃))
        from Category.id_comp _,
      reassoc_of% htrans']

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
    -- Hatch (see Implementation notes): the first `pullHom_comp` rewrite
    -- leaves the goal in the affected spelling.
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
        -- Hatch (see Implementation notes): unfolding `forwardHom`.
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
base change morphism `χ` is an isomorphism for each pullback square; the
coassociativity of the backward comparison needs it for the derived squares of
the threefold pullbacks as well, which is why the functor-level statements
assume the global Chevalley condition `F.Chevalley`. Under this condition the
backward functor sends a descent datum to the coalgebra with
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
  -- Hatch (see Implementation notes): unfolding `forwardHom`.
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
/-- [Kahn, Prop. 3.3, converse direction] Pullback compatibility of the
backward comparisons: pulled back to the chosen pullback of `(i₁, i₂)`, the
descent morphism `D.hom i₁ i₂` composed with `p₂^*` of the backward comparison
of `D.hom i₂ i₃` agrees with `p₁^*` of the backward comparison of
`D.hom i₁ i₃`, up to the structural isomorphism of the square. Via
`forwardHom_comp_map`, `forwardHom_comp_unit` and the round-trip identities,
this is equivalent to the coassociativity of the backward comparison family
(the `coassoc` field of `toDescentDataAsCoalgebraObj`).

This is the one point of the Bénabou–Roubaud comparison where the
Beck–Chevalley hypothesis for the chosen pullback squares `sq i₁ i₂` alone
does not suffice, matching the fine print of [Kahn, arXiv:2404.00868]: the
converse direction of Prop. 3.3 there uses the injectivity of the map ρ
(Kahn, Eq. (1.9)), which Kahn derives (Hypothesis 3.2) from the *weak
exchange condition* for the derived commutative square (Kahn, Eq. (1.7)) —
`(sq₃ i₁ i₂ i₃).chosenPullback`, which relates the threefold pullback to the
twofold ones and is *not* of the form `sq i j`. This is why the lemma assumes
the global Chevalley condition `F.Chevalley`: the proof post-composes with the
(invertible) base change morphisms of the two derived squares
`(sq₃ i₁ i₂ i₃).chosenPullback` and `(sq₃ i₁ i₂ i₃).chosenPullback₁₃`,
rewrites the structural isomorphism through the exchange identity obtained by
applying the pasting law `baseChangeApp'_paste` to the two decompositions of
the rectangle over `X i₁ ⋯ S ⋯ X i₃`, and reduces to the cocycle condition of
`D` over the threefold pullback. In the intended applications the global
condition is harmless: base change holds for all pullback squares. -/
lemma DescentData'.coassoc_backwardHom [F.Chevalley]
    (D : (F.comp Adj.forget₁).DescentData' sq sq₃) (i₁ i₂ i₃ : ι) :
    D.hom i₁ i₂ ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        (backwardHom i₂ i₃ (D.hom i₂ i₃)) =
    ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        (backwardHom i₁ i₃ (D.hom i₁ i₃)) ≫
      ((F.comp Adj.forget₁).isoMapOfCommSq
        (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) := by
  -- The inverse base change inside each backward comparison cancels against
  -- the post-composed base change morphism: `ζ ≫ χ = η ≫ (p₁)_*(ψ)`.
  have hfuse₂₃ : backwardHom i₂ i₃ (D.hom i₂ i₃) ≫
      baseChangeApp F sq i₂ i₃ (D.obj i₃) =
      (F.map (sq i₂ i₃).p₁.op.toLoc).adj.unit.toNatTrans.app (D.obj i₂) ≫
      (F.map (sq i₂ i₃).p₁.op.toLoc).r.toFunctor.map (D.hom i₂ i₃) := by
    dsimp only [backwardHom]
    -- Hatch (see Implementation notes): unfolding `backwardHom`.
    set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hfuse₁₃ : backwardHom i₁ i₃ (D.hom i₁ i₃) ≫
      baseChangeApp F sq i₁ i₃ (D.obj i₃) =
      (F.map (sq i₁ i₃).p₁.op.toLoc).adj.unit.toNatTrans.app (D.obj i₁) ≫
      (F.map (sq i₁ i₃).p₁.op.toLoc).r.toFunctor.map (D.hom i₁ i₃) := by
    dsimp only [backwardHom]
    -- Hatch (see Implementation notes): unfolding `backwardHom`.
    set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  -- The same fusions, functored under `p₂^*` resp. `p₁^*` of the base square.
  have hfuseP₂₃ : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      (backwardHom i₂ i₃ (D.hom i₂ i₃)) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        (baseChangeApp F sq i₂ i₃ (D.obj i₃)) =
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        ((F.map (sq i₂ i₃).p₁.op.toLoc).adj.unit.toNatTrans.app (D.obj i₂)) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        ((F.map (sq i₂ i₃).p₁.op.toLoc).r.toFunctor.map (D.hom i₂ i₃)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact Functor.congr_map _ hfuse₂₃
  have hfuseP₁₃ : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
      (backwardHom i₁ i₃ (D.hom i₁ i₃)) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        (baseChangeApp F sq i₁ i₃ (D.obj i₃)) =
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        ((F.map (sq i₁ i₃).p₁.op.toLoc).adj.unit.toNatTrans.app (D.obj i₁)) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        ((F.map (sq i₁ i₃).p₁.op.toLoc).r.toFunctor.map (D.hom i₁ i₃)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact Functor.congr_map _ hfuse₁₃
  -- Naturality of the base change of the first derived square at `D.hom i₂ i₃`.
  have hnatcp : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      ((F.map (sq i₂ i₃).p₁.op.toLoc).r.toFunctor.map (D.hom i₂ i₃)) ≫
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback
        ((F.map (sq i₂ i₃).p₂.op.toLoc).l.toFunctor.obj (D.obj i₃)) =
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback
        (((F.comp Adj.forget₁).map (sq i₂ i₃).p₁.op.toLoc).toFunctor.obj
          (D.obj i₂)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc).toFunctor.map
          (D.hom i₂ i₃)) :=
    (baseChangeApp'_naturality F (sq₃ i₁ i₂ i₃).chosenPullback
      (D.hom i₂ i₃)).symm
  -- Naturality of the base change of the second derived square at `D.hom i₁ i₃`.
  have hnatdp : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
      ((F.map (sq i₁ i₃).p₁.op.toLoc).r.toFunctor.map (D.hom i₁ i₃)) ≫
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback₁₃
        ((F.map (sq i₁ i₃).p₂.op.toLoc).l.toFunctor.obj (D.obj i₃)) =
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback₁₃
        (((F.comp Adj.forget₁).map (sq i₁ i₃).p₁.op.toLoc).toFunctor.obj
          (D.obj i₁)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁₃.op.toLoc).toFunctor.map
          (D.hom i₁ i₃)) :=
    (baseChangeApp'_naturality F (sq₃ i₁ i₂ i₃).chosenPullback₁₃
      (D.hom i₁ i₃)).symm
  -- The unit–χ identity for the two derived squares.
  have hucp : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      ((F.map (sq i₂ i₃).p₁.op.toLoc).adj.unit.toNatTrans.app (D.obj i₂)) ≫
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback
        (((F.comp Adj.forget₁).map (sq i₂ i₃).p₁.op.toLoc).toFunctor.obj
          (D.obj i₂)) =
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).adj.unit.toNatTrans.app
        ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj (D.obj i₂)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).isoMapOfCommSq
          (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback)).hom.toNatTrans.app
          (D.obj i₂)) :=
    map_unit_baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback (D.obj i₂)
  have hudp : ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
      ((F.map (sq i₁ i₃).p₁.op.toLoc).adj.unit.toNatTrans.app (D.obj i₁)) ≫
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback₁₃
        (((F.comp Adj.forget₁).map (sq i₁ i₃).p₁.op.toLoc).toFunctor.obj
          (D.obj i₁)) =
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).adj.unit.toNatTrans.app
        ((F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.obj (D.obj i₁)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).isoMapOfCommSq
          (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback₁₃)).hom.toNatTrans.app
          (D.obj i₁)) :=
    map_unit_baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback₁₃ (D.obj i₁)
  -- Naturality of the unit of the threefold-pullback adjunction at `D.hom i₁ i₂`.
  have hun : D.hom i₁ i₂ ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).adj.unit.toNatTrans.app
        ((F.map (sq i₁ i₂).p₂.op.toLoc).l.toFunctor.obj (D.obj i₂)) =
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).adj.unit.toNatTrans.app
        ((F.map (sq i₁ i₂).p₁.op.toLoc).l.toFunctor.obj (D.obj i₁)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).toFunctor.map
          (D.hom i₁ i₂)) :=
    (Adj.unit_naturality _ (D.hom i₁ i₂)).symm
  -- The structural isomorphism of the base square, expanded over its diagonal.
  have hiso12 : ((F.comp Adj.forget₁).isoMapOfCommSq
      (pbCommSq sq i₁ i₂)).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) =
      ((F.comp Adj.forget₁).mapComp' (f i₁).op.toLoc (sq i₁ i₂).p₁.op.toLoc
        (sq i₁ i₂).p.op.toLoc (by rw [← (sq i₁ i₂).hp₁]; rfl)).inv.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) ≫
      ((F.comp Adj.forget₁).mapComp' (f i₂).op.toLoc (sq i₁ i₂).p₂.op.toLoc
        (sq i₁ i₂).p.op.toLoc (by rw [← (sq i₁ i₂).hp₂]; rfl)).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) := by
    rw [(F.comp Adj.forget₁).isoMapOfCommSq_eq (pbCommSq sq i₁ i₂)
      (sq i₁ i₂).p.op.toLoc (by rw [← (sq i₁ i₂).hp₁]; rfl)]
    simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]
  -- The exchange identity: applying the pasting law `baseChangeApp'_paste` to
  -- the two decompositions of the rectangle over `X i₁ ⋯ S ⋯ X i₃` (through
  -- `sq i₂ i₃` + `chosenPullback`, resp. `sq i₁ i₃` + `chosenPullback₁₃`) and
  -- using that both pastings have definitionally equal base change morphisms.
  have hK : ((F.comp Adj.forget₁).mapComp' (f i₂).op.toLoc (sq i₁ i₂).p₂.op.toLoc
      (sq i₁ i₂).p.op.toLoc (by rw [← (sq i₁ i₂).hp₂]; rfl)).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        (baseChangeApp F sq i₂ i₃ (D.obj i₃)) ≫
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback
        ((F.map (sq i₂ i₃).p₂.op.toLoc).l.toFunctor.obj (D.obj i₃)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
          (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
          (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃)) =
      ((F.comp Adj.forget₁).mapComp' (f i₁).op.toLoc (sq i₁ i₂).p₁.op.toLoc
        (sq i₁ i₂).p.op.toLoc (by rw [← (sq i₁ i₂).hp₁]; rfl)).hom.toNatTrans.app
        ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)) ≫
      ((F.comp Adj.forget₁).map (sq i₁ i₂).p₁.op.toLoc).toFunctor.map
        (baseChangeApp F sq i₁ i₃ (D.obj i₃)) ≫
      baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback₁₃
        ((F.map (sq i₁ i₃).p₂.op.toLoc).l.toFunctor.obj (D.obj i₃)) ≫
      (F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).mapComp' (sq i₁ i₃).p₂.op.toLoc
          (sq₃ i₁ i₂ i₃).p₁₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
          (by rw [← (sq₃ i₁ i₂ i₃).p₁₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃)) :=
    (baseChangeApp'_paste F (sq i₂ i₃) (sq₃ i₁ i₂ i₃).chosenPullback
      ((sq i₁ i₂).p) ((sq₃ i₁ i₂ i₃).p₃) ((sq i₁ i₂).hp₂)
      ((sq₃ i₁ i₂ i₃).p₂₃_p₃) (D.obj i₃)).symm.trans
      (baseChangeApp'_paste F (sq i₁ i₃) (sq₃ i₁ i₂ i₃).chosenPullback₁₃
        ((sq i₁ i₂).p) ((sq₃ i₁ i₂ i₃).p₃) ((sq i₁ i₂).hp₁)
        ((sq₃ i₁ i₂ i₃).p₁₃_p₃) (D.obj i₃))
  -- The structural isomorphisms of the derived squares, expanded over their
  -- diagonals.
  have hicp : ((F.comp Adj.forget₁).isoMapOfCommSq
      (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback)).hom.toNatTrans.app
        (D.obj i₂) =
      ((F.comp Adj.forget₁).mapComp' (sq i₁ i₂).p₂.op.toLoc
        (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc (sq₃ i₁ i₂ i₃).p₂.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₂]; rfl)).inv.toNatTrans.app (D.obj i₂) ≫
      ((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₁.op.toLoc
        (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₂.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₂]; rfl)).hom.toNatTrans.app (D.obj i₂) := by
    rw [(F.comp Adj.forget₁).isoMapOfCommSq_eq
      (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback)
      (sq₃ i₁ i₂ i₃).p₂.op.toLoc (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₂]; rfl)]
    simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]
    rfl
  have hidp : ((F.comp Adj.forget₁).isoMapOfCommSq
      (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback₁₃)).hom.toNatTrans.app
        (D.obj i₁) =
      ((F.comp Adj.forget₁).mapComp' (sq i₁ i₂).p₁.op.toLoc
        (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc (sq₃ i₁ i₂ i₃).p₁.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₁]; rfl)).inv.toNatTrans.app (D.obj i₁) ≫
      ((F.comp Adj.forget₁).mapComp' (sq i₁ i₃).p₁.op.toLoc
        (sq₃ i₁ i₂ i₃).p₁₃.op.toLoc (sq₃ i₁ i₂ i₃).p₁.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₁₃_p₁]; rfl)).hom.toNatTrans.app (D.obj i₁) := by
    rw [(F.comp Adj.forget₁).isoMapOfCommSq_eq
      (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback₁₃)
      (sq₃ i₁ i₂ i₃).p₁.op.toLoc (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₁]; rfl)]
    simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]
    rfl
  -- The inner identity: the cocycle condition of `D` over the threefold
  -- pullback, conjugated by the structural isomorphisms of the derived
  -- squares.
  have hI : ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).toFunctor.map
      (D.hom i₁ i₂) ≫
      ((F.comp Adj.forget₁).isoMapOfCommSq
        (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback)).hom.toNatTrans.app
        (D.obj i₂) ≫
      ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc).toFunctor.map
        (D.hom i₂ i₃) ≫
      ((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
        (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃) =
      ((F.comp Adj.forget₁).isoMapOfCommSq
        (pbCommSq' (sq₃ i₁ i₂ i₃).chosenPullback₁₃)).hom.toNatTrans.app
        (D.obj i₁) ≫
      ((F.comp Adj.forget₁).map (sq₃ i₁ i₂ i₃).p₁₃.op.toLoc).toFunctor.map
        (D.hom i₁ i₃) ≫
      ((F.comp Adj.forget₁).mapComp' (sq i₁ i₃).p₂.op.toLoc
        (sq₃ i₁ i₂ i₃).p₁₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₁₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃) := by
    have hcoc := D.pullHom'_hom_comp i₁ i₂ i₃
    rw [DescentData'.pullHom'₁₂_eq_pullHom_of_chosenPullback₃,
      DescentData'.pullHom'₂₃_eq_pullHom_of_chosenPullback₃,
      DescentData'.pullHom'₁₃_eq_pullHom_of_chosenPullback₃] at hcoc
    set_option backward.isDefEq.respectTransparency false in
      dsimp only [pullHom] at hcoc
    set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc] at hcoc
    haveI : IsIso (((F.comp Adj.forget₁).mapComp' (sq i₁ i₂).p₁.op.toLoc
        (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc (sq₃ i₁ i₂ i₃).p₁.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₁]; rfl)).hom.toNatTrans.app (D.obj i₁)) :=
      ⟨((F.comp Adj.forget₁).mapComp' (sq i₁ i₂).p₁.op.toLoc
          (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc (sq₃ i₁ i₂ i₃).p₁.op.toLoc
          (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₁]; rfl)).inv.toNatTrans.app (D.obj i₁),
        Cat.Hom.hom_inv_id_toNatTrans_app _ _,
        Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
    set_option backward.isDefEq.respectTransparency false in
      rw [hicp, hidp]
    set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc]
    set_option backward.isDefEq.respectTransparency false in
      rw [← cancel_epi (((F.comp Adj.forget₁).mapComp' (sq i₁ i₂).p₁.op.toLoc
      (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc (sq₃ i₁ i₂ i₃).p₁.op.toLoc
      (by rw [← (sq₃ i₁ i₂ i₃).p₁₂_p₁]; rfl)).hom.toNatTrans.app (D.obj i₁)),
      Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
    exact hcoc
  -- Post-compose both sides with the (invertible, by the global Chevalley
  -- condition) base change morphisms of `sq i₂ i₃` and of the first derived
  -- square, and with the compositor of the composite second leg; then compare.
  haveI : IsIso (((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
      (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
      (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃)) :=
    ⟨((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
        (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).hom.toNatTrans.app (D.obj i₃),
      Cat.Hom.inv_hom_id_toNatTrans_app _ _,
      Cat.Hom.hom_inv_id_toNatTrans_app _ _⟩
  haveI hχ : IsIso (baseChangeApp F sq i₂ i₃ (D.obj i₃)) :=
    isIso_baseChangeApp F sq i₂ i₃ (D.obj i₃)
  haveI : IsIso (((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      (baseChangeApp F sq i₂ i₃ (D.obj i₃))) :=
    ⟨((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
        (inv (baseChangeApp F sq i₂ i₃ (D.obj i₃)) (I := hχ)),
      by
        set_option backward.isDefEq.respectTransparency false in
          rw [← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id],
      by
        set_option backward.isDefEq.respectTransparency false in
          rw [← Functor.map_comp, IsIso.inv_hom_id, Functor.map_id]⟩
  haveI : IsIso ((F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
      (((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
        (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃))) :=
    ⟨(F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
        (((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
          (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
          (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).hom.toNatTrans.app (D.obj i₃)),
      by
        set_option backward.isDefEq.respectTransparency false in
          rw [← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
            Functor.map_id],
      by
        set_option backward.isDefEq.respectTransparency false in
          rw [← Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app,
            Functor.map_id]⟩
  set_option backward.isDefEq.respectTransparency false in
  rw [← cancel_mono (((F.comp Adj.forget₁).map (sq i₁ i₂).p₂.op.toLoc).toFunctor.map
      (baseChangeApp F sq i₂ i₃ (D.obj i₃))),
    ← cancel_mono (baseChangeApp' F (sq₃ i₁ i₂ i₃).chosenPullback
      ((F.map (sq i₂ i₃).p₂.op.toLoc).l.toFunctor.obj (D.obj i₃))),
    ← cancel_mono ((F.map (sq₃ i₁ i₂ i₃).p₁₂.op.toLoc).r.toFunctor.map
      (((F.comp Adj.forget₁).mapComp' (sq i₂ i₃).p₂.op.toLoc
        (sq₃ i₁ i₂ i₃).p₂₃.op.toLoc (sq₃ i₁ i₂ i₃).p₃.op.toLoc
        (by rw [← (sq₃ i₁ i₂ i₃).p₂₃_p₃]; rfl)).inv.toNatTrans.app (D.obj i₃)))]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc]
  -- Left-hand side: fuse, exchange with the derived base change, unit–χ,
  -- unit naturality.
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hfuseP₂₃]
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hnatcp]
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hucp]
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hun]
  -- Right-hand side: expand the structural isomorphism, apply the exchange
  -- identity, then the same three moves for the second derived square.
  set_option backward.isDefEq.respectTransparency false in
    rw [hiso12]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc]
  set_option backward.isDefEq.respectTransparency false in
    rw [hK, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hfuseP₁₃]
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hnatdp]
  set_option backward.isDefEq.respectTransparency false in
    rw [reassoc_of% hudp]
  -- Both sides are now `η ≫ (p₁₂)_*(—)`-chains; fuse and conclude by the
  -- conjugated cocycle condition.
  set_option backward.isDefEq.respectTransparency false in
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, hI]

variable (F) in
/-- [B-R Theorem, backward direction] From standard descent data to
coalgebra-style data; requires the global Chevalley condition (see
`DescentData'.coassoc_backwardHom` for why the Beck–Chevalley hypothesis for
the squares of the chosen family alone does not suffice). -/
noncomputable def DescentData'.toDescentDataAsCoalgebraObj [F.Chevalley]
    (D : (F.comp Adj.forget₁).DescentData' sq sq₃) :
    F.DescentDataAsCoalgebra f where
  obj := D.obj
  hom i₁ i₂ := backwardHom i₁ i₂ (D.hom i₁ i₂)
  counit i := counit_backwardHom F sq sq₃ D i
  coassoc i₁ i₂ i₃ := by
    -- Since `backwardHom ∘ forwardHom = id`, it suffices to compare the
    -- images of the two sides under the forward comparison, which the
    -- composition lemmas `forwardHom_comp_map`/`forwardHom_comp_unit` and
    -- the round trip reduce to `coassoc_backwardHom`.
    have key : forwardHom (sq := sq) i₁ i₂ (backwardHom i₁ i₂ (D.hom i₁ i₂) ≫
          (F.map (f i₁).op.toLoc).l.toFunctor.map
            ((F.map (f i₂).op.toLoc).r.toFunctor.map
              (backwardHom i₂ i₃ (D.hom i₂ i₃)))) =
        forwardHom (sq := sq) i₁ i₂ (backwardHom i₁ i₃ (D.hom i₁ i₃) ≫
          (F.map (f i₁).op.toLoc).l.toFunctor.map
            ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app
              ((F.map (f i₃).op.toLoc).r.toFunctor.obj (D.obj i₃)))) := by
      rw [forwardHom_comp_map, forwardHom_backwardHom (sq := sq),
        forwardHom_comp_unit]
      exact D.coassoc_backwardHom F sq sq₃ i₁ i₂ i₃
    rw [← backwardHom_forwardHom (sq := sq) i₁ i₂
        (backwardHom i₁ i₂ (D.hom i₁ i₂) ≫
          (F.map (f i₁).op.toLoc).l.toFunctor.map
            ((F.map (f i₂).op.toLoc).r.toFunctor.map
              (backwardHom i₂ i₃ (D.hom i₂ i₃)))),
      key, backwardHom_forwardHom (sq := sq)]
    -- The two sides now differ only in the `Functor.obj`-vs-raw-projection
    -- spelling of the unit's application argument.
    rfl

variable (F) in
/-- [B-R Theorem, backward direction] Backward functor from standard descent
data to coalgebra-style data; requires the global Chevalley condition. -/
noncomputable def DescentData'.fromDescentDataAsCoalgebraFunctor [F.Chevalley] :
    (F.comp Adj.forget₁).DescentData' sq sq₃ ⥤ F.DescentDataAsCoalgebra f where
  obj D := DescentData'.toDescentDataAsCoalgebraObj F sq sq₃ D
  map {D₁ D₂} φ :=
    { hom i := φ.hom i
      comm i₁ i₂ := by
        dsimp only [toDescentDataAsCoalgebraObj, backwardHom]
        simp only [Category.assoc]
        have h_nat := baseChangeApp_naturality F sq i₁ i₂ (φ.hom i₂)
        -- Move `f₁^*(f₂_*(φ.hom i₂))` past the inverse base change morphism
        -- (`baseChangeApp_naturality` flipped across both inverses).
        -- Hatch (see Implementation notes): unfolding `backwardHom`.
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

[B-R Theorem] Under the global Chevalley condition, the forward and backward
functors form an equivalence of categories. -/

variable (F) in
/-- **Bénabou–Roubaud theorem.** Under the global Chevalley condition,
coalgebra-style descent data is equivalent to standard descent data over
chosen pullbacks. -/
noncomputable def descentDataAsCoalgebraEquivDescentData' [F.Chevalley] :
    F.DescentDataAsCoalgebra f ≌ (F.comp Adj.forget₁).DescentData' sq sq₃ :=
  Equivalence.mk
    (DescentDataAsCoalgebra.toDescentData'Functor F sq sq₃)
    (DescentData'.fromDescentDataAsCoalgebraFunctor F sq sq₃)
    (NatIso.ofComponents
      (fun D ↦ DescentDataAsCoalgebra.isoMk (fun i ↦ Iso.refl _) (fun i₁ i₂ ↦ by
        -- Hatch (see Implementation notes): identity/composition cleanup
        -- over the fiber categories.
        set_option backward.isDefEq.respectTransparency false in
          simp only [Functor.id_obj, Iso.refl_hom,
            DescentDataAsCoalgebra.toDescentData'Functor,
            DescentData'.fromDescentDataAsCoalgebraFunctor,
            DescentData'.toDescentDataAsCoalgebraObj,
            DescentDataAsCoalgebra.toDescentData'Obj,
            Functor.map_id, Category.comp_id, Category.id_comp]
        exact (backwardHom_forwardHom (sq := sq) i₁ i₂ (D.hom i₁ i₂)).symm))
      (fun φ ↦ by
        ext i
        set_option backward.isDefEq.respectTransparency false in
          simp [DescentDataAsCoalgebra.toDescentData'Functor,
            DescentData'.fromDescentDataAsCoalgebraFunctor]))
    (NatIso.ofComponents
      (fun D ↦ DescentData'.isoMk (fun i ↦ Iso.refl _) (fun i₁ i₂ ↦ by
        -- Hatch (see Implementation notes): as in the unit component above.
        set_option backward.isDefEq.respectTransparency false in
          simp only [Functor.id_obj, Iso.refl_hom,
            DescentDataAsCoalgebra.toDescentData'Functor,
            DescentData'.fromDescentDataAsCoalgebraFunctor,
            DescentData'.toDescentDataAsCoalgebraObj,
            DescentDataAsCoalgebra.toDescentData'Obj,
            Functor.map_id, Category.comp_id, Category.id_comp]
        exact (forwardHom_backwardHom i₁ i₂ (D.hom i₁ i₂)).symm))
      (fun φ ↦ by
        ext i
        set_option backward.isDefEq.respectTransparency false in
          simp [DescentDataAsCoalgebra.toDescentData'Functor,
            DescentData'.fromDescentDataAsCoalgebraFunctor]))

variable (F) in
/-- **Bénabou–Roubaud theorem, full version.** Under the global Chevalley
condition, coalgebra-style descent data is equivalent to descent data,
filling the TODO in `DescentDataAsCoalgebra.lean`. -/
noncomputable def descentDataAsCoalgebraEquivDescentData [F.Chevalley] :
    F.DescentDataAsCoalgebra f ≌ (F.comp Adj.forget₁).DescentData f :=
  (descentDataAsCoalgebraEquivDescentData' F sq sq₃).trans
    (DescentData'.descentDataEquivalence _ _ _)

variable (F) in
/-- The forward comparison maps of the coalgebra-style descent datum obtained
by pulling back an object `M` of the base are the structural isomorphisms of
the chosen pullback squares. -/
lemma DescentDataAsCoalgebra.forwardHomFamily_toDescentDataAsCoalgebra_obj
    (M : (F.obj (.mk (op S))).obj) (i₁ i₂ : ι) :
    ((F.toDescentDataAsCoalgebra f).obj M).forwardHomFamily F sq i₁ i₂ =
      ((F.comp Adj.forget₁).isoMapOfCommSq (pbCommSq sq i₁ i₂)).hom.toNatTrans.app M := by
  dsimp only [forwardHomFamily, toDescentDataAsCoalgebra]
  have h := forwardHom_comp_unit (sq := sq) i₁ i₂
    (𝟙 ((F.map (f i₁).op.toLoc).l.toFunctor.obj M))
  rw [Category.id_comp] at h
  set_option backward.isDefEq.respectTransparency false in
    simp only [Functor.map_id, Category.id_comp] at h
  exact h

variable (F) in
/-- The Bénabou–Roubaud comparison intertwines the canonical functors from
the base: composing `F.toDescentDataAsCoalgebra f` with the functor of
`descentDataAsCoalgebraEquivDescentData` identifies with
`(F.comp Adj.forget₁).toDescentData f`. -/
noncomputable def toDescentDataAsCoalgebraCompEquivalenceFunctorIso [F.Chevalley] :
    F.toDescentDataAsCoalgebra f ⋙
      (descentDataAsCoalgebraEquivDescentData F sq sq₃).functor ≅
    (F.comp Adj.forget₁).toDescentData f :=
  NatIso.ofComponents
    (fun M ↦ DescentData.isoMk (fun i ↦ Iso.refl _)
      (fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
        set_option backward.isDefEq.respectTransparency false in
          simp only [Iso.refl_hom, Functor.map_id, Category.id_comp, Category.comp_id]
        obtain ⟨p, hp₁, hp₂⟩ := (sq i₁ i₂).isPullback.exists_lift f₁ f₂ (by cat_disch)
        have sq' : CommSq (f i₁).op.toLoc (f i₂).op.toLoc f₁.op.toLoc f₂.op.toLoc :=
          (CommSq.mk (hf₁.trans hf₂.symm)).op.flip.toLoc
        dsimp only [toDescentData, DescentData.ofObj]
        set_option backward.isDefEq.respectTransparency false in
          rw [show ((F.toDescentDataAsCoalgebra f ⋙
                (descentDataAsCoalgebraEquivDescentData F sq sq₃).functor).obj M).hom
                  q f₁ f₂ hf₁ hf₂ =
              DescentData'.pullHom'
                (((F.toDescentDataAsCoalgebra f).obj M).forwardHomFamily F sq)
                q f₁ f₂ hf₁ hf₂ from rfl,
            DescentData'.pullHom'_eq_pullHom _ _ _ _ p,
            DescentDataAsCoalgebra.forwardHomFamily_toDescentDataAsCoalgebra_obj,
            pullHom_isoMapOfCommSq_hom_app (F := F.comp Adj.forget₁)
              (pbCommSq sq i₁ i₂) M p f₁ f₂ sq',
            (F.comp Adj.forget₁).isoMapOfCommSq_eq sq' q.op.toLoc (by simp [← hf₁])]
        set_option backward.isDefEq.respectTransparency false in
          simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]))
    (fun {M N} φ ↦ by
      ext i
      set_option backward.isDefEq.respectTransparency false in
        simp [descentDataAsCoalgebraEquivDescentData, Equivalence.trans,
          descentDataAsCoalgebraEquivDescentData', Equivalence.mk,
          DescentData'.descentDataEquivalence, DescentData'.toDescentDataFunctor,
          DescentDataAsCoalgebra.toDescentData'Functor, toDescentDataAsCoalgebra,
          toDescentData]
      rfl)

variable (F) in
include sq sq₃ in
/-- The comparison functor to descent data is an equivalence if and only if
the comparison functor to coalgebra-style descent data is. -/
lemma isEquivalence_toDescentData_iff_isEquivalence_toDescentDataAsCoalgebra
    [F.Chevalley] :
    ((F.comp Adj.forget₁).toDescentData f).IsEquivalence ↔
      (F.toDescentDataAsCoalgebra f).IsEquivalence := by
  set_option backward.isDefEq.respectTransparency false in
    rw [← Functor.isEquivalence_iff_of_iso
      (toDescentDataAsCoalgebraCompEquivalenceFunctorIso F sq sq₃)]
  exact ⟨fun _ ↦ Functor.isEquivalence_of_comp_right _
      ((descentDataAsCoalgebraEquivDescentData F sq sq₃).functor),
    fun _ ↦ inferInstance⟩

end BenabouRoubaud

end Pseudofunctor

end CategoryTheory
