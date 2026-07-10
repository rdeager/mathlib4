/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.PiRing
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Modules over a finite product of rings

We show that the category of modules over a finite product of rings
`∀ i, R i` is equivalent to the product of the categories of modules over
the factors: `ModuleCat.piEquivalence : ModuleCat (∀ i, R i) ≌ ∀ i, ModuleCat (R i)`.

The equivalence sends a module `M` to the family of its components
`Module.PiComponent R M i` (elements fixed by the central idempotent
`Pi.single i 1`), and a family `N` to the product module `∀ i, N i` with the
componentwise `Pi.module'` action.

This is a statement about module categories over *different* rings; contrast
`ModuleCat.piIsoPi`, which identifies the categorical product of a family of
modules over a *single* ring.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace ModuleCat

variable {ι : Type v} [DecidableEq ι] (R : ι → Type u) [∀ i, Ring (R i)]

/-- The `i`-th component functor on modules over a product ring, sending `M`
to the `R i`-module of elements fixed by the central idempotent
`Pi.single i 1`. -/
def piComponentFunctor (i : ι) :
    ModuleCat.{max v w} (∀ i, R i) ⥤ ModuleCat.{max v w} (R i) where
  obj M := ModuleCat.of (R i) (Module.PiComponent R M i)
  map {M N} φ := ofHom
    { toFun m := .mk (φ.hom m.val)
        (by rw [← map_smul, Module.PiComponent.single_one_smul_val])
      map_add' m n := Module.PiComponent.ext (by simp)
      map_smul' r m := Module.PiComponent.ext (by simp) }

/-- Assembling a family of `R i`-modules into a module over `∀ i, R i`, with
the componentwise action (`Pi.module'`). -/
def piModuleFunctor : (∀ i, ModuleCat.{max v w} (R i)) ⥤ ModuleCat.{max v w} (∀ i, R i) where
  obj N := ModuleCat.of (∀ i, R i) (∀ i, N i)
  map {N N'} f := ofHom
    { toFun v i := (f i).hom (v i)
      map_add' v w := by funext i; simp
      map_smul' r v := by funext i; simp [Pi.smul_apply'] }

/-- The category of modules over a finite product of rings is equivalent to
the product of the module categories over the factors. -/
noncomputable def piEquivalence [Fintype ι] :
    ModuleCat.{max v w} (∀ i, R i) ≌ ∀ i, ModuleCat.{max v w} (R i) :=
  CategoryTheory.Equivalence.mk
    (Functor.pi' (piComponentFunctor R))
    (piModuleFunctor R)
    (NatIso.ofComponents
      (fun M => (Module.piComponentEquiv R M).toModuleIso)
      (fun {M N} φ => by
        ext m
        funext i
        exact Module.PiComponent.ext (map_smul φ.hom _ _).symm))
    (NatIso.pi' fun i => NatIso.ofComponents
      (fun N => (Module.PiComponent.piEquiv (R := R) (fun j => N j) i).toModuleIso)
      (fun {N N'} φ => by
        ext v
        rfl))

end ModuleCat
