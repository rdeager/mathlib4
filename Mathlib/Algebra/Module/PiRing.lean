/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Modules over a product of rings

A module `M` over a product ring `∀ i, R i` decomposes into components: the
`i`-th component `Module.PiComponent R M i` is the sub-abelian-group of
elements fixed by the central idempotent `Pi.single i 1`, viewed as a module
over `R i`. For a finite index type, `M` is linearly equivalent to the product
of its components (`Module.piComponentEquiv`), and the `i`-th component of a
product module `∀ j, N j` is `N i` (`Module.PiComponent.piEquiv`).

## Implementation notes

`Module.PiComponent R M i` is deliberately a standalone type carrying *only*
the `R i`-module structure — not a `Submodule` (or the subgroup coercion)
with a second scalar action. This way the product `∀ i, PiComponent R M i`
carries the unambiguous `Pi.module'` instance over `∀ i, R i`; keeping a
`Module (∀ i, R i)` instance on the components would create a
`Pi.module`/`Pi.module'` instance diamond there.

The categorical consequence, `ModuleCat (∀ i, R i) ≌ ∀ i, ModuleCat (R i)`,
is `ModuleCat.piEquivalence` in
`Mathlib/Algebra/Category/ModuleCat/PiRing.lean`.
-/

@[expose] public section

namespace Module

variable {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]
  (M : Type*) [AddCommGroup M] [Module (∀ i, R i) M]

/-- The `i`-th component of a module over `∀ i, R i`, as an additive subgroup:
the elements fixed by the central idempotent `Pi.single i 1`. -/
def piComponentAddSubgroup (i : ι) : AddSubgroup M where
  carrier := {m | (Pi.single i 1 : ∀ i, R i) • m = m}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, smul_add] at ha hb ⊢
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, smul_neg] at ha ⊢
    rw [ha]

@[simp]
lemma mem_piComponentAddSubgroup {i : ι} {m : M} :
    m ∈ piComponentAddSubgroup R M i ↔ (Pi.single i 1 : ∀ i, R i) • m = m :=
  Iff.rfl

/-- The `i`-th component of a module `M` over a product ring `∀ i, R i`: the
elements fixed by the central idempotent `Pi.single i 1`, as a module over
`R i` (acting by `r • m = Pi.single i r • m`).

This is a standalone type rather than a `Submodule` so that the only scalar
action on it is the `R i`-action; see the module docstring. -/
def PiComponent (i : ι) : Type _ := piComponentAddSubgroup R M i

namespace PiComponent

variable {R M}

instance (i : ι) : AddCommGroup (PiComponent R M i) :=
  inferInstanceAs (AddCommGroup (piComponentAddSubgroup R M i))

/-- Build an element of the `i`-th component from an element of `M` fixed by
the idempotent `Pi.single i 1`. -/
def mk {i : ι} (m : M) (hm : (Pi.single i 1 : ∀ i, R i) • m = m) :
    PiComponent R M i :=
  Subtype.mk m hm

/-- The underlying element of `M`. -/
def val {i : ι} (m : PiComponent R M i) : M :=
  Subtype.val m

@[ext]
lemma ext {i : ι} {m n : PiComponent R M i} (h : m.val = n.val) : m = n :=
  Subtype.ext h

@[simp]
lemma val_mk {i : ι} (m : M) (hm : (Pi.single i 1 : ∀ i, R i) • m = m) :
    (mk m hm).val = m :=
  rfl

@[simp]
lemma single_one_smul_val {i : ι} (m : PiComponent R M i) :
    (Pi.single i 1 : ∀ i, R i) • m.val = m.val :=
  Subtype.prop m

@[simp]
lemma val_zero {i : ι} : (0 : PiComponent R M i).val = 0 :=
  rfl

@[simp]
lemma val_add {i : ι} (m n : PiComponent R M i) : (m + n).val = m.val + n.val :=
  rfl

@[simp]
lemma val_neg {i : ι} (m : PiComponent R M i) : (-m).val = -m.val :=
  rfl

instance (i : ι) : SMul (R i) (PiComponent R M i) where
  smul r m := mk (Pi.single i r • m.val)
    (by rw [smul_smul, ← Pi.single_mul, one_mul])

@[simp]
lemma val_smul {i : ι} (r : R i) (m : PiComponent R M i) :
    (r • m).val = Pi.single i r • m.val :=
  rfl

instance (i : ι) : Module (R i) (PiComponent R M i) where
  one_smul m := ext (by rw [val_smul, single_one_smul_val])
  mul_smul r s m := ext (by simp only [val_smul, Pi.single_mul, mul_smul])
  smul_zero r := ext (by simp)
  smul_add r m n := ext (by simp [smul_add])
  add_smul r s m := ext (by simp only [val_smul, val_add, Pi.single_add, add_smul])
  zero_smul m := ext (by simp)

/-- The action of `∀ i, R i` on the underlying element of the `i`-th component
factors through the `i`-th coordinate. -/
lemma smul_val {i : ι} (r : ∀ i, R i) (m : PiComponent R M i) :
    r • m.val = (r i • m).val := by
  rw [val_smul, ← single_one_smul_val m, smul_smul, smul_smul, ← Pi.single_mul_right,
    ← Pi.single_mul, mul_one]

end PiComponent

/-- The two central idempotents `Pi.single i 1` and `Pi.single j 1` for `i ≠ j`
are orthogonal. -/
lemma single_one_mul_single_one {ι : Type*} [DecidableEq ι] {R : ι → Type*}
    [∀ i, Ring (R i)] {i j : ι} (h : j ≠ i) :
    (Pi.single j 1 * Pi.single i 1 : ∀ i, R i) = 0 := by
  funext k
  simp only [Pi.mul_apply, Pi.zero_apply]
  rcases eq_or_ne k j with rfl | hkj
  · rw [Pi.single_eq_of_ne h, mul_zero]
  · rw [Pi.single_eq_of_ne hkj, zero_mul]

/-- A module over a finite product of rings is the product of its components. -/
def piComponentEquiv [Fintype ι] : M ≃ₗ[∀ i, R i] ∀ i, PiComponent R M i where
  toFun m i := .mk ((Pi.single i 1 : ∀ i, R i) • m)
    (by rw [smul_smul, ← Pi.single_mul, one_mul])
  map_add' m n := by
    funext i
    exact PiComponent.ext (by simp [smul_add])
  map_smul' r m := by
    funext i
    refine PiComponent.ext ?_
    change (Pi.single i 1 : ∀ i, R i) • r • m =
      Pi.single i (r i) • (Pi.single i 1 : ∀ i, R i) • m
    rw [smul_smul, smul_smul, ← Pi.single_mul, mul_one, ← Pi.single_mul_left, one_mul]
  invFun v := ∑ i, (v i).val
  left_inv m := by
    have h1 : ∑ i, (Pi.single i 1 : ∀ i, R i) = 1 := by
      simpa using Finset.univ_sum_single (1 : ∀ i, R i)
    simp only [PiComponent.val_mk]
    rw [← Finset.sum_smul, h1, one_smul]
  right_inv v := by
    funext j
    refine PiComponent.ext ?_
    simp only [PiComponent.val_mk, Finset.smul_sum]
    rw [Finset.sum_eq_single j
      (fun i _ hij => by
        rw [← PiComponent.single_one_smul_val (v i), smul_smul,
          single_one_mul_single_one hij.symm, zero_smul])
      (fun hj => absurd (Finset.mem_univ j) hj)]
    exact PiComponent.single_one_smul_val (v j)

namespace PiComponent

variable {R M}

/-- The `i`-th component of a product module `∀ j, N j` (a module over
`∀ i, R i` via `Pi.module'`) is `N i`. -/
def piEquiv (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)]
    (i : ι) : PiComponent R (∀ j, N j) i ≃ₗ[R i] N i where
  toFun v := v.val i
  map_add' v w := rfl
  map_smul' r v := by
    change (Pi.single i r • v.val) i = r • v.val i
    rw [Pi.smul_apply', Pi.single_eq_same]
  invFun x := .mk (Pi.single i x) (by
    funext j
    rw [Pi.smul_apply']
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, one_smul]
    · simp [Pi.single_eq_of_ne hj])
  left_inv v := ext (funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [val_mk, Pi.single_eq_same]
    · rw [val_mk, Pi.single_eq_of_ne hj]
      have h := congr_fun (single_one_smul_val v) j
      rw [Pi.smul_apply', Pi.single_eq_of_ne hj, zero_smul] at h
      exact h)
  right_inv x := by
    change (Pi.single i x) i = x
    rw [Pi.single_eq_same]

end PiComponent

end Module
