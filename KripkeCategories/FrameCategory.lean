/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import KripkeCategories.BoundedMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The category of Kripke frames

The objects are Kripke frames with worlds in a fixed universe, and the morphisms are the bounded
morphisms. Disjoint unions are the coproducts of this category, and its isomorphisms are the
bijective bounded morphisms.

Frames with maps that only preserve accessibility form another category, `RelationalFrame`. The
functor that forgets the lifting condition is faithful, but not full.

## Main definitions

* `KripkeCategories.KripkeFrame`: the category of frames and bounded morphisms.
* `KripkeCategories.RelationalFrame`: the category of frames and monotone maps.
* `KripkeCategories.forgetBack`: the forgetful functor between them.

## Main statements

* `KripkeCategories.isColimitDisjointUnion`: the disjoint union is a coproduct.
* `KripkeCategories.KripkeFrame.isIso_iff_bijective`: isomorphisms.
* `KripkeCategories.forgetBack_not_full`: monotone maps need not be bounded morphisms.

## References

* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001
-/

@[expose] public section

universe u

namespace KripkeCategories

open CategoryTheory Limits
open ModalLogic (Frame Formula Valid)

/-- A Kripke frame with its type of worlds: the objects of the category of frames. -/
structure KripkeFrame : Type (u + 1) where
  /-- Bundle a frame. -/
  of ::
  /-- The worlds. -/
  {World : Type u}
  /-- The accessibility relation. -/
  frame : Frame World

namespace KripkeFrame

/-- Frames and bounded morphisms form a category. -/
instance : Category KripkeFrame.{u} where
  Hom X Y := BoundedMorphism X.frame Y.frame
  id X := .id X.frame
  comp f g := g.comp f

instance : ConcreteCategory KripkeFrame.{u} fun X Y => BoundedMorphism X.frame Y.frame where
  hom f := f
  ofHom f := f

/-- A bounded morphism as a morphism of the category. -/
abbrev ofHom {W W' : Type u} {F : Frame W} {G : Frame W'} (f : BoundedMorphism F G) : of F ⟶ of G :=
  f

/-- The isomorphisms of the category are the bijective bounded morphisms. -/
theorem isIso_iff_bijective {X Y : KripkeFrame.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (show BoundedMorphism X.frame Y.frame from f) := by
  let f' : BoundedMorphism X.frame Y.frame := f
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact Function.bijective_iff_has_inverse.mpr ⟨(show BoundedMorphism Y.frame X.frame from g),
      fun w => congrArg (fun k : BoundedMorphism X.frame X.frame => k w) h₁,
      fun w => congrArg (fun k : BoundedMorphism Y.frame Y.frame => k w) h₂⟩
  · intro hf
    refine ⟨f'.inverse hf, ?_, ?_⟩
    · exact BoundedMorphism.ext fun w => Equiv.ofBijective_symm_apply_apply f' hf w
    · exact BoundedMorphism.ext fun w => Equiv.ofBijective_apply_symm_apply f' hf w

end KripkeFrame

/-! ### Coproducts -/

section Coproduct

variable {ι : Type u} (X : ι → KripkeFrame.{u})

/-- The disjoint union as a cocone over the family. -/
def disjointUnionCofan : Cofan X :=
  Cofan.mk (KripkeFrame.of (disjointUnion fun i => (X i).frame)) fun i =>
    inclusion (fun i => (X i).frame) i

/-- **Disjoint unions are coproducts** in the category of frames and bounded morphisms. -/
def isColimitDisjointUnion : IsColimit (disjointUnionCofan X) :=
  Cofan.IsColimit.mk _ (fun s => desc fun i => s.inj i) (fun _ _ => rfl) fun s _ h =>
    BoundedMorphism.ext fun ⟨i, w⟩ =>
      congrArg (fun k : BoundedMorphism (X i).frame s.pt.frame => k w) (h i)

instance : HasCoproducts.{u} KripkeFrame.{u} :=
  hasCoproducts_of_colimit_cofans (fun X => disjointUnionCofan X) fun X => isColimitDisjointUnion X

end Coproduct

/-! ### Monotone maps -/

/-- A Kripke frame as an object of the category with all maps that preserve accessibility. -/
structure RelationalFrame : Type (u + 1) where
  /-- Bundle a frame. -/
  of ::
  /-- The worlds. -/
  {World : Type u}
  /-- The accessibility relation. -/
  frame : Frame World

namespace RelationalFrame

/-- A map that preserves accessibility. -/
@[ext]
structure Hom (X Y : RelationalFrame.{u}) where
  /-- The map on worlds. -/
  toFun : X.World → Y.World
  /-- Accessibility is preserved. -/
  forth : ∀ {w v}, X.frame.access w v → Y.frame.access (toFun w) (toFun v)

/-- Frames and maps that preserve accessibility form a category. -/
instance : Category RelationalFrame.{u} where
  Hom := Hom
  id _ := ⟨fun w => w, fun h => h⟩
  comp f g := ⟨fun w => g.toFun (f.toFun w), fun h => g.forth (f.forth h)⟩

end RelationalFrame

/-- The functor that forgets that steps lift. -/
def forgetBack : KripkeFrame.{u} ⥤ RelationalFrame.{u} where
  obj X := .of X.frame
  map f := ⟨f.toFun, f.forth⟩

instance : forgetBack.{u}.Faithful where
  map_injective h := BoundedMorphism.ext fun w =>
    congrFun (congrArg RelationalFrame.Hom.toFun h) w

/-- The forgetful functor is not full. A world without successors can be mapped to a world that has
one. This preserves accessibility, but it is not a bounded morphism. -/
theorem forgetBack_not_full : ¬ forgetBack.{u}.Full := by
  intro h
  let X : KripkeFrame.{u} := .of (World := PUnit) ⟨fun _ _ => False⟩
  let Y : KripkeFrame.{u} := .of (World := PUnit) ⟨fun _ _ => True⟩
  let g : forgetBack.obj X ⟶ forgetBack.obj Y := ⟨fun w => w, fun h => h.elim⟩
  obtain ⟨f, -⟩ := forgetBack.map_surjective g
  obtain ⟨v, hv, -⟩ := f.back (w := PUnit.unit) (v' := PUnit.unit) trivial
  exact hv

end KripkeCategories
