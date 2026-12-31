/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import KripkeCategories.ComplexAlgebra
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Atoms

/-!
# Thomason duality

The sets of worlds of a frame form more than a modal algebra. The Boolean algebra is complete and
atomic, and `◇` preserves all joins. Thomason showed that these algebras, with the homomorphisms
that preserve arbitrary joins and meets, are dual to the frames with bounded morphisms.

The frame of such an algebra has the atoms as worlds, and `a` sees `b` when `a ≤ ◇b`. The inverse
of the duality gives this frame, up to isomorphism.

## Main definitions

* `KripkeCategories.CompleteModalAlg`: the category of complete atomic Boolean algebras with an
  operator that preserves all joins.
* `KripkeCategories.powerAlgebra`: the functor from frames.
* `KripkeCategories.CompleteModalAlg.atomFrame`: the frame of atoms.
* `KripkeCategories.thomasonDuality`: the equivalence of categories.

## Main statements

* `KripkeCategories.powerAlgebra_faithful`, `KripkeCategories.powerAlgebra_full` and
  `KripkeCategories.powerAlgebra_essSurj`: the three parts of the duality.
* `KripkeCategories.nonempty_inverse_obj_iso`: the inverse is given by the frames of atoms.
* `KripkeCategories.nonempty_iso_iff`: frames are isomorphic when their algebras are.

## References

* S. K. Thomason, *Categories of frames for modal logic*, The Journal of Symbolic Logic 40, 1975
-/

@[expose] public section

universe u

namespace KripkeCategories

open CategoryTheory Opposite
open ModalLogic (Frame)

/-- A complete atomic Boolean algebra with an operator that preserves all joins. Mathlib's class
`CompleteAtomicBooleanAlgebra` asks for complete distributivity. For a complete Boolean algebra this
is equivalent to being atomic. -/
structure CompleteModalAlg : Type (u + 1) where
  /-- The elements. -/
  carrier : Type u
  /-- The complete atomic Boolean structure. -/
  [str : CompleteAtomicBooleanAlgebra carrier]
  /-- The operator `◇`. -/
  dia : carrier → carrier
  /-- `◇` preserves all joins. -/
  dia_sSup : ∀ S : Set carrier, dia (sSup S) = sSup (dia '' S)

namespace CompleteModalAlg

attribute [instance] str

instance : CoeSort CompleteModalAlg.{u} (Type u) := ⟨carrier⟩

/-- A homomorphism of complete lattices that commutes with `◇`. Such a map also preserves
complements. -/
structure Hom (A B : CompleteModalAlg.{u}) extends CompleteLatticeHom A B where
  /-- The map commutes with `◇`. -/
  map_dia : ∀ a, toFun (A.dia a) = B.dia (toFun a)

/-- Homomorphisms of complete modal algebras are equal if they agree at every element. -/
@[ext]
theorem Hom.ext {A B : CompleteModalAlg.{u}} {f g : Hom A B}
    (h : ∀ a, f.toCompleteLatticeHom a = g.toCompleteLatticeHom a) : f = g := by
  cases f
  cases g
  congr
  exact CompleteLatticeHom.ext h

/-- These algebras and their homomorphisms form a category. -/
instance : Category CompleteModalAlg.{u} where
  Hom := Hom
  id A := ⟨.id A, fun _ => rfl⟩
  comp f g := ⟨g.toCompleteLatticeHom.comp f.toCompleteLatticeHom, fun a =>
    (congrArg g.toCompleteLatticeHom (f.map_dia a)).trans (g.map_dia _)⟩

/-- An operator that preserves all joins is an operator of a modal algebra. -/
def toModalAlg (A : CompleteModalAlg.{u}) : ModalAlg.{u} where
  carrier := A
  dia := A.dia
  dia_bot := by simpa using A.dia_sSup ∅
  dia_sup a b := by simpa [Set.image_pair] using A.dia_sSup {a, b}

/-- An order isomorphism that commutes with `◇` is an isomorphism of the category. -/
def isoOfOrderIso {A B : CompleteModalAlg.{u}} (e : A ≃o B)
    (h : ∀ a, e (A.dia a) = B.dia (e a)) : A ≅ B where
  hom := { toFun := e, map_sInf' := map_sInf e, map_sSup' := map_sSup e, map_dia := h }
  inv :=
    { toFun := e.symm
      map_sInf' := map_sInf e.symm
      map_sSup' := map_sSup e.symm
      map_dia := fun b => by
        rw [e.symm_apply_eq, h, e.apply_symm_apply] }
  hom_inv_id := Hom.ext fun a => e.symm_apply_apply a
  inv_hom_id := Hom.ext fun b => e.apply_symm_apply b

/-- The frame of an algebra: the worlds are the atoms, and `a` sees `b` when `a ≤ ◇b`. -/
def atomFrame (A : CompleteModalAlg.{u}) : KripkeFrame.{u} :=
  .of (World := {a : A // IsAtom a}) ⟨fun a b => a.1 ≤ A.dia b.1⟩

/-- An atom is below `◇x` exactly when it sees, in the frame of atoms, an atom below `x`. -/
theorem le_dia_iff (A : CompleteModalAlg.{u}) {a x : A} (ha : IsAtom a) :
    a ≤ A.dia x ↔ ∃ b, IsAtom b ∧ a ≤ A.dia b ∧ b ≤ x := by
  have hx : x = sSup {b | IsAtom b ∧ b ≤ x} := (sSup_atoms_le_eq x).symm
  constructor
  · intro h
    rw [hx, A.dia_sSup, ha.le_sSup] at h
    obtain ⟨_, ⟨b, ⟨hb, hbx⟩, rfl⟩, h⟩ := h
    exact ⟨b, hb, h, hbx⟩
  · rintro ⟨b, hb, h, hbx⟩
    rw [hx, A.dia_sSup]
    exact h.trans (le_sSup ⟨b, ⟨hb, hbx⟩, rfl⟩)

end CompleteModalAlg

open CompleteModalAlg

/-- The functor that forgets completeness. -/
def forgetComplete : CompleteModalAlg.{u} ⥤ ModalAlg.{u} where
  obj := toModalAlg
  map f := { f.toCompleteLatticeHom.toBoundedLatticeHom with map_dia := f.map_dia }

/-- The algebra of all sets of worlds of a frame. -/
def setCompleteAlgebra (X : KripkeFrame.{u}) : CompleteModalAlg.{u} where
  carrier := Set X.World
  dia := diaSet X.frame
  dia_sSup := diaSet_sUnion X.frame

/-- The functor from frames, with reversed arrows, to complete atomic algebras. A bounded morphism
is sent to the map that takes preimages. -/
def powerAlgebra : KripkeFrame.{u}ᵒᵖ ⥤ CompleteModalAlg.{u} where
  obj X := setCompleteAlgebra X.unop
  map f :=
    { CompleteLatticeHom.setPreimage f.unop.toFun with
      map_dia := (preimage_diaSet_iff f.unop.toFun).mpr ⟨f.unop.forth, f.unop.back⟩ }

/-- Without completeness, this functor is the complex algebra functor. -/
def powerAlgebraForget : powerAlgebra.{u} ⋙ forgetComplete ≅ complexAlgebra :=
  Iso.refl _

instance powerAlgebra_faithful : powerAlgebra.{u}.Faithful :=
  have : (powerAlgebra.{u} ⋙ forgetComplete).Faithful := complexAlgebra_faithful
  Functor.Faithful.of_comp powerAlgebra forgetComplete

/-- A map between power sets that preserves all unions and intersections takes preimages under a
map of the underlying types. -/
theorem exists_eq_preimage {World World' : Type u}
    (k : CompleteLatticeHom (Set World') (Set World)) :
    ∃ f : World → World', ∀ A, k A = f ⁻¹' A := by
  have h (w : World) : ∃ w', w ∈ k {w'} := by
    have hw : w ∈ k (sSup (Set.range fun w' => {w'})) := by
      rw [show sSup (Set.range fun w' : World' => ({w'} : Set World')) = ⊤ from
        Set.eq_univ_of_forall fun w' => ⟨{w'}, ⟨w', rfl⟩, rfl⟩, map_top]
      trivial
    rw [map_sSup] at hw
    obtain ⟨_, ⟨_, ⟨w', rfl⟩, rfl⟩, hw⟩ := hw
    exact ⟨w', hw⟩
  choose f hf using h
  refine ⟨f, fun A => Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · by_contra hn
    have : w ∈ k ({f w} ⊓ A) := by
      rw [map_inf]
      exact ⟨hf w, hw⟩
    rw [show ({f w} : Set World') ⊓ A = ⊥ from Set.singleton_inter_eq_empty.mpr hn,
      map_bot] at this
    exact this
  · have h : k {f w} ⊆ k A := OrderHomClass.mono k (Set.singleton_subset_iff.mpr hw)
    exact h (hf w)

/-- Every homomorphism that preserves arbitrary joins comes from a bounded morphism. -/
instance powerAlgebra_full : powerAlgebra.{u}.Full where
  map_surjective {X Y} k := by
    let k' : Hom (setCompleteAlgebra X.unop) (setCompleteAlgebra Y.unop) := k
    obtain ⟨f, hf⟩ := exists_eq_preimage (World := Y.unop.World) (World' := X.unop.World)
      k'.toCompleteLatticeHom
    have h := (preimage_diaSet_iff (F := Y.unop.frame) (G := X.unop.frame) f).mp fun A =>
      (hf _).symm.trans ((k'.map_dia A).trans (congrArg (diaSet Y.unop.frame) (hf A)))
    exact ⟨Quiver.Hom.op (KripkeFrame.ofHom ⟨f, h.1, h.2⟩), Hom.ext fun A => (hf A).symm⟩

/-- Every algebra is isomorphic to the algebra of its frame of atoms. An element corresponds to the
set of the atoms below it. -/
def atomFrameIso (A : CompleteModalAlg.{u}) : A ≅ setCompleteAlgebra A.atomFrame :=
  isoOfOrderIso (B := setCompleteAlgebra A.atomFrame) CompleteAtomicBooleanAlgebra.toSetOfIsAtom
    fun _ => Set.ext fun a => (A.le_dia_iff a.2).trans
      ⟨fun ⟨b, hb, h, hbx⟩ => ⟨⟨b, hb⟩, h, hbx⟩, fun ⟨b, h, hbx⟩ => ⟨b.1, b.2, h, hbx⟩⟩

instance powerAlgebra_essSurj : powerAlgebra.{u}.EssSurj where
  mem_essImage A := ⟨op A.atomFrame, ⟨(atomFrameIso A).symm⟩⟩

instance : powerAlgebra.{u}.IsEquivalence where

/-- **Thomason duality.** Frames with bounded morphisms are dual to the complete atomic Boolean
algebras with an operator that preserves all joins. -/
noncomputable def thomasonDuality : KripkeFrame.{u}ᵒᵖ ≌ CompleteModalAlg.{u} :=
  powerAlgebra.asEquivalence

/-- The functor of the duality is the one that takes the algebra of all sets of worlds. -/
theorem thomasonDuality_functor : thomasonDuality.{u}.functor = powerAlgebra := rfl

/-- The inverse functor of the duality sends an algebra to its frame of atoms, up to isomorphism. -/
theorem nonempty_inverse_obj_iso (A : CompleteModalAlg.{u}) :
    Nonempty (thomasonDuality.inverse.obj A ≅ op A.atomFrame) :=
  ⟨powerAlgebra.preimageIso ((thomasonDuality.counitIso.app A).trans (atomFrameIso A))⟩

/-- Two frames are isomorphic exactly when their algebras are. -/
theorem nonempty_iso_iff (X Y : KripkeFrame.{u}) :
    Nonempty (X ≅ Y) ↔ Nonempty (setCompleteAlgebra X ≅ setCompleteAlgebra Y) :=
  ⟨fun ⟨e⟩ => ⟨powerAlgebra.mapIso e.symm.op⟩,
    fun ⟨e⟩ => ⟨(powerAlgebra.preimageIso (X := op X) (Y := op Y) e).unop.symm⟩⟩

/-- Every frame is isomorphic to the frame of atoms of its algebra. -/
theorem nonempty_iso_atomFrame (X : KripkeFrame.{u}) :
    Nonempty (X ≅ (setCompleteAlgebra X).atomFrame) :=
  (nonempty_iso_iff _ _).mpr ⟨atomFrameIso _⟩

end KripkeCategories
