/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import KripkeCategories
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Worked examples. -/

namespace KripkeCategoriesTest.Examples

open CategoryTheory Limits Opposite
open KripkeCategories
open ModalLogic (Frame Formula Valid Holds)

/-- The natural numbers, where `n` sees `n + 1`. -/
def successor : Frame ℕ := ⟨fun n m => m = n + 1⟩

/-- One world that sees itself. -/
def loop : Frame Unit := ⟨fun _ _ => True⟩

/-- One world without successors. -/
def dead : Frame Unit := ⟨fun _ _ => False⟩

/-- Two worlds, of which the first sees the second. -/
def step : Frame Bool := ⟨fun w v => w = false ∧ v = true⟩

/-- Two worlds that see each other, but not themselves. -/
def swap : Frame Bool := ⟨fun w v => v = !w⟩

/-! 1. The natural numbers are mapped onto the reflexive world. -/

/-- The unique map. -/
def collapse : BoundedMorphism successor loop where
  toFun _ := ()
  forth _ := trivial
  back {n _} _ := ⟨n + 1, rfl, rfl⟩

/-! 2. So irreflexivity is not the class of the frames of any set of formulas: the first frame is
irreflexive, and its image is not. -/

example (Γ : Set (Formula ℕ)) :
    ¬ ∀ {W : Type} (F : Frame W), (∀ φ ∈ Γ, Valid F φ) ↔ ∀ w, ¬ F.access w w := by
  intro h
  refine (h loop).mp (fun φ hφ => ?_) () trivial
  exact valid_of_surjective collapse (fun _ => ⟨0, rfl⟩)
    ((h successor).mpr (fun n => (Nat.succ_ne_self n).symm) φ hφ)

/-! 3. The dead end is a generated subframe of the frame with one step, and the first world is not.
-/

example : IsGenerated step {true} := by
  rintro w v rfl ⟨h, -⟩
  exact Bool.noConfusion h

example : ¬ IsGenerated step {false} := fun h =>
  Bool.noConfusion (h (w := false) (v := true) rfl ⟨rfl, rfl⟩)

/-! 4. So seriality fails on the frame with one step, since it fails on the dead end. -/

example : ¬ Valid step (.imp (.box (.atom ())) (.diamond (.atom ()))) := by
  intro h
  have hS : IsGenerated step {true} := by
    rintro w v rfl ⟨h, -⟩
    exact Bool.noConfusion h
  obtain ⟨v, ⟨hv, -⟩, -⟩ := valid_subframe hS h (fun _ _ => True) ⟨true, rfl⟩ fun v _ => trivial
  exact Bool.noConfusion hv

/-! 5. Validity on a disjoint union is validity on the parts. Hence the frames of a set of formulas
never are the frames in which some world sees every world. -/

example (Γ : Set (Formula ℕ)) :
    ¬ ∀ {W : Type} (F : Frame W), (∀ φ ∈ Γ, Valid F φ) ↔ ∃ w, ∀ v, F.access w v := by
  intro h
  obtain ⟨⟨i, w⟩, hw⟩ := (h (disjointUnion fun _ : Bool => loop)).mp fun φ hφ =>
    valid_disjointUnion_iff.mpr fun _ => (h loop).mpr ⟨(), fun _ => trivial⟩ φ hφ
  obtain ⟨v, -, hv⟩ := disjointUnion_access_iff.mp (hw ⟨!i, ()⟩)
  have : i = !i := congrArg Sigma.fst hv
  cases i <;> exact Bool.noConfusion this

/-! 6. The two worlds that see each other are mapped onto the loop, but the loop has no morphism
back. -/

example : Nonempty (BoundedMorphism swap loop) :=
  ⟨⟨fun _ => (), fun _ => trivial, fun {w _} _ => ⟨!w, rfl, rfl⟩⟩⟩

example : IsEmpty (BoundedMorphism loop swap) :=
  ⟨fun f => by
    have : f () = !(f ()) := f.forth (w := ()) (v := ()) trivial
    generalize f () = b at this
    cases b <;> exact Bool.noConfusion this⟩

/-! 7. The category has coproducts, and a coproduct has the validities common to its parts. -/

noncomputable example (X : Bool → KripkeFrame.{0}) :
    (∐ X) ≅ .of (disjointUnion fun i => (X i).frame) :=
  (coproductIsCoproduct X).coconePointUniqueUpToIso (isColimitDisjointUnion X)

/-! 8. The exchange of the two worlds is an isomorphism of `swap` with itself. -/

example : IsIso (KripkeFrame.ofHom
    (⟨not, fun h => congrArg not h, fun {w _} h => ⟨!w, rfl, h.symm⟩⟩ :
      BoundedMorphism swap swap)) :=
  (KripkeFrame.isIso_iff_bijective _).mpr (Function.Involutive.bijective Bool.not_not)

/-! 9. In the algebra of the frame with one step, `◇⊤` is the set of the first world, and `◇◇⊤` is
empty. -/

example : diaSet step Set.univ = {false} :=
  Set.ext fun _ => ⟨fun ⟨_, h, _⟩ => h.1, fun h => ⟨true, ⟨h, rfl⟩, trivial⟩⟩

example : diaSet step (diaSet step Set.univ) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _, h', _⟩ => Bool.noConfusion (h.2.symm.trans h'.1)

/-! 10. The two-element algebra with `◇ = id` is the algebra of the reflexive world, up to
isomorphism. Its frame of atoms has one world, which sees itself. -/

/-- The algebra of truth values with the identity as operator. -/
def truthValues : CompleteModalAlg.{0} where
  carrier := Prop
  dia a := a
  dia_sSup S := by simp

example (a : truthValues.atomFrame.World) : truthValues.atomFrame.frame.access a a :=
  le_refl a.1

example (a b : truthValues.atomFrame.World) : a = b := by
  have h (a : truthValues.atomFrame.World) : a.1 = True :=
    eq_true (of_not_not fun hn => a.2.1 (eq_false hn))
  exact Subtype.ext ((h a).trans (h b).symm)

/-! 11. The duality on morphisms: a homomorphism of the algebras of sets gives a bounded morphism in
the other direction. -/

noncomputable example (X Y : KripkeFrame.{0})
    (k : powerAlgebra.obj (op X) ⟶ powerAlgebra.obj (op Y)) : BoundedMorphism Y.frame X.frame :=
  (powerAlgebra.preimage k).unop

/-! 12. The frame of atoms of the algebra of a frame is that frame. -/

example : Nonempty (KripkeFrame.of swap ≅ (setCompleteAlgebra (.of swap)).atomFrame) :=
  nonempty_iso_atomFrame _

end KripkeCategoriesTest.Examples
