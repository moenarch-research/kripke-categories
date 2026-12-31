/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import KripkeCategories

/-! The definitions are neither empty nor trivial, and the hypotheses of the main statements are
needed. -/

namespace KripkeCategoriesTest.Sanity

open CategoryTheory Opposite
open KripkeCategories
open ModalLogic (Frame Formula Valid Holds)

/-- One world that sees itself. -/
def loop : Frame Unit := ⟨fun _ _ => True⟩

/-- One world without successors. -/
def dead : Frame Unit := ⟨fun _ _ => False⟩

/-- Two worlds, of which the first sees the second. -/
def step : Frame Bool := ⟨fun w v => w = false ∧ v = true⟩

/-- Seriality, as a formula. -/
abbrev serial : Formula Unit := .imp (.box (.atom ())) (.diamond (.atom ()))

/-! Bounded morphisms: both conditions exclude maps. -/

example : IsEmpty (BoundedMorphism dead loop) :=
  ⟨fun f => (f.back (w := ()) (v' := ()) trivial).elim fun _ h => h.1⟩

example : IsEmpty (BoundedMorphism loop dead) := ⟨fun f => f.forth (w := ()) (v := ()) trivial⟩

/-- The dead end is mapped to the second world. -/
def intoStep : BoundedMorphism dead step where
  toFun _ := true
  forth h := h.elim
  back h := Bool.noConfusion h.1

/-! Images preserve validity only when the map is onto: `□⊥` is valid on the dead end, but not on
the frame with one step. -/

example : Valid dead (.box (.falsum : Formula Unit)) := fun _ _ _ h => h.elim

example : ¬ Valid step (.box (.falsum : Formula Unit)) := fun h =>
  h (fun _ _ => True) false true ⟨rfl, rfl⟩

/-! The converse of `valid_of_surjective` fails: seriality is valid on the loop, and so it is on
every frame with a map to it, but transitivity is valid on the loop and not on the natural numbers.
-/

/-- The natural numbers, where `n` sees `n + 1`. -/
def successor : Frame ℕ := ⟨fun n m => m = n + 1⟩

example : Function.Surjective (⟨fun _ => (), fun _ => trivial, fun {n _} _ => ⟨n + 1, rfl, rfl⟩⟩ :
    BoundedMorphism successor loop) := fun _ => ⟨0, rfl⟩

example : Valid loop (.imp (.box (.atom ())) (.box (.box (.atom ()))) : Formula Unit) :=
  fun _ _ h _ _ _ _ => h () trivial

example : ¬ Valid successor (.imp (.box (.atom ())) (.box (.box (.atom ()))) : Formula Unit) :=
  fun h => Nat.succ_ne_self 1 (h (fun n _ => n = 1) 0 (fun _ h => h) 1 rfl 2 rfl)

/-! Validity on a set of worlds that is not generated: seriality is valid on the generated subframes
of a serial frame, but not on its other subframes. -/

/-- Two worlds, both of which see only the second. -/
def toEnd : Frame Bool := ⟨fun _ v => v = true⟩

example : Valid toEnd serial := fun _ _ h => ⟨true, rfl, h true rfl⟩

example : ¬ Valid (subframe toEnd {false}) serial := fun h => by
  obtain ⟨v, hv, -⟩ := h (fun _ _ => True) ⟨false, rfl⟩ fun _ _ => trivial
  exact Bool.noConfusion (hv.symm.trans v.2)

/-! A generated set is not only the empty set or the whole frame. -/

example : generatedBy step true = {true} := by
  have h : IsGenerated step {true} := by
    rintro w v rfl ⟨h, -⟩
    exact Bool.noConfusion h
  exact Set.Subset.antisymm (generatedBy_subset h rfl) (Set.singleton_subset_iff.mpr .refl)

/-! The disjoint union has no steps between its parts. -/

example : ¬ (disjointUnion fun _ : Bool => loop).access ⟨false, ()⟩ ⟨true, ()⟩ := fun h => by
  obtain ⟨_, -, h⟩ := disjointUnion_access_iff.mp h
  exact Bool.noConfusion (congrArg Sigma.fst h)

example : (disjointUnion fun _ : Bool => loop).access ⟨false, ()⟩ ⟨false, ()⟩ := .intro trivial

/-! A bijective map that preserves accessibility is not an isomorphism: the back condition is what
makes `isIso_iff_bijective` true. -/

example : ∃ f : RelationalFrame.of dead ⟶ .of loop, Function.Bijective f.toFun ∧ ¬ IsIso f :=
  ⟨⟨fun w => w, fun h => h.elim⟩, Function.bijective_id, fun ⟨g, _, _⟩ =>
    g.forth (w := ()) (v := ()) trivial⟩

/-! The functor `forgetBack` keeps the arrows between worlds, with their direction, and the map. In
the image there are more morphisms: the constant map from the dead end to the first world of `step`
preserves accessibility and is no bounded morphism. -/

example : (forgetBack.obj (.of step)).frame.access false true ∧
    ¬ (forgetBack.obj (.of step)).frame.access true false ∧
    (forgetBack.map (KripkeFrame.ofHom intoStep)).toFun () = true :=
  ⟨⟨rfl, rfl⟩, fun h => Bool.noConfusion h.1, rfl⟩

example : ∃ g : forgetBack.obj (.of dead) ⟶ forgetBack.obj (.of step),
    g.toFun () = false ∧ ∀ f : KripkeFrame.of dead ⟶ .of step, forgetBack.map f ≠ g := by
  refine ⟨⟨fun _ => false, fun h => h.elim⟩, rfl, fun f hf => ?_⟩
  have h : (f : BoundedMorphism dead step).toFun () = false :=
    congrFun (congrArg RelationalFrame.Hom.toFun hf) ()
  obtain ⟨_, h, _⟩ := BoundedMorphism.back (F := dead) (G := step) f (w := ()) (v' := true)
    ⟨h, rfl⟩
  exact h

/-! The inclusion of a generated subframe, and the inverse of a bijective bounded morphism. -/

theorem isGenerated_true : IsGenerated step {true} := by
  rintro w v rfl ⟨h, -⟩
  exact Bool.noConfusion h

example : isGenerated_true.inclusion.toFun ⟨true, rfl⟩ = true ∧ ¬ IsGenerated step {false} :=
  ⟨rfl, fun h => Bool.noConfusion (h (w := false) (v := true) rfl ⟨rfl, rfl⟩)⟩

/-- The numbers modulo 3 in a circle. -/
def circle : Frame (Fin 3) := ⟨fun n m => m = n + 1⟩

/-- The map that moves every number one step on. -/
def turn : BoundedMorphism circle circle where
  toFun n := n + 1
  forth h := congrArg (· + 1) h
  back {n _} h := ⟨n + 1, rfl, Eq.symm h⟩

/-- Its inverse moves one step back. -/
example (h : Function.Bijective turn) : (turn.inverse h) 0 = 2 :=
  h.1 ((Equiv.ofBijective_apply_symm_apply turn h 0).trans (by decide))

/-! `diaSet` is not trivial, and need not preserve intersections. -/

/-- One world that sees both truth values. -/
def fork : Frame (Option Bool) := ⟨fun w v => w = none ∧ v ≠ none⟩

example : none ∈ diaSet fork {some true} ∧ none ∈ diaSet fork {some false} ∧
    none ∉ diaSet fork ({some true} ∩ {some false}) :=
  ⟨⟨some true, ⟨rfl, Option.some_ne_none _⟩, rfl⟩, ⟨some false, ⟨rfl, Option.some_ne_none _⟩, rfl⟩,
    fun ⟨_, _, h, h'⟩ => Bool.noConfusion (Option.some.inj (h.symm.trans h'))⟩

/-! Evaluation in an algebra that is not complete makes sense, and refutes formulas. In the algebra
of truth values with `◇a = ⊥`, the formula `◇⊤` has the value `⊥`. -/

/-- The truth values with the constant operator. -/
def noSuccessor : ModalAlg.{0} where
  carrier := Prop
  dia _ := False
  dia_bot := rfl
  dia_sup _ _ := (or_self False).symm

example : noSuccessor.eval (fun _ : Unit => (True : Prop)) (.diamond (.atom ())) = (False : Prop) :=
  rfl

/-! The two parts of the contrast: with all joins preserved the functor is full, without it is
not. -/

example : powerAlgebra.{0}.Full ∧ ¬ complexAlgebra.{0}.Full :=
  ⟨inferInstance, complexAlgebra_not_full⟩

/-! The two functors to algebras send a frame to the same operator on the same sets, and the
isomorphism between them moves no set. -/

example (X : KripkeFrame.{0}) (A : Set X.World) :
    (powerAlgebraForget.hom.app (op X)).toBoundedLatticeHom A = A ∧
      (forgetComplete.obj (setCompleteAlgebra X)).dia A = {w | ∃ v ∈ A, X.frame.access w v} :=
  ⟨rfl, Set.ext fun _ => exists_congr fun _ => and_comm⟩

/-- So the functor that forgets completeness is the one that is not full. -/
example : ¬ forgetComplete.{0}.Full := fun _ =>
  complexAlgebra_not_full (Functor.Full.of_iso powerAlgebraForget)

/-! The class of Mathlib that is used for the algebras of the duality consists of the complete
Boolean algebras that are atomic. -/

example (A : Type) [CompleteAtomicBooleanAlgebra A] : IsAtomic A := inferInstance

example (A : Type) [CompleteBooleanAlgebra A] [IsAtomic A] :
    ∃ B : CompleteAtomicBooleanAlgebra A,
      B.toCompleteBooleanAlgebra = ‹CompleteBooleanAlgebra A› :=
  ⟨CompleteBooleanAlgebra.toCompleteAtomicBooleanAlgebra, rfl⟩

/-! The operator matters for the morphisms: if there is one from the algebra of a frame with one
world to that of another, then a step in the first frame gives a step in the second. -/

example (F G : Frame Unit) (k : setCompleteAlgebra (.of F) ⟶ setCompleteAlgebra (.of G))
    (h : F.access () ()) : G.access () () := by
  let k' : powerAlgebra.obj (op (KripkeFrame.of F)) ⟶ powerAlgebra.obj (op (KripkeFrame.of G)) := k
  obtain ⟨f, -⟩ := powerAlgebra.map_surjective k'
  obtain ⟨v, hv, -⟩ := BoundedMorphism.back f.unop (w := ()) (v' := ()) h
  exact hv

/-! The duality is about nonempty categories with more than one object up to isomorphism. -/

example : ¬ Nonempty (KripkeFrame.of loop ≅ .of dead) := fun ⟨e⟩ =>
  BoundedMorphism.forth (F := loop) (G := dead) e.hom (w := ()) (v := ()) trivial

example : ¬ Nonempty (setCompleteAlgebra (.of loop) ≅ setCompleteAlgebra (.of dead)) := fun h =>
  let ⟨e⟩ := (nonempty_iso_iff _ _).mpr h
  BoundedMorphism.forth (F := loop) (G := dead) e.hom (w := ()) (v := ()) trivial

end KripkeCategoriesTest.Sanity
