/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import KripkeCategories

/-!
# The roster and the dial

A hospital works in three shifts: early, late, night, and then early again. One can write down all
shifts in a list that never ends, or draw a dial with three marks. A nurse who only works early
shifts can answer every question about their working hours from the dial. “Shall I be free in the
next two shifts?” “When do I work again?” The endless list says nothing more.

But not every question is of this kind. “Will this shift ever come back?” has a different answer
on the dial and in the list.

This library is about maps like the one from the list to the dial: about the questions whose
answers they keep, and about what these maps look like from the point of view of **category
theory**, which studies things by the maps between them.
-/

namespace KripkeCategoriesTest.Tour

open CategoryTheory Opposite KripkeCategories
open ModalLogic (Frame Formula Valuation Holds Valid)
open ModalLogic.Formula

/-!
# From the list to the dial

A **frame** is a set of worlds with arrows. Here the worlds are shifts, and an arrow leads to the
next shift.

```figure
s0 (0,0) "0" "early"
s1 (0.85,0) "1" "late"
s2 (1.7,0) "2" "night"
s3 (2.55,0) "3" "early"
s4 (3.4,0) "4" "late"
s5 (4.25,0) "…" .plain
s0 -> s1
s1 -> s2
s2 -> s3
s3 -> s4
s4 -> s5
e (0.85,1.3) "early" .accent
l (1.7,1.3) "late" .accent
n (2.55,1.3) "night" .accent
e -> l
l -> n
n -> e .curve
caption: Above, all shifts, with the mark to which each is sent. Below, the dial.
```
-/

inductive Mark | early | late | night

open Mark

def next : Mark → Mark
  | early => late
  | late => night
  | night => early

def shifts : Frame ℕ := ⟨fun n m => m = n + 1⟩

def dial : Frame Mark := ⟨fun a b => b = next a⟩

/-- The mark of each shift. -/
def mark : ℕ → Mark
  | 0 => early
  | n + 1 => next (mark n)

/-!
The map `mark` has two properties. *Forth*: an arrow in the list becomes an arrow on the dial.
*Back*: if an arrow starts on the dial at the mark of a shift, then some arrow in the list starts
at this shift and is sent to it. A map with both is called a **bounded morphism**.
-/

def wind : BoundedMorphism shifts dial where
  toFun := mark
  forth h := congrArg mark h
  back h := ⟨_, rfl, h.symm⟩

/-!
# What the dial can answer

Modal formulas ask about worlds that can be reached along the arrows: `□φ` says that `φ` is true
at all worlds one step ahead, `◇φ` that it is true at some. Such a question has the same answer
before and after a bounded morphism, if the basic facts depend only on the image.
-/

example {World World' Atom : Type} {F : Frame World} {G : Frame World'}
    (f : BoundedMorphism F G) (V : Valuation World' Atom) (w : World)
    (φ : Formula Atom) :
    Holds G V (f w) φ ↔ Holds F (fun w => V (f w)) w φ :=
  f.holds_iff V w φ

/-- The nurse works in the early shift. -/
def work : Valuation Mark Unit := fun a _ => a = early

/-- After work come two free shifts. -/
def rest : Formula Unit :=
  .imp (.atom ()) (conj (.box (neg (.atom ()))) (.box (.box (neg (.atom ())))))

/-- On the dial there are three cases to check. -/
theorem rest_dial (a : Mark) : Holds dial work a rest := by
  rintro h k
  refine k ?_ ?_
  · rintro _ rfl; cases h; exact Mark.noConfusion
  · rintro _ rfl _ rfl; cases h; exact Mark.noConfusion

/-- So it is true at each of the infinitely many shifts. -/
example (n : ℕ) : Holds shifts (fun n => work (mark n)) n rest :=
  (wind.holds_iff work n rest).mp (rest_dial _)

/-!
# Without “back” it goes wrong

Suppose that the hospital closes after three shifts. The list 0, 1, 2 can still be sent to the
marks of the dial, and arrows go to arrows. But the last shift has no next one, and the mark
“night” has. “There is a next shift” is false in the list and true on the dial. No other map
helps, since every mark has an arrow.
-/

def closing : Frame (Fin 3) := ⟨fun a b => b.val = a.val + 1⟩

example : IsEmpty (BoundedMorphism closing dial) :=
  ⟨fun f => by
    obtain ⟨v, hv, -⟩ := f.back (w := 2) (v' := next (f 2)) rfl
    exact absurd (hv ▸ v.isLt : 2 + 1 < 3) (by decide)⟩

/-!
# What no formula can say

A formula is **valid** on a frame if it is true at all worlds, whatever the basic facts are. If a
bounded morphism reaches every world of the second frame, then what is valid on the first is valid
on the second. The map `mark` reaches all three marks. So every formula that is valid for the
endless list is valid on the dial.

In the list no shift ever comes back. On the dial each comes back after three steps. It follows
that no set of modal formulas can say “nothing ever comes back”: it would have to be valid for the
list, hence on the dial, where it is false.
-/

/-- No path leads from a world to itself. -/
def NothingReturns {W : Type} (F : Frame W) : Prop :=
  ∀ w, ¬ Relation.TransGen F.access w w

theorem shifts_nothingReturns : NothingReturns shifts := by
  have later {a b} (h : Relation.TransGen shifts.access a b) : a < b := by
    induction h with
    | single h => exact h ▸ Nat.lt_succ_self _
    | tail _ h ih => exact h ▸ ih.trans (Nat.lt_succ_self _)
  exact fun w h => lt_irrefl w (later h)

theorem mark_surjective : Function.Surjective wind
  | early => ⟨0, rfl⟩
  | late => ⟨1, rfl⟩
  | night => ⟨2, rfl⟩

example (Γ : Set (Formula ℕ)) :
    ¬ ∀ {W : Type} (F : Frame W), (∀ φ ∈ Γ, Valid F φ) ↔ NothingReturns F := by
  intro h
  refine (h dial).mp (fun φ hφ => ?_) early (.tail (.tail (.single rfl) rfl) rfl)
  exact valid_of_surjective wind mark_surjective
    ((h shifts).mpr shifts_nothingReturns φ hφ)

/-!
# Questions travel backwards

The map leads from the list to the dial. Questions go the other way. Take a set of marks, say the
night. It gives a set of shifts: those whose mark is “night”. This is its **preimage**.

For a set `A` of worlds let `◇A`, in Lean `diaSet`, be the set of the worlds that see a world in
`A`. On the dial, `◇` of the night is the late shift. One can first apply `◇` and then take the
preimage, or the other way round. That both ways agree, for all sets, is exactly what it means to
be a bounded morphism.
-/

example : diaSet dial {night} = {late} := by
  ext a
  constructor
  · rintro ⟨_, h, rfl⟩
    cases a <;> first | rfl | cases h
  · rintro rfl
    exact ⟨night, rfl, rfl⟩

example {W W' : Type} {F : Frame W} {G : Frame W'} (f : W → W') :
    (∀ A, f ⁻¹' diaSet G A = diaSet F (f ⁻¹' A)) ↔
      (∀ {w v}, F.access w v → G.access (f w) (f v)) ∧
        ∀ {w v'}, G.access (f w) v' → ∃ v, F.access w v ∧ f v = v' :=
  preimage_diaSet_iff f

/-!
# Two descriptions of the same thing

So a frame can be described in two ways: by its worlds and arrows, or by the algebra of its sets
of worlds, with union, intersection, complement and `◇`. The second description forgets nothing.
The worlds are the smallest non-empty sets, and `a` sees `b` if `{a}` is contained in `◇{b}`.
-/

example :
    Nonempty (KripkeFrame.of dial ≅ (setCompleteAlgebra (.of dial)).atomFrame) :=
  nonempty_iso_atomFrame _

/-!
Thomason's theorem from 1975 says this for all frames and all maps at once. On one side are the
frames with the bounded morphisms. On the other are the complete atomic Boolean algebras with a
`◇` that respects all unions, and the maps that respect everything. The two categories are the
same up to the direction of the arrows. The sign `ᵒᵖ` turns them round, and `≌` is Mathlib's
equivalence of categories.
-/

noncomputable example : KripkeFrame.{0}ᵒᵖ ≌ CompleteModalAlg.{0} := thomasonDuality

/-- Two frames are isomorphic exactly if their algebras are. -/
example (X Y : KripkeFrame.{0}) :
    Nonempty (X ≅ Y) ↔ Nonempty (setCompleteAlgebra X ≅ setCompleteAlgebra Y) :=
  nonempty_iso_iff X Y

/-!
The word “all” in “all unions” matters. A map between two such algebras that respects only the
union of two sets, and complements and `◇`, need not come from a map between the worlds. For the
proof one needs infinitely many worlds and an ultrafilter, that is, a consistent choice for each
set whether it counts as large.
-/

example : ¬ complexAlgebra.{0}.Full := complexAlgebra_not_full

/-!
Constructions with frames also have a place in this picture. If two hospitals are put side by
side, without arrows between them, a formula is valid for both together exactly if it is valid for
each (`valid_disjointUnion_iff`). In the category of frames this is the coproduct
(`isColimitDisjointUnion`).
-/

end KripkeCategoriesTest.Tour
