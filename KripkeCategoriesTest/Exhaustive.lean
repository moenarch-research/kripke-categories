/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import KripkeCategories

/-! Exhaustive checks on small frames. The conditions are those of the library, evaluated by their
decision procedures. -/

namespace KripkeCategoriesTest.Exhaustive

open KripkeCategories ModalLogic

/-- The condition of a bounded morphism, for a plain map. -/
def IsBounded {W W' : Type} (F : Frame W) (G : Frame W') (f : W → W') : Prop :=
  (∀ w v, F.access w v → G.access (f w) (f v)) ∧
    ∀ w v', G.access (f w) v' → ∃ v, F.access w v ∧ f v = v'

theorem isBounded_iff {W W' : Type} (F : Frame W) (G : Frame W') (f : W → W') :
    IsBounded F G f ↔ ∃ g : BoundedMorphism F G, ⇑g = f :=
  ⟨fun h => ⟨⟨f, h.1 _ _, h.2 _ _⟩, rfl⟩,
    fun ⟨g, hg⟩ => hg ▸ ⟨fun _ _ => g.forth, fun _ _ => g.back⟩⟩

/-- The frame on `Fin n` whose accessibility relation is given by the bits of `c`. -/
def frame (n c : ℕ) : Frame (Fin n) := ⟨fun w v => c.testBit (n * w + v) = true⟩

instance (n c : ℕ) : DecidableRel (frame n c).access :=
  fun w v => inferInstanceAs (Decidable (c.testBit (n * w + v) = true))

instance {n m : ℕ} (F : Frame (Fin n)) (G : Frame (Fin m)) [DecidableRel F.access]
    [DecidableRel G.access] (f : Fin n → Fin m) : Decidable (IsBounded F G f) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Truth at a world of a finite frame can be decided. -/
instance decidableHolds {n : ℕ} (F : Frame (Fin n)) [DecidableRel F.access]
    (V : Valuation (Fin n) Unit) [∀ w a, Decidable (V w a)] :
    (φ : Formula Unit) → (w : Fin n) → Decidable (Holds F V w φ)
  | .atom a, w => inferInstanceAs (Decidable (V w a))
  | .falsum, _ => inferInstanceAs (Decidable False)
  | .imp φ ψ, w =>
    have := decidableHolds F V φ w
    have := decidableHolds F V ψ w
    inferInstanceAs (Decidable (Holds F V w φ → Holds F V w ψ))
  | .box φ, w =>
    have := decidableHolds F V φ
    inferInstanceAs (Decidable (∀ v, F.access w v → Holds F V v φ))
  | .diamond φ, w =>
    have := decidableHolds F V φ
    inferInstanceAs (Decidable (∃ v, F.access w v ∧ Holds F V v φ))

/-- Validity on the frame with number `c`, as a Boolean value. -/
def validB (n c : ℕ) (φ : Formula Unit) : Bool :=
  decide (∀ (V : Fin n → Bool) (w : Fin n), Holds (frame n c) (fun w _ => V w = true) w φ)

/-- All maps from `Fin n` to `Fin m`. -/
def maps (n m : ℕ) : List (Fin n → Fin m) :=
  (List.range (m ^ n)).filterMap fun c =>
    if h : 0 < m then some fun i => ⟨c / m ^ (i : ℕ) % m, Nat.mod_lt _ h⟩ else none

/-- The atom. -/
abbrev p : Formula Unit := .atom ()

/-- Axioms of well-known modal logics, and two formulas on dead ends. -/
def samples : List (Formula Unit) :=
  [.imp (.box p) p, .imp (.box p) (.diamond p), .imp (.box p) (.box (.box p)),
    .imp p (.box (.diamond p)), .imp (.diamond p) (.box (.diamond p)), .imp (.diamond p) (.box p),
    .imp (.box (.imp (.box p) p)) (.box p), .box .falsum, .diamond (.imp .falsum .falsum)]

/-! Taking preimages commutes with `◇` exactly for bounded morphisms: all maps from frames with
three worlds to frames with two. -/

/-- Whether taking preimages under `f` commutes with `◇` for all sets of worlds. -/
def commutes {n m : ℕ} (c d : ℕ) (f : Fin n → Fin m) : Bool :=
  decide (∀ (A : Fin m → Bool) (w : Fin n),
    (∃ v', (frame m d).access (f w) v' ∧ A v') ↔ ∃ v, (frame n c).access w v ∧ A (f v))

#guard (List.range 512).all fun c => (List.range 16).all fun d => (maps 3 2).all fun f =>
  commutes c d f == decide (IsBounded (frame 3 c) (frame 2 d) f)

/-! Bounded morphisms preserve and reflect truth. -/

#guard (List.range 512).all fun c => (List.range 16).all fun d => (maps 3 2).all fun f =>
  !decide (IsBounded (frame 3 c) (frame 2 d) f) || samples.all fun φ =>
    decide (∀ (V : Fin 2 → Bool) (w : Fin 3), Holds (frame 2 d) (fun w _ => V w = true) (f w) φ ↔
      Holds (frame 3 c) (fun w _ => V (f w) = true) w φ)

/-! Images under bounded morphisms preserve validity. Images under monotone maps do not, and
neither do maps that are not surjective. -/

/-- Whether validity of all samples is preserved from the frame `c` to the frame `d`. -/
def preserves (n c m d : ℕ) : Bool := samples.all fun φ => !validB n c φ || validB m d φ

/-- Whether the map is surjective. -/
def surjective {n m : ℕ} (f : Fin n → Fin m) : Bool := decide (∀ v, ∃ w, f w = v)

#guard (List.range 512).all fun c => (List.range 16).all fun d => preserves 3 c 2 d ||
  (maps 3 2).all fun f => !(surjective f && decide (IsBounded (frame 3 c) (frame 2 d) f))

#guard (List.range 512).any fun c => (List.range 16).any fun d => !preserves 3 c 2 d &&
  (maps 3 2).any fun f => surjective f &&
    decide (∀ w v, (frame 3 c).access w v → (frame 2 d).access (f w) (f v))

#guard (List.range 16).any fun c => (List.range 16).any fun d => !preserves 2 c 2 d &&
  (maps 2 2).any fun f => decide (IsBounded (frame 2 c) (frame 2 d) f)

/-! The duality on frames with two worlds. The homomorphisms between the algebras of sets are as
many as the bounded morphisms in the other direction. Sets are given by the bits of a number below
4, and maps between the algebras by the bits of a number below 256. -/

/-- The set of the worlds of the frame `c` that see a world in `A`. -/
def dia (c A : ℕ) : ℕ :=
  (List.range 2).foldl (fun s w => if (c >>> (2 * w)) &&& 3 &&& A != 0 then s + 2 ^ w else s) 0

/-- Whether the map `k` is a homomorphism from the algebra of `d` to the algebra of `c`. -/
def isHom (c d k : ℕ) : Bool :=
  let app A := (k >>> (2 * A)) &&& 3
  app 0 == 0 && app 3 == 3 && (List.range 4).all fun A => app (dia d A) == dia c (app A) &&
    (List.range 4).all fun B => app (A ||| B) == app A ||| app B && app (A &&& B) == app A &&& app B

#guard (List.range 16).all fun c => (List.range 16).all fun d =>
  (List.range 256).countP (isHom c d) ==
    (maps 2 2).countP fun f => decide (IsBounded (frame 2 c) (frame 2 d) f)

/-! There are 112 homomorphisms in all, so the last check is not empty. -/

#guard ((List.range 16).map fun c => ((List.range 16).map fun d =>
  (List.range 256).countP (isHom c d)).sum).sum == 112

end KripkeCategoriesTest.Exhaustive
