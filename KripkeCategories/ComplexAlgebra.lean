/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import KripkeCategories.FrameCategory
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Complex algebras

A modal algebra is a Boolean algebra with an operator `◇` that preserves falsity and binary joins.
These are the Boolean algebras with one unary operator of Jónsson and Tarski. The complex algebra
of a frame is the algebra of its sets of worlds, where `◇A` is the set of the worlds that see a
world in `A`. Taking preimages makes this a functor from frames to modal algebras that reverses
arrows.

Formulas can be evaluated in any modal algebra. In a complex algebra the value of a formula is the
set of the worlds at which it is true.

## Main definitions

* `KripkeCategories.ModalAlg`: the category of modal algebras.
* `KripkeCategories.complexAlgebra`: the functor.
* `KripkeCategories.ModalAlg.eval`: evaluation of formulas.

## Main statements

* `KripkeCategories.valid_iff_forall_eval_eq_top`: validity on a frame is validity in its complex
  algebra.
* `KripkeCategories.complexAlgebra_faithful`, `KripkeCategories.complexAlgebra_not_full`: the
  functor is faithful, but not full. A homomorphism of modal algebras need not preserve infinite
  joins.

## References

* B. Jónsson and A. Tarski, *Boolean algebras with operators, part I*, American Journal of
  Mathematics 73, 1951
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001, chapter 5
-/

@[expose] public section

universe u v

namespace KripkeCategories

open CategoryTheory Opposite
open ModalLogic (Frame Formula Valuation Holds Valid)

/-! ### Modal algebras -/

/-- A Boolean algebra with an operator that preserves `⊥` and binary joins. -/
structure ModalAlg : Type (u + 1) where
  /-- The elements. -/
  carrier : Type u
  /-- The Boolean structure. -/
  [str : BooleanAlgebra carrier]
  /-- The operator `◇`. -/
  dia : carrier → carrier
  /-- `◇⊥ = ⊥`. -/
  dia_bot : dia ⊥ = ⊥
  /-- `◇(a ⊔ b) = ◇a ⊔ ◇b`. -/
  dia_sup : ∀ a b, dia (a ⊔ b) = dia a ⊔ dia b

namespace ModalAlg

attribute [instance] str

instance : CoeSort ModalAlg.{u} (Type u) := ⟨carrier⟩

/-- A homomorphism of Boolean algebras that commutes with `◇`. -/
structure Hom (A B : ModalAlg.{u}) extends BoundedLatticeHom A B where
  /-- The map commutes with `◇`. -/
  map_dia : ∀ a, toFun (A.dia a) = B.dia (toFun a)

/-- Homomorphisms of modal algebras are equal if they agree at every element. -/
@[ext]
theorem Hom.ext {A B : ModalAlg.{u}} {f g : Hom A B}
    (h : ∀ a, f.toBoundedLatticeHom a = g.toBoundedLatticeHom a) : f = g := by
  cases f
  cases g
  congr
  exact BoundedLatticeHom.ext h

/-- Modal algebras and their homomorphisms form a category. -/
instance : Category ModalAlg.{u} where
  Hom := Hom
  id A := ⟨.id A, fun _ => rfl⟩
  comp f g := ⟨g.toBoundedLatticeHom.comp f.toBoundedLatticeHom, fun a =>
    (congrArg g.toBoundedLatticeHom (f.map_dia a)).trans (g.map_dia _)⟩

/-- The value of a modal formula in a modal algebra, for given values of the atoms. The box is
`¬◇¬`. -/
def eval {Atom : Type v} (A : ModalAlg.{u}) (x : Atom → A) : Formula Atom → A
  | .atom a => x a
  | .falsum => ⊥
  | .imp φ ψ => (eval A x φ)ᶜ ⊔ eval A x ψ
  | .box φ => (A.dia (eval A x φ)ᶜ)ᶜ
  | .diamond φ => A.dia (eval A x φ)

/-- Homomorphisms commute with evaluation. -/
theorem Hom.map_eval {Atom : Type v} {A B : ModalAlg.{u}} (f : Hom A B) (x : Atom → A)
    (φ : Formula Atom) : f.toBoundedLatticeHom (A.eval x φ) =
      B.eval (fun a => f.toBoundedLatticeHom (x a)) φ := by
  have hdia : ∀ a, f.toBoundedLatticeHom (A.dia a) = B.dia (f.toBoundedLatticeHom a) := f.map_dia
  induction φ with
  | atom a => rfl
  | falsum => exact map_bot _
  | imp φ ψ ih₁ ih₂ => simp only [eval, map_sup, map_compl', ih₁, ih₂]
  | box φ ih => simp only [eval, map_compl', hdia, ih]
  | diamond φ ih => simp only [eval, hdia, ih]

end ModalAlg

/-! ### The complex algebra of a frame -/

section Preimages

variable {World World' : Type u}

/-- The worlds that see a world in `A`. -/
def diaSet (F : Frame World) (A : Set World) : Set World := {w | ∃ v, F.access w v ∧ v ∈ A}

/-- A world belongs to `diaSet F A` if and only if it sees a member of `A`. -/
theorem mem_diaSet {F : Frame World} {A : Set World} {w : World} :
    w ∈ diaSet F A ↔ ∃ v, F.access w v ∧ v ∈ A := Iff.rfl

/-- `diaSet` preserves all unions. -/
theorem diaSet_sUnion (F : Frame World) (S : Set (Set World)) :
    diaSet F (⋃₀ S) = ⋃₀ (diaSet F '' S) := by
  ext w
  simp only [mem_diaSet, Set.mem_sUnion, Set.exists_mem_image]
  exact ⟨fun ⟨v, hv, A, hA, h⟩ => ⟨A, hA, v, hv, h⟩, fun ⟨A, hA, v, hv, h⟩ => ⟨v, hv, A, hA, h⟩⟩

/-- **Preimages characterise bounded morphisms.** A map commutes with `diaSet`, by preimages,
exactly when it is a bounded morphism. -/
theorem preimage_diaSet_iff {F : Frame World} {G : Frame World'} (f : World → World') :
    (∀ A, f ⁻¹' diaSet G A = diaSet F (f ⁻¹' A)) ↔
      (∀ {w v}, F.access w v → G.access (f w) (f v)) ∧
        ∀ {w v'}, G.access (f w) v' → ∃ v, F.access w v ∧ f v = v' := by
  constructor
  · refine fun h => ⟨fun {w v} hv => ?_, fun {w v'} hv' => ?_⟩
    · obtain ⟨_, hu, rfl⟩ : w ∈ f ⁻¹' diaSet G {f v} := h {f v} ▸ ⟨v, hv, rfl⟩
      exact hu
    · have : w ∈ f ⁻¹' diaSet G {v'} := ⟨v', hv', rfl⟩
      rwa [h] at this
  · rintro ⟨h₁, h₂⟩ A
    ext w
    constructor
    · rintro ⟨v', hv', hA⟩
      obtain ⟨v, hv, rfl⟩ := h₂ hv'
      exact ⟨v, hv, hA⟩
    · exact fun ⟨v, hv, hA⟩ => ⟨f v, h₁ hv, hA⟩

end Preimages

/-- The modal algebra of the sets of worlds of a frame. -/
def setAlgebra (X : KripkeFrame.{u}) : ModalAlg.{u} where
  carrier := Set X.World
  dia := diaSet X.frame
  dia_bot := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => h
  dia_sup _ _ := Set.ext fun _ =>
    ⟨fun ⟨v, hv, h⟩ => h.imp (fun h => ⟨v, hv, h⟩) fun h => ⟨v, hv, h⟩,
      fun h => h.elim (fun ⟨v, hv, h⟩ => ⟨v, hv, .inl h⟩) fun ⟨v, hv, h⟩ => ⟨v, hv, .inr h⟩⟩

/-- **The complex algebra functor**, from frames with reversed arrows to modal algebras. A bounded
morphism is sent to the map that takes preimages. -/
def complexAlgebra : KripkeFrame.{u}ᵒᵖ ⥤ ModalAlg.{u} where
  obj X := setAlgebra X.unop
  map f :=
    { toFun := fun A => f.unop.toFun ⁻¹' A
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl
      map_dia := (preimage_diaSet_iff f.unop.toFun).mpr ⟨f.unop.forth, f.unop.back⟩ }

/-- The value of a formula in the complex algebra is the set of the worlds at which it is true. -/
theorem eval_setAlgebra {Atom : Type v} (X : KripkeFrame.{u}) (V : Valuation X.World Atom)
    (φ : Formula Atom) :
    (setAlgebra X).eval (fun a => ({w | V w a} : Set X.World)) φ =
      ({w | Holds X.frame V w φ} : Set X.World) := by
  induction φ with
  | atom a => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    exact (congrArg₂ (fun A B : Set X.World => Aᶜ ∪ B) ih₁ ih₂).trans
      (Set.ext fun w => imp_iff_not_or.symm)
  | box φ ih =>
    refine (congrArg (fun A : Set X.World => (diaSet X.frame Aᶜ)ᶜ) ih).trans
      (Set.ext fun w => ?_)
    change (¬ ∃ v, X.frame.access w v ∧ ¬ Holds X.frame V v φ) ↔ ∀ v, X.frame.access w v → _
    simp only [not_exists, not_and, not_not]
  | diamond φ ih => exact congrArg (diaSet X.frame) ih

/-- **Validity on a frame is validity in its complex algebra**: all values of the formula are
`⊤`. -/
theorem valid_iff_forall_eval_eq_top {Atom : Type v} (X : KripkeFrame.{u}) (φ : Formula Atom) :
    Valid X.frame φ ↔ ∀ x : Atom → setAlgebra X, (setAlgebra X).eval x φ = ⊤ := by
  constructor
  · intro h x
    exact (eval_setAlgebra X (fun w a => w ∈ (show Set X.World from x a)) φ).trans
      (Set.eq_univ_of_forall fun w => h _ w)
  · intro h V w
    exact (Set.ext_iff.mp ((eval_setAlgebra X V φ).symm.trans (h _)) w).mpr trivial

/-- The complex algebra functor is faithful: a map is determined by its preimages. -/
instance complexAlgebra_faithful : complexAlgebra.{u}.Faithful where
  map_injective {X Y f g} h := by
    refine Quiver.Hom.unop_inj (BoundedMorphism.ext fun w => ?_)
    have : f.unop.toFun ⁻¹' {g.unop.toFun w} = g.unop.toFun ⁻¹' {g.unop.toFun w} :=
      congrArg (fun k : ModalAlg.Hom (setAlgebra X.unop) (setAlgebra Y.unop) =>
        k.toBoundedLatticeHom ({g.unop.toFun w} : Set _)) h
    exact (Set.ext_iff.mp this w).mpr rfl

/-- **The complex algebra functor is not full.** Between frames in which no world sees any, a
homomorphism into the two-element algebra is an ultrafilter, and one that is not principal is not
given by a map between the worlds. So arbitrary homomorphisms do not suffice for a duality. -/
theorem complexAlgebra_not_full : ¬ complexAlgebra.{u}.Full := by
  intro h
  let X : KripkeFrame.{u} := .of (World := ULift ℕ) ⟨fun _ _ => False⟩
  let Y : KripkeFrame.{u} := .of (World := PUnit) ⟨fun _ _ => False⟩
  let U : Ultrafilter (ULift.{u} ℕ) := Filter.hyperfilter _
  let k : complexAlgebra.obj (op X) ⟶ complexAlgebra.obj (op Y) :=
    { toFun := fun A => ({w | (A : Set (ULift ℕ)) ∈ U} : Set PUnit)
      map_sup' := fun A B => Set.ext fun _ => Ultrafilter.union_mem_iff
      map_inf' := fun A B => Set.ext fun _ => Filter.inter_mem_iff
      map_top' := Set.ext fun _ => iff_of_true Filter.univ_mem trivial
      map_bot' := Set.ext fun _ => iff_of_false U.empty_notMem id
      map_dia := fun A => by
        have h₁ : ∀ A, diaSet X.frame A = ∅ := fun A =>
          Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h
        have h₂ : ∀ A, diaSet Y.frame A = ∅ := fun A =>
          Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h
        refine Eq.trans (Set.eq_empty_of_forall_notMem fun _ hA => ?_) (h₂ _).symm
        exact U.empty_notMem (h₁ A ▸ hA) }
  obtain ⟨f, hf⟩ := complexAlgebra.map_surjective k
  let n : ULift.{u} ℕ := f.unop.toFun PUnit.unit
  have hn : f.unop.toFun ⁻¹' {n} = ({w | {n} ∈ U} : Set PUnit) :=
    congrArg (fun k : ModalAlg.Hom (setAlgebra X) (setAlgebra Y) =>
      k.toBoundedLatticeHom ({n} : Set (ULift.{u} ℕ))) hf
  have : ({n} : Set (ULift.{u} ℕ)) ∈ U := (Set.ext_iff.mp hn PUnit.unit).mp rfl
  exact (Set.finite_singleton n).notMem_hyperfilter this

end KripkeCategories
