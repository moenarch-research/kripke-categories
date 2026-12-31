# kripke-categories

[![CI](https://github.com/moenarch-research/kripke-categories/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/kripke-categories/actions/workflows/ci.yml)

The category of Kripke frames and bounded morphisms, and its duality with complete atomic Boolean algebras with an operator that preserves all joins, in Lean 4 on top of Mathlib and [modal-logic](https://github.com/moenarch-research/modal-logic).

**[Tour with examples](https://moenarch-research.github.io/kripke-categories/)** · [all definitions and theorems](https://moenarch-research.github.io/kripke-categories/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`KripkeCategories.BoundedMorphism`](KripkeCategories/BoundedMorphism.lean) | bounded morphisms preserve truth; images, generated subframes and disjoint unions preserve validity |
| [`KripkeCategories.FrameCategory`](KripkeCategories/FrameCategory.lean) | the category of frames; disjoint unions are its coproducts; isomorphisms; the category with monotone maps, and the forgetful functor, which is not full |
| [`KripkeCategories.ComplexAlgebra`](KripkeCategories/ComplexAlgebra.lean) | modal algebras and the complex algebra functor, which is faithful but not full; validity on a frame is validity in its algebra |
| [`KripkeCategories.Duality`](KripkeCategories/Duality.lean) | Thomason duality between frames and complete atomic Boolean algebras with an operator that preserves all joins |

The categories, functors and the equivalence are those of Mathlib’s `CategoryTheory`.

For example:

```lean
noncomputable def thomasonDuality : KripkeFrame.{u}ᵒᵖ ≌ CompleteModalAlg.{u} :=
  powerAlgebra.asEquivalence
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "KripkeCategories"
git = "https://github.com/moenarch-research/kripke-categories"
rev = "v0.2.0"
```

Then `import KripkeCategories`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Missing are:

* the representation theorem of Jónsson and Tarski, ultrafilter extensions, and the duality of modal algebras with descriptive frames;
* the Goldblatt–Thomason theorem;
* limits of frames, coequalizers, and a description of the epimorphisms and monomorphisms.

There is one operator. Operators with several arguments, and frames with several relations, are not covered.

## Related work

* [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) contains *Relational Dualities and Bisimulation* (arXiv 2605.06533). It proves Thomason duality too, and goes further on the side of the maps: a weak duality for maps that only preserve arrows, and a duality for bisimulations.
* The library [formal-papers](https://github.com/google-deepmind/formal-papers) of the same project has bounded morphisms, generated subframes and disjoint unions without categories, and what is missing here: ultrafilter extensions, the representation theorem of Jónsson and Tarski, and the Goldblatt–Thomason theorem.
* [linglib](https://github.com/linglib-community/linglib) characterizes bounded morphisms by the fact that they commute with necessity, and treats bisimulations.

This library connects the constructions with Mathlib’s categories: disjoint unions as coproducts, isomorphisms as bijective bounded morphisms, and the failure of a duality for algebra maps that preserve only finite joins.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* B. Jónsson and A. Tarski, *Boolean algebras with operators, part I*, American Journal of Mathematics 73, 1951
* K. Segerberg, *An Essay in Classical Modal Logic*, 1971
* S. K. Thomason, *Categories of frames for modal logic*, The Journal of Symbolic Logic 40, 1975
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
