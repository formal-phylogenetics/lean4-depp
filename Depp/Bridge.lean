module

public import Depp.Defs
public import Phylogenetics.Tree.Splits

/-!
# The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `Depp.Defs`, in the namespace
`DeppChallenge`, which import only Mathlib. The library uses the definitions of `Phylogenetics` for
trees, which have the same text, and those of `Depp.Defs` for the rest. This module proves that the
two agree.
-/

@[expose] public noncomputable section

namespace DeppChallenge

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) :
    IsHierarchy H ↔ Phylogenetics.IsHierarchy H := Iff.rfl

theorem isBinaryHierarchy_iff (H : Finset (Finset X)) :
    IsBinaryHierarchy H ↔ Phylogenetics.IsBinaryHierarchy H := Iff.rfl

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq (H : Finset (Finset X)) : unroot H = Phylogenetics.unroot H := rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) :
    IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T := Iff.rfl

end DeppChallenge
