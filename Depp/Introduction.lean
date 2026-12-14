module

public import Phylogenetics.Tree.Splits

/-!
# Introduction

DEPP, introduction (p. 19), on the methods of Zou et al. (2020) and Suvorov et al. (2020): "for
every four species (a quartet), classify the input data to one of the three possible quartet
topologies".

* `three_quartet_topologies` (`intro:three-quartets`): four taxa have exactly three resolved
  (unrooted, binary) quartet trees.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics

/-- **Three quartet topologies** (`intro:three-quartets`, p. 19): a set of four taxa has exactly
three resolved quartet trees, `ab|cd`, `ac|bd` and `ad|bc`. -/
theorem three_quartet_topologies {X : Type*} [Fintype X] [DecidableEq X] {q : Finset X}
    (hq : q.card = 4) : (treesOn q).card = 3 :=
  card_treesOn hq

end Depp
