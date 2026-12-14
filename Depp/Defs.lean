module

public import Mathlib

/-!
# The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Depp/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2). They are
in the namespace `DeppChallenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library uses the
definitions of `Phylogenetics`, which have the same text, and proves that the two agree
(`Depp.Bridge`).

## Conventions

* The taxa form a finite type `X`, with `n = Fintype.card X`.
* A rooted tree on `X` is identified with its *hierarchy*, the set of its clusters (the sets of
  taxa below its nodes): a set of nonempty clusters containing `X` and every singleton, any two of
  which are nested or disjoint. It is *binary* when every cluster with two taxa or more is the union
  of two disjoint clusters. The branch above a cluster `C ≠ X` has length `ℓ C`.
* The path between two taxa `x, y` of a rooted tree consists of the branches above the clusters
  that contain exactly one of them. Its length is `rootedMetric H ℓ x y`, and its number of
  branches is `branchCount H x y`.
* An unrooted tree is identified with the set of the sides of its splits: `unroot H` consists of
  every non-root cluster of `H` and its complement. It is *binary* when it has a rooting in which
  every cluster with two taxa or more has exactly two children. The number of branches between two
  taxa is the number of splits that separate them, `splitCount T x y`.
* DEPP embeds the sequences `s i` of the taxa (any type `α` of sequences) by a map
  `Φ : α → ℝ^k`, and trains it with the loss of Eq. (1), `weightedLoss`, which sums over all
  ordered pairs `(i, j)`. The weight of a pair at distance `0` (the diagonal) is `1 / 0 = 0`,
  Lean's convention, which is the evident reading of the printed sum.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DeppChallenge

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A rooted binary tree on `X`, given by its clusters: a hierarchy in which every cluster with at
least two taxa is the union of two disjoint clusters. -/
def IsBinaryHierarchy (H : Finset (Finset X)) : Prop :=
  IsHierarchy H ∧ ∀ A ∈ H, 2 ≤ #A → ∃ B ∈ H, ∃ C ∈ H, Disjoint B C ∧ B ∪ C = A

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H` strictly
contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The unrooted tree of a rooted tree `H`: the sides of the splits induced by its non-root
clusters. -/
def unroot (H : Finset (Finset X)) : Finset (Finset X) :=
  H.erase univ ∪ (H.erase univ).image compl

/-- A binary unrooted tree on `X`, given by the sides of its splits: it has a binary rooting, in
which every cluster with at least two taxa has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- The path length between the taxa `x` and `y` in the rooted tree `H` with branch lengths `ℓ`:
the total length of the branches above the clusters that contain exactly one of them. -/
def rootedMetric (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (x y : X) : ℝ :=
  ∑ C ∈ H with C ≠ univ ∧ ((x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)), ℓ C

/-- The number of branches between the taxa `x` and `y` in the rooted tree `H`: the clusters
`C ≠ X` that contain exactly one of them. -/
def branchCount (H : Finset (Finset X)) (x y : X) : ℕ :=
  #{C ∈ H | C ≠ univ ∧ ((x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C))}

/-- The number of branches between the taxa `x` and `y` in the unrooted tree `T`, given by the sides
of its splits: the sides that contain `x` and not `y`, one for each split separating them. -/
def splitCount (T : Finset (Finset X)) (x y : X) : ℕ :=
  #{A ∈ T | x ∈ A ∧ y ∉ A}

/-- DEPP's loss, Eq. (1): the squared differences between the Euclidean distances of the embedded
sequences and the square roots of the tree distances, over all ordered pairs of taxa, the pair
`(i, j)` weighted by `1 / d i j`. -/
def weightedLoss {α : Type*} {k : ℕ} (d : X → X → ℝ) (s : X → α)
    (Φ : α → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i, ∑ j, 1 / d i j * (‖Φ (s i) - Φ (s j)‖ - √(d i j)) ^ 2

/-- DEPP's default embedding size for a reference tree with `n` taxa: `2 ^ ⌊½ log₂ (100 n)⌋`. -/
def defaultEmbeddingSize (n : ℕ) : ℕ :=
  2 ^ ⌊(1 / 2 : ℝ) * Real.logb 2 (100 * n)⌋₊

/-- The number `m = n / log^{0.1}(n)` that DEPP sets for its subsampling of a sequence of `n` sites
(p. 21), with the natural logarithm (the paper names no base; the limits below hold in any base).
The paper says that `m` sites are masked; Theorem 2.2.1 of Politis, Romano, Wolf (1999), which
motivates the choice, and the factor `√(m/n)` take `m` to be the number of sites kept, the size of
the subsample, which is the reading here. -/
def subsampleSize (n : ℝ) : ℝ :=
  n / Real.log n ^ (0.1 : ℝ)

end DeppChallenge
-- END SHARED DEFINITIONS
