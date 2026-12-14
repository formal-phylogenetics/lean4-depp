module

public import Depp.Evaluation.Kraft

/-!
# The level of horizontal gene transfer of a query

DEPP, *Evaluation Procedure and Leave-Out Experiments* (p. 23): "for the five nearest species in
the gene tree to the query q (denote them by N5), we compute the sum of their path length (number
of branches) to q in the species tree. Note that this sum can never be less than 17, which is the
value obtained if N5 are the five closest leaves to q in the species tree and the topology is
identical and balanced. We measure HGT as the average path length of N5 above 17; that is,
(−17 + Σ_{i∈N5} e_{q,i})/5 where e_{q,i} is the number of branches from the query q to species i
in the species tree. Thus, 0 means the query is placed in a similar context in the gene tree and
there is no HGT close to that leaf".

The bound needs a binary species tree (in a star tree the sum is `10`). It holds whether the number
of branches is counted in the rooted species tree or in its unrooted tree, for any five taxa other
than `q`. The value `17` is attained only in an unrooted binary tree with exactly six taxa: in a
rooted binary tree, and in an unrooted binary tree with seven taxa or more, the sum is at least
`18`, and `18` is attained. So on the paper's species trees the HGT level is at least `1/5`.

* `hgt_sum_ge_seventeen`, `hgt_sum_ge_seventeen_unrooted` (`eval:hgt-17`): the bound `17`.
* `hgt_sum_eq_seventeen` (`eval:hgt-17`): an unrooted binary tree on six taxa attains it.
* `hgt_sum_ge_eighteen`, `hgt_sum_ge_eighteen_unrooted` (`eval:hgt-18`): the bound `18` in a rooted
  binary tree, and in an unrooted binary tree with at least seven taxa;
  `hgt_sum_eq_eighteen`, `hgt_sum_eq_eighteen_unrooted`: both attained.
* `hgtLevel`, `hgtLevel_nonneg`, `one_fifth_le_hgtLevel` (`eval:hgt-17`, `eval:hgt-18`): the HGT
  level is nonnegative, and at least `1/5` in a rooted species tree.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics
open DeppChallenge (branchCount splitCount)
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tangent line of `e ↦ 2^{-e}` through `e = 3` and `e = 4` lies below it at every natural
number `e`. -/
theorem half_pow_ge (e : ℕ) : (5 - (e : ℝ)) / 16 ≤ (1 / 2 : ℝ) ^ e := by
  rcases Nat.lt_or_ge e 5 with h | h
  · interval_cases e <;> norm_num
  · have h5 : (5 : ℝ) ≤ e := by exact_mod_cast h
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)).trans (by positivity)

omit [Fintype X] [DecidableEq X] in
/-- Five natural numbers `e i` whose weights `2^{-e i}` sum to at most `1/2` sum to at least `17`. -/
theorem seventeen_le_of_sum_half_pow_le {N : Finset X} (hN : N.card = 5) (e : X → ℕ)
    (hK : ∑ i ∈ N, (1 / 2 : ℝ) ^ e i ≤ 1 / 2) : 17 ≤ ∑ i ∈ N, e i := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ N) => half_pow_ge (e i)
  have hs : ∑ i ∈ N, (5 - (e i : ℝ)) / 16 = (25 - ∑ i ∈ N, (e i : ℝ)) / 16 := by
    rw [← sum_div, sum_sub_distrib, sum_const, hN]
    norm_num
  have : (17 : ℝ) ≤ ∑ i ∈ N, (e i : ℝ) := by linarith
  exact_mod_cast this

omit [Fintype X] [DecidableEq X] in
/-- Five natural numbers `e i` whose weights `2^{-e i}` sum to less than `1/2` sum to at least
`18`. -/
theorem eighteen_le_of_sum_half_pow_lt {N : Finset X} (hN : N.card = 5) (e : X → ℕ)
    (hK : ∑ i ∈ N, (1 / 2 : ℝ) ^ e i < 1 / 2) : 18 ≤ ∑ i ∈ N, e i := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ N) => half_pow_ge (e i)
  have hs : ∑ i ∈ N, (5 - (e i : ℝ)) / 16 = (25 - ∑ i ∈ N, (e i : ℝ)) / 16 := by
    rw [← sum_div, sum_sub_distrib, sum_const, hN]
    norm_num
  have : (17 : ℝ) < ∑ i ∈ N, (e i : ℝ) := by linarith
  have h' : 17 < ∑ i ∈ N, e i := by exact_mod_cast this
  omega

/-- Five taxa other than `q`, with `q`, make six: the tree has at least six taxa. -/
theorem six_le_card {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) :
    6 ≤ Fintype.card X := by
  have := card_le_univ (insert q N)
  rw [card_insert_of_notMem hq, hN] at this
  exact this

/-- The weights over five taxa other than `q` are at most those over all the taxa other than
`q`. -/
theorem sum_le_sum_erase {q : X} {N : Finset X} (hq : q ∉ N) (e : X → ℕ) :
    ∑ i ∈ N, (1 / 2 : ℝ) ^ e i ≤ ∑ i ∈ univ.erase q, (1 / 2 : ℝ) ^ e i :=
  sum_le_sum_of_subset_of_nonneg (fun i hi => mem_erase.2 ⟨fun h => hq (h ▸ hi), mem_univ i⟩)
    fun _ _ _ => by positivity

/-- **The sum is at least 17** (`eval:hgt-17`, p. 23), in a rooted binary species tree: for any
five taxa `N` other than the query `q`, the numbers of branches from `q` to them sum to at least
`17`. -/
theorem hgt_sum_ge_seventeen {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H) {q : X}
    {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 17 ≤ ∑ i ∈ N, branchCount H q i :=
  seventeen_le_of_sum_half_pow_le hN _ ((sum_le_sum_erase hq _).trans
    (sum_half_pow_branchCount_lt hH (by have := six_le_card hq hN; omega) q).le)

/-- **The sum is at least 17** (`eval:hgt-17`, p. 23), counting the edges of the unrooted binary
species tree. -/
theorem hgt_sum_ge_seventeen_unrooted {T : Finset (Finset X)} (hT : Phylogenetics.IsBinaryTree T)
    {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 17 ≤ ∑ i ∈ N, splitCount T q i :=
  seventeen_le_of_sum_half_pow_le hN _ ((sum_le_sum_erase hq _).trans
    (sum_half_pow_splitCount hT (by have := six_le_card hq hN; omega) q).le)

/-- **The value 17 is attained** (`eval:hgt-17`, p. 23): in the unrooted binary tree on six taxa with
the internal splits `12|0345`, `345|012` and `45|0123`, the numbers of edges from `0` to the other
five taxa are `3, 3, 3, 4, 4`, which sum to `17`. -/
theorem hgt_sum_eq_seventeen : ∃ T : Finset (Finset (Fin 6)), Phylogenetics.IsBinaryTree T ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), splitCount T 0 i = 17 := by
  let H : Finset (Finset (Fin 6)) :=
    {univ, {0}, {1, 2, 3, 4, 5}, {1, 2}, {3, 4, 5}, {4, 5}, {1}, {2}, {3}, {4}, {5}}
  have hH : Phylogenetics.IsBinaryHierarchy H := by
    unfold Phylogenetics.IsBinaryHierarchy Phylogenetics.IsHierarchy H; decide +kernel
  refine ⟨unroot H, isBinaryTree_iff.2 ⟨H, hH, rfl⟩, ?_⟩
  unfold splitCount unroot H; decide

/-- **In a rooted species tree the sum is at least 18** (`eval:hgt-18`): in a rooted binary tree,
for any five taxa `N` other than `q`, the numbers of branches from `q` sum to at least `18`. -/
theorem hgt_sum_ge_eighteen {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H) {q : X}
    {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 18 ≤ ∑ i ∈ N, branchCount H q i :=
  eighteen_le_of_sum_half_pow_lt hN _ ((sum_le_sum_erase hq _).trans_lt
    (sum_half_pow_branchCount_lt hH (by have := six_le_card hq hN; omega) q))

/-- **With seven taxa or more the sum is at least 18** (`eval:hgt-18`), counting the edges of an
unrooted binary tree. -/
theorem hgt_sum_ge_eighteen_unrooted {T : Finset (Finset X)} (hT : Phylogenetics.IsBinaryTree T)
    (hX : 7 ≤ Fintype.card X) {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) :
    18 ≤ ∑ i ∈ N, splitCount T q i := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ insert q N := by
    by_contra h
    push_neg at h
    have := card_le_card (fun x _ => h x : (univ : Finset X) ⊆ insert q N)
    rw [card_univ, card_insert_of_notMem hq, hN] at this
    omega
  have hjq : j ≠ q := fun h => hj (h ▸ mem_insert_self q N)
  have hjN : j ∉ N := fun h => hj (mem_insert_of_mem h)
  refine eighteen_le_of_sum_half_pow_lt hN _ ?_
  have hsub : N ⊆ (univ.erase q).erase j := fun i hi =>
    mem_erase.2 ⟨fun h => hjN (h ▸ hi), mem_erase.2 ⟨fun h => hq (h ▸ hi), mem_univ i⟩⟩
  calc ∑ i ∈ N, (1 / 2 : ℝ) ^ splitCount T q i
      ≤ ∑ i ∈ (univ.erase q).erase j, (1 / 2 : ℝ) ^ splitCount T q i :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ < ∑ i ∈ univ.erase q, (1 / 2 : ℝ) ^ splitCount T q i := by
        rw [← Finset.sum_erase_add _ _ (mem_erase.2 ⟨hjq, mem_univ j⟩)]
        exact lt_add_of_pos_right _ (by positivity)
    _ = 1 / 2 := sum_half_pow_splitCount hT (by omega) q

/-- The bound 18 is attained in a rooted binary tree (`eval:hgt-18`): in `(((0,(1,2)),(3,4)),5)`
the numbers of branches from `0` to the other five taxa are `3, 3, 4, 4, 4`. -/
theorem hgt_sum_eq_eighteen : ∃ H : Finset (Finset (Fin 6)), Phylogenetics.IsBinaryHierarchy H ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), branchCount H 0 i = 18 := by
  refine ⟨{univ, {0, 1, 2, 3, 4}, {0, 1, 2}, {1, 2}, {3, 4}, {0}, {1}, {2}, {3}, {4}, {5}},
    by unfold Phylogenetics.IsBinaryHierarchy Phylogenetics.IsHierarchy; decide +kernel, ?_⟩
  unfold branchCount; decide

/-- The bound 18 is attained in an unrooted binary tree on seven taxa (`eval:hgt-18`): with the
internal splits `12|03456`, `3456|012`, `456|0123` and `56|01234`, the numbers of edges from `0` to
the taxa `1, …, 5` are `3, 3, 3, 4, 5`. -/
theorem hgt_sum_eq_eighteen_unrooted : ∃ T : Finset (Finset (Fin 7)), Phylogenetics.IsBinaryTree T ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)), splitCount T 0 i = 18 := by
  let H : Finset (Finset (Fin 7)) := {univ, {0}, {1, 2, 3, 4, 5, 6}, {1, 2}, {3, 4, 5, 6}, {4, 5, 6},
    {5, 6}, {1}, {2}, {3}, {4}, {5}, {6}}
  have hH : Phylogenetics.IsBinaryHierarchy H := by
    unfold Phylogenetics.IsBinaryHierarchy Phylogenetics.IsHierarchy H; decide +kernel
  refine ⟨unroot H, isBinaryTree_iff.2 ⟨H, hH, rfl⟩, ?_⟩
  unfold splitCount unroot H; decide

/-- The HGT level of the query `q` with respect to the five taxa `N` (p. 23):
`(−17 + Σ_{i ∈ N} e_{q,i}) / 5`. -/
def hgtLevel (H : Finset (Finset X)) (q : X) (N : Finset X) : ℝ :=
  (-17 + ∑ i ∈ N, (branchCount H q i : ℝ)) / 5

/-- The HGT level is nonnegative (`eval:hgt-17`, p. 23). -/
theorem hgtLevel_nonneg {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H) {q : X}
    {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 0 ≤ hgtLevel H q N := by
  have h : (17 : ℝ) ≤ ∑ i ∈ N, (branchCount H q i : ℝ) := by
    exact_mod_cast hgt_sum_ge_seventeen hH hq hN
  unfold hgtLevel
  exact div_nonneg (by linarith) (by norm_num)

/-- In a rooted binary species tree, the HGT level is at least `1/5`: the value `0` that the paper
reads as "no HGT close to that leaf" is never attained (`eval:hgt-18`). -/
theorem one_fifth_le_hgtLevel {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H) {q : X}
    {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 1 / 5 ≤ hgtLevel H q N := by
  have h : (18 : ℝ) ≤ ∑ i ∈ N, (branchCount H q i : ℝ) := by
    exact_mod_cast hgt_sum_ge_eighteen hH hq hN
  unfold hgtLevel
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  linarith

end Depp
