module

public import Depp.Defs

/-!
# DEPP's default embedding size

DEPP, *Embedding size* (p. 20): "In practice, we use a rule of thumb to select the default k (which
the user can change), setting k = 10√n, rounded to the nearest power of 2 from below (i.e.,
2^⌊½ log₂(100n)⌋)."

* `defaultEmbeddingSize_spec` (`eq:default-k`): `2^⌊½ log₂(100n)⌋` is the largest power of `2`
  that is at most `10√n`.
* `defaultEmbeddingSize_eq` (`eq:default-k`): the same number as `2 ^ (⌊log₂(100 n)⌋ / 2)`, with
  natural-number logarithm and division, which computes.
* `defaultEmbeddingSize_eq_128_iff`, `defaultEmbeddingSize_eq_512_iff` (`impl:k-values`, p. 22):
  the rule gives 128 exactly for `164 ≤ n ≤ 655` and 512 exactly for `2622 ≤ n ≤ 10485`: the sizes
  that the paper uses for its data sets of 200 and 10,000 taxa and for the reference trees of the
  Web of Life data (10,575 species less about 445 queries). `defaultEmbeddingSize_10575` gives 1024
  for the full Web of Life tree, for which the paper sets 512.
* `embedding_gap` (`impl:k-gap`, p. 20): `n − 1` can exceed `k` by more than an order of
  magnitude.
-/

@[expose] public noncomputable section

namespace Depp

open DeppChallenge (defaultEmbeddingSize)

/-- **The default embedding size** (`eq:default-k`, p. 20): for `n ≥ 1` taxa,
`k = 2^⌊½ log₂(100n)⌋` is `10√n` rounded down to a power of `2`. -/
theorem defaultEmbeddingSize_spec {n : ℕ} (hn : 1 ≤ n) :
    (defaultEmbeddingSize n : ℝ) ≤ 10 * √n ∧ 10 * √n < 2 * defaultEmbeddingSize n := by
  set t := (1 / 2 : ℝ) * Real.logb 2 (100 * n) with ht
  have hn' : (1 : ℝ) ≤ 100 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht0 : 0 ≤ t := mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hn')
  have h2t : (2 : ℝ) ^ t = 10 * √n := by
    rw [ht, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk : (defaultEmbeddingSize n : ℝ) = (2 : ℝ) ^ (⌊t⌋₊ : ℝ) := by
    rw [defaultEmbeddingSize, ← ht, Real.rpow_natCast]
    push_cast
    rfl
  rw [hk, ← h2t]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht0)
  · calc (2 : ℝ) ^ t < 2 ^ ((⌊t⌋₊ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one t)
      _ = 2 * 2 ^ (⌊t⌋₊ : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]

/-- The default embedding size with natural-number logarithm and division (`eq:default-k`). -/
theorem defaultEmbeddingSize_eq (n : ℕ) :
    defaultEmbeddingSize n = 2 ^ (Nat.log 2 (100 * n) / 2) := by
  rw [defaultEmbeddingSize, one_div_mul_eq_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Nat.floor_div_natCast, show (100 : ℝ) * n = ((100 * n : ℕ) : ℝ) by push_cast; ring,
    Real.natFloor_logb_natCast]

/-- The default size is `128` for `164 ≤ n ≤ 655` taxa (`impl:k-values`, p. 22): this covers the
200-taxon data set, before or after its 10 queries are removed. -/
theorem defaultEmbeddingSize_eq_128_iff (n : ℕ) :
    defaultEmbeddingSize n = 128 ↔ 164 ≤ n ∧ n ≤ 655 := by
  rw [defaultEmbeddingSize_eq, show (128 : ℕ) = 2 ^ 7 by norm_num,
    Nat.pow_right_injective (le_refl 2) |>.eq_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h0 : 100 * n ≠ 0 := by omega
  have h1 := Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := 14) h0
  have h2 := Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) (x := 16) h0
  norm_num at h1 h2
  constructor
  · intro h
    have := h1.1 (by omega); have := h2.1 (by omega)
    omega
  · rintro ⟨ha, hb⟩
    have := h1.2 (by omega); have := h2.2 (by omega)
    omega

/-- The default size is `512` for `2622 ≤ n ≤ 10485` taxa (`impl:k-values`, p. 22): this covers the
data sets of 10,000 taxa and the reference trees of the Web of Life data. -/
theorem defaultEmbeddingSize_eq_512_iff (n : ℕ) :
    defaultEmbeddingSize n = 512 ↔ 2622 ≤ n ∧ n ≤ 10485 := by
  rw [defaultEmbeddingSize_eq, show (512 : ℕ) = 2 ^ 9 by norm_num,
    Nat.pow_right_injective (le_refl 2) |>.eq_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h0 : 100 * n ≠ 0 := by omega
  have h1 := Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := 18) h0
  have h2 := Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) (x := 20) h0
  norm_num at h1 h2
  constructor
  · intro h
    have := h1.1 (by omega); have := h2.1 (by omega)
    omega
  · rintro ⟨ha, hb⟩
    have := h1.2 (by omega); have := h2.2 (by omega)
    omega

/-- **The gap** (`impl:k-gap`, p. 20): "we often set k < n−1, and the gap can be more than an order
of magnitude": with `k = 512` and the 9,500 reference taxa of the 10,000-taxon data set,
`n − 1` exceeds `10 k`. -/
theorem embedding_gap : 10 * 512 < 9500 - 1 := by norm_num

/-- The default size for the full Web of Life tree of 10,575 species (`impl:k-values`, p. 22),
which the paper sets to 512 instead. -/
theorem defaultEmbeddingSize_10575 : defaultEmbeddingSize 10575 = 1024 := by
  rw [defaultEmbeddingSize_eq, show Nat.log 2 (100 * 10575) = 20 by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num]
  norm_num

end Depp
