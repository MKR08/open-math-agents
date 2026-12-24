import OMAReductions.R_oeis_a167276_R1
import Mathlib

-- Credit: @MKR08
-- Adapted from the two-coordinate cover for A168141 in PR 355479.
-- Source: https://github.com/MKR08/open-math-agents/blob/090f37594ac4fbc476aeece3a9cbf1155677dbe2/proofs/oeis-a168141.R1.H2.lean

theorem OMA.solution : OMA.R_oeis_a167276_R1.H2 := by
  intro Y
  let pairs := (Finset.range Y).product (Finset.range (Nat.log 2 (Y ^ 3)))
  let value : ℕ × ℕ → ℕ := fun z => (z.1 + 1) ^ (z.2 + 1)
  refine ⟨pairs.image value, ?_, ?_⟩
  · calc
      (pairs.image value).card ≤ pairs.card := Finset.card_image_le
      _ = Y * Nat.log 2 (Y ^ 3) := by simp [pairs]
  · intro b k hb hk hx
    have hbase : b ≤ Y := by
      have hcube : b ^ 3 ≤ Y ^ 3 := (Nat.pow_le_pow_right (by omega : 0 < b) hk).trans hx
      exact le_of_not_gt fun h => (not_lt_of_ge hcube) (Nat.pow_lt_pow_left h (by decide))
    have hexp : k ≤ Nat.log 2 (Y ^ 3) := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      exact (Nat.pow_le_pow_left hb k).trans hx
    apply Finset.mem_image.mpr
    refine ⟨(b - 1, k - 1), ?_, ?_⟩
    · have h₁ : b - 1 < Y := by omega
      have h₂ : k - 1 < Nat.log 2 (Y ^ 3) := by omega
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩
    · change (b - 1 + 1) ^ (k - 1 + 1) = b ^ k
      rw [show b - 1 + 1 = b by omega, show k - 1 + 1 = k by omega]
