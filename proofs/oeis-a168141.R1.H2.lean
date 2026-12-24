import OMAReductions.R_oeis_a168141_R1

-- Credit: @MKR08
-- Every b^k in question has b ≤ √X and k ≤ log₂ X.
-- Overcount by allowing base and exponent one, and repeated representations.

theorem OMA.solution : OMA.R_oeis_a168141_R1.H2 := by
  intro X
  let pairs := (Finset.range (Nat.sqrt X)).product (Finset.range (Nat.log 2 X))
  let value : ℕ × ℕ → ℕ := fun z => (z.1 + 1) ^ (z.2 + 1)
  refine ⟨pairs.image value, ?_, ?_⟩
  · calc
      (pairs.image value).card ≤ pairs.card := Finset.card_image_le
      _ = Nat.sqrt X * Nat.log 2 X := by simp [pairs]
  · intro b k hb hk hx
    have hbase : b ≤ Nat.sqrt X := by
      apply Nat.le_sqrt'.mpr
      exact (Nat.pow_le_pow_right (by omega : 0 < b) hk).trans hx
    have hexp : k ≤ Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      exact (Nat.pow_le_pow_left hb k).trans hx
    apply Finset.mem_image.mpr
    refine ⟨(b - 1, k - 1), ?_, ?_⟩
    · have h₁ : b - 1 < Nat.sqrt X := by omega
      have h₂ : k - 1 < Nat.log 2 X := by omega
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩
    · change (b - 1 + 1) ^ (k - 1 + 1) = b ^ k
      rw [show b - 1 + 1 = b by omega, show k - 1 + 1 = k by omega]
