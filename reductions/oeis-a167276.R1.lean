import OMAStatements.S_oeis_a167276
import Mathlib

-- Credit: @MKR08
-- Source: https://oeis.org/A167276 (Altug Alkan, 30 March 2016)
-- Set the OEIS parameter to 8t. All three forms then avoid squares modulo 8.
-- This permits a cube-root exceptional set instead of a square-root one.

namespace OMA.R_oeis_a167276_R1

/-- A support lower bound for three prime powers, with a cubic cutoff.
The forms need not be prime, and the exponents may differ. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ (Y : ℕ) (S : Finset ℕ),
    3 * (Y * Nat.log 2 (Y ^ 3)) < S.card ∧
    ∀ t ∈ S, N ≤ t ∧ 40*t + 13 ≤ Y ^ 3 ∧
      (∃ b k : ℕ, b.Prime ∧ 0 < k ∧ 40*t + 13 = b ^ k) ∧
      (∃ b k : ℕ, b.Prime ∧ 0 < k ∧ 24*t + 7 = b ^ k) ∧
      (∃ b k : ℕ, b.Prime ∧ 0 < k ∧ 32*t + 11 = b ^ k)

/-- A single cover for all powers of exponent at least three up to Y cubed. -/
def H2 : Prop :=
  ∀ Y : ℕ, ∃ B : Finset ℕ, B.card ≤ Y * Nat.log 2 (Y ^ 3) ∧
    ∀ b k : ℕ, 2 ≤ b → 3 ≤ k → b ^ k ≤ Y ^ 3 → b ^ k ∈ B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9039bf7a6ba02c6ff6624e679772687078cf40d2/reductions/OeisA232616.conjecture_3.R1.H1.R1.lean#L13-L17 (via LTS Wiki)
lemma square_mod_eight (z : ℕ) : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  have hmod : z ^ 2 % 8 = (z % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  have hlt : z % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize he : z % 8 = r at *
  interval_cases r <;> norm_num at * <;> omega

lemma outside_cover (Y : ℕ) (B : Finset ℕ)
    (cover : ∀ b k : ℕ, 2 ≤ b → 3 ≤ k → b ^ k ≤ Y ^ 3 → b ^ k ∈ B)
    (m : ℕ) (hm : m ≤ Y ^ 3) (hout : m ∉ B)
    (hres : m % 8 = 5 ∨ m % 8 = 7 ∨ m % 8 = 3)
    (hpow : ∃ b k : ℕ, b.Prime ∧ 0 < k ∧ m = b ^ k) : m.Prime := by
  obtain ⟨b, k, hb, hk, rfl⟩ := hpow
  have hsmall : k < 3 := lt_of_not_ge fun h => hout (cover b k hb.two_le h hm)
  have hne : k ≠ 2 := by
    intro he
    rw [he] at hres
    have hsq := square_mod_eight b
    omega
  rw [show k = 1 by omega, pow_one]
  exact hb

/-- Each exceptional value rules out at most one index per affine form. -/
lemma avoid_three (S B : Finset ℕ) (h : 3 * B.card < S.card) :
    ∃ t ∈ S, 40*t + 13 ∉ B ∧ 24*t + 7 ∉ B ∧ 32*t + 11 ∉ B := by
  let P := B.image (fun m => (m - 13) / 40)
  let Q := B.image (fun m => (m - 7) / 24)
  let R := B.image (fun m => (m - 11) / 32)
  have hp : P.card ≤ B.card := Finset.card_image_le
  have hq : Q.card ≤ B.card := Finset.card_image_le
  have hr : R.card ≤ B.card := Finset.card_image_le
  have hnot : ¬ S ⊆ (P ∪ Q) ∪ R := by
    intro hs
    have hle := Finset.card_le_card hs
    have h₁ := Finset.card_union_le P Q
    have h₂ := Finset.card_union_le (P ∪ Q) R
    omega
  obtain ⟨t, ht, hout⟩ := Finset.not_subset.mp hnot
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro hb
    have hmem : t ∈ P := Finset.mem_image.mpr ⟨40*t + 13, hb, by omega⟩
    exact hout (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hmem))))
  · intro hb
    have hmem : t ∈ Q := Finset.mem_image.mpr ⟨24*t + 7, hb, by omega⟩
    exact hout (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hmem))))
  · intro hb
    have hmem : t ∈ R := Finset.mem_image.mpr ⟨32*t + 11, hb, by omega⟩
    exact hout (Finset.mem_union.mpr (Or.inr hmem))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167276.main := by
  intro triples powers
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨Y, S, hs, spec⟩ := triples N
  obtain ⟨B, hb, cover⟩ := powers Y
  obtain ⟨t, ht, hp, hx, hy⟩ := avoid_three S B (by omega)
  obtain ⟨hlo, hhi, h₁, h₂, h₃⟩ := spec t ht
  have pp := outside_cover Y B cover (40*t + 13) hhi hp (by omega) h₁
  have px := outside_cover Y B cover (24*t + 7) (by omega) hx (by omega) h₂
  have py := outside_cover Y B cover (32*t + 11) (by omega) hy (by omega) h₃
  refine ⟨40*t + 13, ?_, by omega⟩
  change OMA.S_oeis_a167276.IsMember (40*t + 13) ∧ (40*t + 13) % 10 = 3
  exact ⟨⟨pp, 24*t + 7, 32*t + 11, px, py, by ring⟩, by omega⟩

end OMA.R_oeis_a167276_R1
