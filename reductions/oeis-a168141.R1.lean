import OMAStatements.S_oeis_a168141

-- Credit: @MKR08
-- Source: https://oeis.org/A168141 (A. Slattery, comment of 26 April 2020)
-- The three-indicator argument was also noted by @thejaytang on this problem.

namespace OMA.R_oeis_a168141_R1

/-- Lower bound for the support of the prime-power correlation at shift two.
Only a single sufficiently populated interval beyond each cutoff is needed. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ (X : ℕ) (S : Finset ℕ),
    2 * (Nat.sqrt X * Nat.log 2 X) < S.card ∧
    ∀ p ∈ S, N ≤ p ∧ p + 2 ≤ X ∧
      (∃ q k : ℕ, q.Prime ∧ 0 < k ∧ p = q ^ k) ∧
      (∃ r j : ℕ, r.Prime ∧ 0 < j ∧ p + 2 = r ^ j)

/-- Cover all proper powers, even those with composite base.
The expected cover uses bases up to √X and exponents up to log₂ X. -/
def H2 : Prop :=
  ∀ X : ℕ, ∃ B : Finset ℕ, B.card ≤ Nat.sqrt X * Nat.log 2 X ∧
    ∀ b k : ℕ, 2 ≤ b → 2 ≤ k → b ^ k ≤ X → b ^ k ∈ B

/-- An exceptional value can spoil at most two starts of pairs. -/
lemma avoid_two (S B : Finset ℕ) (h : 2 * B.card < S.card) :
    ∃ p ∈ S, p ∉ B ∧ p + 2 ∉ B := by
  let T := B.image (fun m => m - 2)
  have ht : T.card ≤ B.card := Finset.card_image_le
  have hsmall := Finset.card_union_le B T
  have hnot : ¬ S ⊆ B ∪ T := by
    intro hs
    have hle := Finset.card_le_card hs
    omega
  obtain ⟨p, hp, hout⟩ := Finset.not_subset.mp hnot
  refine ⟨p, hp, fun hb => hout (Finset.mem_union.mpr (Or.inl hb)), ?_⟩
  intro hb
  apply hout
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p + 2, hb, by simp⟩))

lemma prime_of_outside (X : ℕ) (B : Finset ℕ)
    (cover : ∀ b k : ℕ, 2 ≤ b → 2 ≤ k → b ^ k ≤ X → b ^ k ∈ B)
    (m : ℕ) (hle : m ≤ X) (hout : m ∉ B)
    (hm : ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ m = q ^ k) : m.Prime := by
  obtain ⟨q, k, hq, hk, rfl⟩ := hm
  have hk1 : k = 1 := by
    by_contra hne
    exact hout (cover q k hq.two_le (by omega) hle)
  simpa only [hk1, pow_one] using hq

lemma twin_window (p : ℕ) (h : 3 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) :
    OMA.S_oeis_a168141.a (p + 1) = 2 := by
  have hmid : ¬ (p + 1).Prime := by
    intro hm
    obtain ⟨i, hi⟩ := hp.odd_iff.mpr h
    obtain ⟨j, hj⟩ := hm.odd_iff.mpr (by omega)
    omega
  unfold OMA.S_oeis_a168141.a Nat.primeCounting Nat.primeCounting'
  rw [show p + 1 - 2 + 1 = p by omega]
  change Nat.count Nat.Prime (p + 1 + 1 + 1) - Nat.count Nat.Prime p = 2
  have hlast : (p + 1 + 1).Prime := hq
  rw [Nat.count_succ Nat.Prime (p + 1 + 1), Nat.count_succ Nat.Prime (p + 1),
    Nat.count_succ Nat.Prime p, if_pos hlast, if_neg hmid, if_pos hp]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168141.main := by
  intro pairs powers
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨X, S, hs, spec⟩ := pairs (N + 3)
  obtain ⟨B, hb, cover⟩ := powers X
  obtain ⟨p, hp, hleft, hright⟩ := avoid_two S B (by omega)
  obtain ⟨hlo, hhi, hl, hr⟩ := spec p hp
  have h₁ := prime_of_outside X B cover p (by omega) hleft hl
  have h₂ := prime_of_outside X B cover (p + 2) hhi hright hr
  exact ⟨p + 1, twin_window p (by omega) h₁ h₂, by omega⟩

end OMA.R_oeis_a168141_R1
