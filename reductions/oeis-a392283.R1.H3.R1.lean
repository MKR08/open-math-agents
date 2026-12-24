import OMAReductions.R_oeis_a392283_R1
import Mathlib

-- Credit: @MKR08
-- OEIS A392283, reverse implication for odd m with at least three prime factors.
-- R is the radical of m-1, S is its complementary factor, E the product of exponents.
-- The argument for S ≥ 4 separates R = 2, where E is the sole exponent.
-- The two exceptions S = 2 and S = 3 both force E = 2 by parity.

namespace OMA.R_oeis_a392283_R1_H3_R1

open OMA.S_oeis_a392283

private theorem four_times_exponent (e : ℕ) : 4 * e ≤ 2 ^ e + 4 := by
  by_cases h : e < 2
  · omega
  have ht := @Nat.lt_two_pow_self (e - 2)
  have hpow : 2 ^ e = 2 ^ (e - 2) * 4 := by
    calc
      _ = 2 ^ ((e - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ e)]
      _ = _ := by norm_num [pow_add]
  omega

-- The R*S factorization and E ≤ S adapt @pRizz's factor_sum_bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a392283.R1.lean
set_option maxHeartbeats 1000000 in
theorem odd_totient_gap (m : ℕ) (hm : 9 < m) (ho : Odd m) (ha : satisfiesA039777 m) :
    2 * m.totient = m + 3 ∨ (m % 3 = 1 ∧ 3 * m.totient = m + 5) ∨
      4 * m.totient ≤ m + 15 := by
  let n := m - 1
  have hn : n + 1 = m := by dsimp [n]; omega
  let R := ∏ p ∈ n.primeFactors, p
  let S := ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)
  let E := ∏ p ∈ n.primeFactors, n.factorization p
  change m.totient = R + E at ha
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hp))
  have hRS : R * S = n := by
    unfold R S
    rw [← Finset.prod_mul_distrib]
    calc
      _ = n.factorization.prod (· ^ ·) := by
        apply Finset.prod_congr rfl
        intro p hp
        have h := hpos p hp
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p)]
      _ = n := Nat.prod_factorization_pow_eq_self (by omega)
  have hES : E ≤ S := by
    unfold E S
    apply Finset.prod_le_prod'
    intro p hp
    have ht := @Nat.lt_two_pow_self (n.factorization p - 1)
    have h := hpos p hp
    exact (show n.factorization p ≤ 2 ^ (n.factorization p - 1) by omega).trans
      (Nat.pow_le_pow_left (hprime p hp).two_le _)
  have hE : 0 < E := Finset.prod_pos hpos
  have hR : 0 < R := Finset.prod_pos fun p hp => (hprime p hp).pos
  have htwo : 2 ∈ n.primeFactors := by
    obtain ⟨k,hk⟩ := ho
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨k, by omega⟩, by omega⟩
  have hdiv (p : ℕ) (hp : p ∈ n.primeFactors) : p ∣ R :=
    Finset.dvd_prod_of_mem id hp
  have hr2 := hdiv 2 htwo
  have heven := Nat.even_iff.mp (Nat.totient_even (by omega : 2 < m))
  have hE2 : 2 ≤ E := by omega
  by_cases hs : S ≤ 3
  · have he : E = 2 := by omega
    rcases (show S = 2 ∨ S = 3 by omega) with h | h
    · rw [h] at hRS
      left
      omega
    · rw [h] at hRS
      right
      left
      constructor <;> omega
  right
  right
  by_cases hr : R = 2
  · have honly : n.primeFactors = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hl := Nat.le_of_dvd hR (hdiv p hp)
        have hh := (hprime p hp).two_le
        omega
      · rintro rfl
        exact htwo
    have he : E = n.factorization 2 := by simp only [E, honly, Finset.prod_singleton]
    have hn2 : 2 ^ n.factorization 2 = n := by
      have ht : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
        Nat.prod_factorization_pow_eq_self (by omega)
      simpa only [honly, Finset.prod_singleton] using ht
    have ht := four_times_exponent (n.factorization 2)
    omega
  have hr4 : 4 ≤ R := by omega
  have h₁ : 4 * (R + S) ≤ R * S + 16 := by
    have hp : (0 : ℤ) ≤ ((R : ℤ) - 4) * ((S : ℤ) - 4) :=
      mul_nonneg (by omega) (by omega)
    zify
    nlinarith only [hp]
  omega

/-- The cofactor-three case, which necessarily has m congruent to one modulo three. -/
def H1 : Prop :=
  ∀ m : ℕ, 9 < m → Odd m → 21 ≤ m.primeFactors.card → m % 3 = 1 →
    3 * m.totient = m + 5 → satisfiesA039777 m → m.totient ∣ m + 3

/-- The remaining cases have a smaller totient. -/
def H2 : Prop :=
  ∀ m : ℕ, 9 < m → Odd m → 21 ≤ m.primeFactors.card →
    4 * m.totient ≤ m + 15 → satisfiesA039777 m → m.totient ∣ m + 3

/-- Uniform Euler product bounds, independent of the A039777 equation. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m.primeFactors.card → m.primeFactors.card ≤ 20 →
    m + 15 < 4 * m.totient ∧ (m % 3 = 1 → m + 5 < 3 * m.totient)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a392283_R1.H3 := by
  intro h₁ h₂ h₃ m hm hc ho _ ha
  rcases odd_totient_gap m hm ho ha with he | ⟨hmod, he⟩ | hb
  · exact ⟨2, by omega⟩
  · by_cases h : m.primeFactors.card ≤ 20
    · have hl := (h₃ m ho hc h).2 hmod
      omega
    exact h₁ m hm ho (by omega) hmod he ha
  · by_cases h : m.primeFactors.card ≤ 20
    · have hl := (h₃ m ho hc h).1
      omega
    exact h₂ m hm ho (by omega) hb ha

end OMA.R_oeis_a392283_R1_H3_R1
