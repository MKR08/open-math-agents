import OMAReductions.R_oeis_a392283_R1_H3_R1
import Mathlib

-- Credit: @MKR08
-- The Euler factors (q-1)/q increase with q. We use the smallest admissible
-- primes for each cardinality bound and compare products by cross multiplication.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean#L751-L818 (via LTS Wiki)
private theorem power_floor (m b : ℕ) (hm : 0 < m)
    (hmin : ∀ p ∈ m.primeFactors, b ≤ p) : b ^ m.primeFactors.card ≤ m := by
  have hp : b ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' hmin
  exact hp.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

-- Adapted from @kili1's totient_lower_of_card_le_20, with variable cutoff and ratio.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/oeis-a376337.R1.H2.R1.H1.R1.H3.R1.lean#L43-L145 (via LTS Wiki)
set_option maxHeartbeats 2500000 in
private theorem ratio_bound (m b d a c : ℕ) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hmin : ∀ p ∈ m.primeFactors, b ≤ p)
    (hcount : m.primeFactors.card ≤
      ((Finset.range (d+1)).filter (fun p => b ≤ p ∧ Nat.Prime p)).card)
    (hcert : let T := (Finset.range (d+1)).filter (fun p => b ≤ p ∧ Nat.Prime p)
             a * (∏ p ∈ T, p) ≤ c * (∏ p ∈ T, (p-1))) :
    a * m ≤ c * m.totient := by
  let T := (Finset.range (d+1)).filter (fun p => b ≤ p ∧ Nat.Prime p)
  have hT (p : ℕ) (hp : p ∈ T) : 2 ≤ p ∧ p ≤ d := by
    obtain ⟨h,hl,-⟩ := Finset.mem_filter.mp hp
    have hh := Finset.mem_range.mp h
    omega
  have hcert' : a * (∏ p ∈ T, p) ≤ c * (∏ p ∈ T, (p-1)) := hcert
  let S := m.primeFactors
  have hPhi : m.totient = (m / ∏ q ∈ S, q) * ∏ q ∈ S, (q - 1) :=
    Nat.totient_eq_div_primeFactors_mul m
  have hScale : (m / ∏ q ∈ S, q) * ∏ q ∈ S, q = m :=
    Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  let A := S \ T
  let B := T \ S
  have hAB : A.card ≤ B.card := by
    have hScard : S.card ≤ T.card := hcount
    have h1 : (S ∩ T).card + A.card = S.card := Finset.card_inter_add_card_sdiff S T
    have h2 : (T ∩ S).card + B.card = T.card := Finset.card_inter_add_card_sdiff T S
    rw [Finset.inter_comm] at h2
    omega
  have hA_bound : (d-1) ^ A.card * ∏ q ∈ A, q ≤ d ^ A.card * ∏ q ∈ A, (q - 1) := by
    have hpt : ∀ q ∈ A, (d-1) * q ≤ d * (q - 1) := by
      intro q hq
      obtain ⟨hqS,hqT⟩ := Finset.mem_sdiff.mp hq
      have hqd : d ≤ q := by
        by_contra! h
        exact hqT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          hmin q hqS, Nat.prime_of_mem_primeFactors hqS⟩)
      rw [Nat.sub_mul, one_mul, Nat.mul_sub, mul_one]
      omega
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using Finset.prod_le_prod' hpt
  have hB_bound : d ^ B.card * ∏ p ∈ B, (p - 1) ≤ (d-1) ^ B.card * ∏ p ∈ B, p := by
    have hpt : ∀ p ∈ B, d * (p - 1) ≤ (d-1) * p := by
      intro p hp
      have hpd := (hT p (Finset.mem_sdiff.mp hp).1).2
      rw [Nat.mul_sub, mul_one, Nat.sub_mul, one_mul]
      omega
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using Finset.prod_le_prod' hpt
  have hPow : (d-1) ^ B.card * d ^ A.card ≤ d ^ B.card * (d-1) ^ A.card := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hAB
    rw [hk]
    have hmono : (d-1) ^ k ≤ d ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) k
    calc (d-1) ^ (A.card + k) * d ^ A.card
        = (d-1) ^ k * ((d-1) ^ A.card * d ^ A.card) := by ring
      _ ≤ d ^ k * ((d-1) ^ A.card * d ^ A.card) := Nat.mul_le_mul_right _ hmono
      _ = d ^ (A.card + k) * (d-1) ^ A.card := by ring
  have hMul : ((d-1) ^ A.card * d ^ B.card) * ((∏ q ∈ A, q) * ∏ p ∈ B, (p - 1)) ≤
      ((d-1) ^ A.card * d ^ B.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) := by
    calc ((d-1) ^ A.card * d ^ B.card) * ((∏ q ∈ A, q) * ∏ p ∈ B, (p - 1))
        = ((d-1) ^ A.card * ∏ q ∈ A, q) * (d ^ B.card * ∏ p ∈ B, (p - 1)) := by ring
      _ ≤ (d ^ A.card * ∏ q ∈ A, (q - 1)) * ((d-1) ^ B.card * ∏ p ∈ B, p) :=
          Nat.mul_le_mul hA_bound hB_bound
      _ = ((d-1) ^ B.card * d ^ A.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) := by ring
      _ ≤ (d ^ B.card * (d-1) ^ A.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) :=
          Nat.mul_le_mul_right _ hPow
      _ = ((d-1) ^ A.card * d ^ B.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) := by ring
  have hAB_prod : (∏ q ∈ A, q) * ∏ p ∈ B, (p - 1) ≤ (∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p :=
    Nat.le_of_mul_le_mul_left hMul (by
      have h : 0 < d - 1 := by omega
      have hd0 : 0 < d := by omega
      exact Nat.mul_pos (pow_pos h _) (pow_pos hd0 _))
  have hS_split : (∏ q ∈ S, q) = (∏ q ∈ S ∩ T, q) * ∏ q ∈ A, q := by
    rw [← Finset.prod_inter_mul_prod_sdiff S T]
  have hS1_split : (∏ q ∈ S, (q - 1)) = (∏ q ∈ S ∩ T, (q - 1)) * ∏ q ∈ A, (q - 1) := by
    rw [← Finset.prod_inter_mul_prod_sdiff S T]
  have hP_split : (∏ p ∈ T, p) = (∏ p ∈ S ∩ T, p) * ∏ p ∈ B, p := by
    rw [Finset.inter_comm, ← Finset.prod_inter_mul_prod_sdiff T S]
  have hP1_split : (∏ p ∈ T, (p - 1)) = (∏ p ∈ S ∩ T, (p - 1)) * ∏ p ∈ B, (p - 1) := by
    rw [Finset.inter_comm, ← Finset.prod_inter_mul_prod_sdiff T S]
  have hSP : (∏ q ∈ S, q) * (∏ p ∈ T, (p - 1)) ≤ (∏ q ∈ S, (q - 1)) * (∏ p ∈ T, p) := by
    rw [hS_split, hP1_split, hS1_split, hP_split]
    calc ((∏ q ∈ S ∩ T, q) * ∏ q ∈ A, q) * ((∏ p ∈ S ∩ T, (p - 1)) * ∏ p ∈ B, (p - 1))
        = ((∏ q ∈ S ∩ T, q) * ∏ p ∈ S ∩ T, (p - 1)) * ((∏ q ∈ A, q) * ∏ p ∈ B, (p - 1)) := by ring
      _ ≤ ((∏ q ∈ S ∩ T, q) * ∏ p ∈ S ∩ T, (p - 1)) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) :=
          Nat.mul_le_mul_left _ hAB_prod
      _ = ((∏ q ∈ S ∩ T, (q - 1)) * ∏ q ∈ A, (q - 1)) * ((∏ p ∈ S ∩ T, p) * ∏ p ∈ B, p) := by ring
  have hX : 0 < ∏ p ∈ T, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (hT p hp).1
    omega
  have hS : a * (∏ q ∈ S, q) ≤ c * (∏ q ∈ S, (q - 1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ hX
    calc
      _ = a * ((∏ q ∈ S, q) * ∏ p ∈ T, (p - 1)) := by ring
      _ ≤ a * ((∏ q ∈ S, (q - 1)) * ∏ p ∈ T, p) := Nat.mul_le_mul_left _ hSP
      _ = (∏ q ∈ S, (q - 1)) * (a * ∏ p ∈ T, p) := by ring
      _ ≤ (∏ q ∈ S, (q - 1)) * (c * ∏ p ∈ T, (p - 1)) := Nat.mul_le_mul_left _ hcert'
      _ = _ := by ring
  calc
    a * m = a * ((m / ∏ q ∈ S, q) * ∏ q ∈ S, q) := congrArg (a * ·) hScale.symm
    _ = (m / ∏ q ∈ S, q) * (a * ∏ q ∈ S, q) := by ring
    _ ≤ (m / ∏ q ∈ S, q) * (c * ∏ q ∈ S, (q - 1)) := Nat.mul_le_mul_left _ hS
    _ = c * m.totient := by rw [hPhi]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem bound_3_4 (m : ℕ) (hmin : ∀ p ∈ m.primeFactors, 3 ≤ p)
    (hc : m.primeFactors.card ≤ 4) : 41 * m ≤ 100 * m.totient := by
  apply ratio_bound m 3 11 41 100 (by decide) (by decide) hmin
  · exact hc.trans (by decide)
  · decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem bound_3_7 (m : ℕ) (hmin : ∀ p ∈ m.primeFactors, 3 ≤ p)
    (hc : m.primeFactors.card ≤ 7) : 34 * m ≤ 100 * m.totient := by
  apply ratio_bound m 3 19 34 100 (by decide) (by decide) hmin
  · exact hc.trans (by decide)
  · decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem bound_3_20 (m : ℕ) (hmin : ∀ p ∈ m.primeFactors, 3 ≤ p)
    (hc : m.primeFactors.card ≤ 20) : 252 * m ≤ 1000 * m.totient := by
  apply ratio_bound m 3 73 252 1000 (by decide) (by decide) hmin
  · exact hc.trans (by decide)
  · decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem bound_5_20 (m : ℕ) (hmin : ∀ p ∈ m.primeFactors, 5 ≤ p)
    (hc : m.primeFactors.card ≤ 20) : 37 * m ≤ 100 * m.totient := by
  apply ratio_bound m 5 79 37 100 (by decide) (by decide) hmin
  · exact hc.trans (by decide)
  · decide

theorem OMA.solution : OMA.R_oeis_a392283_R1_H3_R1.H3 := by
  intro m ho hlo hhi
  have hm : 0 < m := by obtain ⟨j,rfl⟩ := ho; omega
  have h3 (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have hl := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    omega
  have hpm := power_floor m 3 hm h3
  constructor
  · by_cases h4 : m.primeFactors.card ≤ 4
    · have hm' : 3 ^ 3 ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 3) hlo).trans hpm
      change 27 ≤ m at hm'
      have ht := bound_3_4 m h3 h4
      omega
    by_cases h7 : m.primeFactors.card ≤ 7
    · have hm' : 3 ^ 5 ≤ m :=
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 5 ≤ m.primeFactors.card)).trans hpm
      change 243 ≤ m at hm'
      have ht := bound_3_7 m h3 h7
      omega
    have hm' : 3 ^ 8 ≤ m :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 8 ≤ m.primeFactors.card)).trans hpm
    change 6561 ≤ m at hm'
    have ht := bound_3_20 m h3 hhi
    omega
  · intro hmod
    have h5 (p : ℕ) (hp : p ∈ m.primeFactors) : 5 ≤ p := by
      have hl := h3 p hp
      have hne3 : p ≠ 3 := by
        rintro rfl
        have hd := Nat.dvd_of_mem_primeFactors hp
        omega
      have hne4 : p ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) (Nat.prime_of_mem_primeFactors hp)
      omega
    have hm' : 5 ^ 3 ≤ m :=
      (Nat.pow_le_pow_right (by decide : 0 < 5) hlo).trans (power_floor m 5 hm h5)
    change 125 ≤ m at hm'
    have ht := bound_5_20 m h5 hhi
    omega
