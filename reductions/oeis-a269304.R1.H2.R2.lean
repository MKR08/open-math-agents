import OMAReductions.R_oeis_a269304_R1

-- Reduction oeis-a269304.R1.H2.R2 of the core descent step
-- Credit: @MKR08
-- Uses the affine descent from A269304 discussion note 3113895.
-- The square transfer question in the discussion was posed by @CommanderCRM.

namespace OMA.R_oeis_a269304_R1_H2_R2
open OMA.S_oeis_a269304 Function

/-- On 3 modulo 6, multiply the distance from 3 by four. -/
def H1 : Prop :=
  ∀ y : ℕ, (∃ i j : ℕ, (step^[i]) (6 * (4 * y) + 3) = (step^[j]) 7) ↔
    (∃ i j : ℕ, (step^[i]) (6 * y + 3) = (step^[j]) 7)

/-- On the same class, multiply the distance from 3 by nine. -/
def H2 : Prop :=
  ∀ y : ℕ, (∃ i j : ℕ, (step^[i]) (6 * (9 * y) + 3) = (step^[j]) 7) ↔
    (∃ i j : ℕ, (step^[i]) (6 * y + 3) = (step^[j]) 7)

/-- Multiplication of the start itself by nine, for both core classes. -/
def H3 : Prop :=
  ∀ x : ℕ, (x % 6 = 1 ∨ x % 6 = 3) →
    ((∃ i j : ℕ, (step^[i]) (9 * x) = (step^[j]) 7) ↔
     (∃ i j : ℕ, (step^[i]) x = (step^[j]) 7))

/-- Transport a label on an affine progression. -/
theorem moveLabel {F : ℕ → Prop} {c d : ℕ}
    (h : ∀ t, F (c * t + d) ↔ F t) (a b t : ℕ) :
    F (c * a * t + (c * b + d)) ↔ F (a * t + b) := by
  rw [show c * a * t + (c * b + d) = c * (a * t + b) + d by ring]
  exact h _

theorem combine {F : ℕ → Prop} {a b c d : ℕ}
    (g : ∀ t, F (a * t + b) ↔ F t) (h : ∀ t, F (c * t + d) ↔ F t) :
    ∀ t, F (c * a * t + (c * b + d)) ↔ F t :=
  fun t => (moveLabel h a b t).trans (g t)

theorem cancelOuter {F : ℕ → Prop} {c d : ℕ} (a b : ℕ)
    (g : ∀ t, F (c * t + d) ↔ F t)
    (h : ∀ t, F (c * a * t + (c * b + d)) ↔ F t) :
    ∀ t, F (a * t + b) ↔ F t :=
  fun t => (moveLabel g a b t).symm.trans (h t)

/-- Compose, then read the same output in a different residue class. -/
theorem recode {F : ℕ → Prop} {a b c d r : ℕ} (q : ℕ)
    (g : ∀ t, F (a * t + b) ↔ F t) (h : ∀ t, F (c * t + d) ↔ F t)
    (k : ∀ t, F (a * t + r) ↔ F t) (e : c * b + d = a * q + r) :
    ∀ t, F (c * t + q) ↔ F t := by
  intro t
  have j := combine g h t
  rw [e, Nat.mul_comm c a] at j
  exact (moveLabel k c q t).symm.trans j

/- An explicit finite descent. Each intermediate fact encodes an affine
map preserving F. The final fifteen words cover the residues modulo 36. -/
set_option maxHeartbeats 2400000 in
theorem affineDescent (F : ℕ → Prop)
    (h4_0 : ∀ t, F (4 * t + 0) ↔ F t)
    (h9_0 : ∀ t, F (9 * t + 0) ↔ F t)
    (h9_4 : ∀ t, F (9 * t + 4) ↔ F t)
    (n : ℕ) (hn : 0 < n) : ∃ k < n, (F n ↔ F k) := by
  have h9_1 : ∀ t, F (9 * t + 1) ↔ F t := recode 1 h4_0 h9_4 h4_0 rfl
  have h16_0 : ∀ t, F (16 * t + 0) ↔ F t := combine h4_0 h4_0
  have h81_4 : ∀ t, F (81 * t + 4) ↔ F t := combine h9_0 h9_4
  have h36_16 : ∀ t, F (36 * t + 16) ↔ F t := combine h9_4 h4_0
  have h144_64 : ∀ t, F (144 * t + 64) ↔ F t := combine h36_16 h4_0
  have h16_7 : ∀ t, F (16 * t + 7) ↔ F t := cancelOuter 16 7 h9_1 h144_64
  have h256_112 : ∀ t, F (256 * t + 112) ↔ F t := combine h16_7 h16_0
  have h144_4 : ∀ t, F (144 * t + 4) ↔ F t := combine h16_0 h9_4
  have h81_0 : ∀ t, F (81 * t + 0) ↔ F t := combine h9_0 h9_0
  have h81_35 : ∀ t, F (81 * t + 35) ↔ F t := recode 35 h16_7 h81_0 h16_7 rfl
  have h144_71 : ∀ t, F (144 * t + 71) ↔ F t := combine h9_4 h16_7
  have h81_2 : ∀ t, F (81 * t + 2) ↔ F t := recode 2 h144_4 h81_35 h144_71 rfl
  have h256_14 : ∀ t, F (256 * t + 14) ↔ F t := recode 14 h81_4 h256_112 h81_2 rfl
  have h81_10 : ∀ t, F (81 * t + 10) ↔ F t := combine h9_1 h9_1
  have h324_10 : ∀ t, F (324 * t + 10) ↔ F t := combine h4_0 h81_10
  have h256_28 : ∀ t, F (256 * t + 28) ↔ F t := recode 28 h4_0 h256_112 h4_0 rfl
  have h256_3 : ∀ t, F (256 * t + 3) ↔ F t := recode 3 h9_0 h256_28 h9_1 rfl
  have h256_114 : ∀ t, F (256 * t + 114) ↔ F t := recode 114 h9_4 h256_3 h9_1 rfl
  have h81_1 : ∀ t, F (81 * t + 1) ↔ F t := combine h9_0 h9_1
  have h256_33 : ∀ t, F (256 * t + 33) ↔ F t := recode 33 h81_10 h256_114 h81_1 rfl
  have h36_0 : ∀ t, F (36 * t + 0) ↔ F t := combine h9_0 h4_0
  have h324_1 : ∀ t, F (324 * t + 1) ↔ F t := combine h36_0 h9_1
  have h256_8 : ∀ t, F (256 * t + 8) ↔ F t := recode 8 h324_10 h256_33 h324_1 rfl
  have h36_2 : ∀ t, F (36 * t + 2) ↔ F t := recode 2 h256_14 h36_16 h256_8 rfl
  have h324_144 : ∀ t, F (324 * t + 144) ↔ F t := combine h36_16 h9_0
  have h324_22 : ∀ t, F (324 * t + 22) ↔ F t := recode 22 h36_2 h324_144 h36_0 rfl
  have h64_7 : ∀ t, F (64 * t + 7) ↔ F t := combine h4_0 h16_7
  have h324_0 : ∀ t, F (324 * t + 0) ↔ F t := combine h36_0 h9_0
  have h64_0 : ∀ t, F (64 * t + 0) ↔ F t := combine h16_0 h4_0
  have h64_28 : ∀ t, F (64 * t + 28) ↔ F t := recode 28 h9_4 h64_0 h9_4 rfl
  have h324_35 : ∀ t, F (324 * t + 35) ↔ F t := recode 35 h64_7 h324_0 h64_28 rfl
  have h16_1 : ∀ t, F (16 * t + 1) ↔ F t := recode 1 h324_22 h16_7 h324_35 rfl
  have h256_32 : ∀ t, F (256 * t + 32) ↔ F t := recode 32 h9_1 h256_33 h9_1 rfl
  have h64_8 : ∀ t, F (64 * t + 8) ↔ F t := cancelOuter 64 8 h4_0 h256_32
  have h16_2 : ∀ t, F (16 * t + 2) ↔ F t := recode 2 h64_8 h16_0 h64_0 rfl
  have h256_23 : ∀ t, F (256 * t + 23) ↔ F t := recode 23 h16_1 h256_112 h16_0 rfl
  have h81_40 : ∀ t, F (81 * t + 40) ↔ F t := combine h9_4 h9_4
  have h81_37 : ∀ t, F (81 * t + 37) ↔ F t := combine h9_4 h9_1
  have h256_126 : ∀ t, F (256 * t + 126) ↔ F t := recode 126 h81_40 h256_3 h81_37 rfl
  have h256_6 : ∀ t, F (256 * t + 6) ↔ F t := recode 6 h81_2 h256_14 h81_40 rfl
  have h144_16 : ∀ t, F (144 * t + 16) ↔ F t := combine h9_1 h16_0
  have h144_3 : ∀ t, F (144 * t + 3) ↔ F t := recode 3 h256_6 h144_16 h256_112 rfl
  have h256_111 : ∀ t, F (256 * t + 111) ↔ F t := recode 111 h81_35 h256_33 h81_2 rfl
  have h144_0 : ∀ t, F (144 * t + 0) ↔ F t := combine h36_0 h4_0
  have h144_62 : ∀ t, F (144 * t + 62) ↔ F t := recode 62 h256_111 h144_0 h256_112 rfl
  have h256_5 : ∀ t, F (256 * t + 5) ↔ F t := recode 5 h144_3 h256_14 h144_62 rfl
  have h324_140 : ∀ t, F (324 * t + 140) ↔ F t := recode 140 h81_35 h324_0 h81_0 rfl
  have h324_29 : ∀ t, F (324 * t + 29) ↔ F t := recode 29 h16_1 h324_140 h16_0 rfl
  have h256_0 : ∀ t, F (256 * t + 0) ↔ F t := combine h64_0 h4_0
  have h256_16 : ∀ t, F (256 * t + 16) ↔ F t := recode 16 h16_1 h256_0 h16_0 rfl
  have h256_113 : ∀ t, F (256 * t + 113) ↔ F t := recode 113 h16_7 h256_16 h16_0 rfl
  have h324_6 : ∀ t, F (324 * t + 6) ↔ F t := recode 6 h256_5 h324_29 h256_113 rfl
  have h324_159 : ∀ t, F (324 * t + 159) ↔ F t := recode 159 h256_126 h324_6 h256_126 rfl
  have h64_31 : ∀ t, F (64 * t + 31) ↔ F t := recode 31 h324_159 h64_8 h324_140 rfl
  have h81_13 : ∀ t, F (81 * t + 13) ↔ F t := combine h9_1 h9_4
  have h81_39 : ∀ t, F (81 * t + 39) ↔ F t := recode 39 h64_31 h81_13 h64_28 rfl
  have h81_9 : ∀ t, F (81 * t + 9) ↔ F t := combine h9_1 h9_0
  have h256_119 : ∀ t, F (256 * t + 119) ↔ F t := combine h16_7 h16_7
  have h256_127 : ∀ t, F (256 * t + 127) ↔ F t := recode 127 h9_4 h256_119 h9_0 rfl
  have h256_30 : ∀ t, F (256 * t + 30) ↔ F t := recode 30 h81_9 h256_127 h81_1 rfl
  have h256_110 : ∀ t, F (256 * t + 110) ↔ F t := recode 110 h144_62 h256_30 h144_62 rfl
  have h81_7 : ∀ t, F (81 * t + 7) ↔ F t := recode 7 h256_23 h81_39 h256_110 rfl
  have h81_36 : ∀ t, F (81 * t + 36) ↔ F t := combine h9_4 h9_0
  have h144_12 : ∀ t, F (144 * t + 12) ↔ F t := recode 12 h81_7 h144_0 h81_36 rfl
  have h36_3 : ∀ t, F (36 * t + 3) ↔ F t := cancelOuter 36 3 h4_0 h144_12
  have h256_123 : ∀ t, F (256 * t + 123) ↔ F t := recode 123 h81_39 h256_14 h81_35 rfl
  have h36_15 : ∀ t, F (36 * t + 15) ↔ F t := recode 15 h256_110 h36_3 h256_123 rfl
  have h324_4 : ∀ t, F (324 * t + 4) ↔ F t := combine h36_0 h9_4
  have h324_157 : ∀ t, F (324 * t + 157) ↔ F t := recode 157 h64_31 h324_4 h64_0 rfl
  have h36_17 : ∀ t, F (36 * t + 17) ↔ F t := cancelOuter 36 17 h9_4 h324_157

  have case9_0 (t : ℕ) (e : n = 9 * t + 0) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨1 * t + 0, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 0) ↔ F (1 * t + 0) := moveLabel h9_0 1 0 t
  have case9_1 (t : ℕ) (e : n = 9 * t + 1) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨1 * t + 0, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 1) ↔ F (1 * t + 0) := moveLabel h9_1 1 0 t
  have case9_2 (t : ℕ) (e : n = 9 * t + 2) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨4 * t + 1, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 2) ↔ F (144 * t + 39) := (moveLabel h16_7 9 2 t).symm
      _ ↔ F (4 * t + 1) := moveLabel h36_3 4 1 t
  have case9_3 (t : ℕ) (e : n = 9 * t + 3) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨4 * t + 1, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 3) ↔ F (144 * t + 55) := (moveLabel h16_7 9 3 t).symm
      _ ↔ F (16 * t + 6) := moveLabel h9_1 16 6 t
      _ ↔ F (144 * t + 54) := (moveLabel h9_0 16 6 t).symm
      _ ↔ F (1296 * t + 487) := (moveLabel h9_1 144 54 t).symm
      _ ↔ F (81 * t + 30) := moveLabel h16_7 81 30 t
      _ ↔ F (1296 * t + 481) := (moveLabel h16_1 81 30 t).symm
      _ ↔ F (144 * t + 53) := moveLabel h9_4 144 53 t
      _ ↔ F (4 * t + 1) := moveLabel h36_17 4 1 t
  have case9_4 (t : ℕ) (e : n = 9 * t + 4) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨1 * t + 0, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 4) ↔ F (1 * t + 0) := moveLabel h9_4 1 0 t
  have case9_5 (t : ℕ) (e : n = 9 * t + 5) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨4 * t + 2, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 5) ↔ F (144 * t + 87) := (moveLabel h16_7 9 5 t).symm
      _ ↔ F (4 * t + 2) := moveLabel h36_15 4 2 t
  have case9_7 (t : ℕ) (e : n = 9 * t + 7) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨4 * t + 3, by omega, ?_⟩
    rw [e]
    calc
      F (9 * t + 7) ↔ F (36 * t + 28) := (moveLabel h4_0 9 7 t).symm
      _ ↔ F (4 * t + 3) := moveLabel h9_1 4 3 t
  have case36_6 (t : ℕ) (e : n = 36 * t + 6) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨16 * t + 3, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 6) ↔ F (1296 * t + 233) := (moveLabel h36_17 36 6 t).symm
      _ ↔ F (20736 * t + 3730) := (moveLabel h16_2 1296 233 t).symm
      _ ↔ F (2304 * t + 414) := moveLabel h9_4 2304 414 t
      _ ↔ F (256 * t + 46) := moveLabel h9_0 256 46 t
      _ ↔ F (2304 * t + 418) := (moveLabel h9_4 256 46 t).symm
      _ ↔ F (144 * t + 26) := moveLabel h16_2 144 26 t
      _ ↔ F (2304 * t + 423) := (moveLabel h16_7 144 26 t).symm
      _ ↔ F (256 * t + 47) := moveLabel h9_0 256 47 t
      _ ↔ F (2304 * t + 427) := (moveLabel h9_4 256 47 t).symm
      _ ↔ F (20736 * t + 3847) := (moveLabel h9_4 2304 427 t).symm
      _ ↔ F (1296 * t + 240) := moveLabel h16_7 1296 240 t
      _ ↔ F (81 * t + 15) := moveLabel h16_0 81 15 t
      _ ↔ F (1296 * t + 247) := (moveLabel h16_7 81 15 t).symm
      _ ↔ F (144 * t + 27) := moveLabel h9_4 144 27 t
      _ ↔ F (16 * t + 3) := moveLabel h9_0 16 3 t
  have case36_8 (t : ℕ) (e : n = 36 * t + 8) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨9 * t + 2, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 8) ↔ F (9 * t + 2) := moveLabel h4_0 9 2 t
  have case36_15 (t : ℕ) (e : n = 36 * t + 15) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨1 * t + 0, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 15) ↔ F (1 * t + 0) := moveLabel h36_15 1 0 t
  have case36_17 (t : ℕ) (e : n = 36 * t + 17) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨1 * t + 0, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 17) ↔ F (1 * t + 0) := moveLabel h36_17 1 0 t
  have case36_24 (t : ℕ) (e : n = 36 * t + 24) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨9 * t + 6, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 24) ↔ F (9 * t + 6) := moveLabel h4_0 9 6 t
  have case36_26 (t : ℕ) (e : n = 36 * t + 26) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨9 * t + 6, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 26) ↔ F (576 * t + 418) := (moveLabel h16_2 36 26 t).symm
      _ ↔ F (64 * t + 46) := moveLabel h9_4 64 46 t
      _ ↔ F (576 * t + 414) := (moveLabel h9_0 64 46 t).symm
      _ ↔ F (5184 * t + 3730) := (moveLabel h9_4 576 414 t).symm
      _ ↔ F (324 * t + 233) := moveLabel h16_2 324 233 t
      _ ↔ F (9 * t + 6) := moveLabel h36_17 9 6 t
  have case36_33 (t : ℕ) (e : n = 36 * t + 33) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨9 * t + 8, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 33) ↔ F (1296 * t + 1191) := (moveLabel h36_3 36 33 t).symm
      _ ↔ F (81 * t + 74) := moveLabel h16_7 81 74 t
      _ ↔ F (324 * t + 296) := (moveLabel h4_0 81 74 t).symm
      _ ↔ F (5184 * t + 4738) := (moveLabel h16_2 324 296 t).symm
      _ ↔ F (576 * t + 526) := moveLabel h9_4 576 526 t
      _ ↔ F (64 * t + 58) := moveLabel h9_4 64 58 t
      _ ↔ F (576 * t + 522) := (moveLabel h9_0 64 58 t).symm
      _ ↔ F (20736 * t + 18807) := (moveLabel h36_15 576 522 t).symm
      _ ↔ F (1296 * t + 1175) := moveLabel h16_7 1296 1175 t
      _ ↔ F (81 * t + 73) := moveLabel h16_7 81 73 t
      _ ↔ F (9 * t + 8) := moveLabel h9_1 9 8 t
  have case36_35 (t : ℕ) (e : n = 36 * t + 35) : ∃ k < n, (F n ↔ F k) := by
    refine ⟨16 * t + 15, by omega, ?_⟩
    rw [e]
    calc
      F (36 * t + 35) ↔ F (576 * t + 562) := (moveLabel h16_2 36 35 t).symm
      _ ↔ F (64 * t + 62) := moveLabel h9_4 64 62 t
      _ ↔ F (576 * t + 558) := (moveLabel h9_0 64 62 t).symm
      _ ↔ F (5184 * t + 5022) := (moveLabel h9_0 576 558 t).symm
      _ ↔ F (46656 * t + 45202) := (moveLabel h9_4 5184 5022 t).symm
      _ ↔ F (2916 * t + 2825) := moveLabel h16_2 2916 2825 t
      _ ↔ F (81 * t + 78) := moveLabel h36_17 81 78 t
      _ ↔ F (1296 * t + 1255) := (moveLabel h16_7 81 78 t).symm
      _ ↔ F (144 * t + 139) := moveLabel h9_4 144 139 t
      _ ↔ F (16 * t + 15) := moveLabel h9_4 16 15 t
  have hr : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h
  · exact case9_0 (n / 9) (by omega)
  · exact case9_1 (n / 9) (by omega)
  · exact case9_2 (n / 9) (by omega)
  · exact case9_3 (n / 9) (by omega)
  · exact case9_4 (n / 9) (by omega)
  · exact case9_5 (n / 9) (by omega)
  · have hs : n / 9 % 4 = 0 ∨ n / 9 % 4 = 1 ∨ n / 9 % 4 = 2 ∨ n / 9 % 4 = 3 := by omega
    rcases hs with g | g | g | g
    · exact case36_6 (n / 9 / 4) (by omega)
    · exact case36_15 (n / 9 / 4) (by omega)
    · exact case36_24 (n / 9 / 4) (by omega)
    · exact case36_33 (n / 9 / 4) (by omega)
  · exact case9_7 (n / 9) (by omega)
  · have hs : n / 9 % 4 = 0 ∨ n / 9 % 4 = 1 ∨ n / 9 % 4 = 2 ∨ n / 9 % 4 = 3 := by omega
    rcases hs with g | g | g | g
    · exact case36_8 (n / 9 / 4) (by omega)
    · exact case36_17 (n / 9 / 4) (by omega)
    · exact case36_26 (n / 9 / 4) (by omega)
    · exact case36_35 (n / 9 / 4) (by omega)

theorem singleLabel (F : ℕ → Prop)
    (h4 : ∀ t, F (4 * t + 0) ↔ F t)
    (h9 : ∀ t, F (9 * t + 0) ↔ F t)
    (h94 : ∀ t, F (9 * t + 4) ↔ F t)
    (n : ℕ) : F n ↔ F 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 0
    · rw [e]
    obtain ⟨k, hk, eq⟩ := affineDescent F h4 h9 h94 n (Nat.pos_of_ne_zero e)
    exact eq.trans (ih k hk)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a269304_R1.H2 := by
  intro h1 h2 h3
  let G : ℕ → Prop := fun n => ∃ i j : ℕ, (step^[i]) n = (step^[j]) 7
  let F : ℕ → Prop := fun y => G (6 * y + 3)
  have shift : ∀ t, F (9 * t + 4) ↔ F t := by
    intro t
    change G (6 * (9 * t + 4) + 3) ↔ G (6 * t + 3)
    rw [show 6 * (9 * t + 4) + 3 = 9 * (6 * t + 3) by ring]
    exact h3 (6 * t + 3) (Or.inr (by omega))
  have stable : ∀ t, F t ↔ F 0 := singleLabel F h1 h2 shift
  have atSeven : G 7 := ⟨0, 0, rfl⟩
  have atTen : F 10 := (h3 7 (Or.inl rfl)).mpr atSeven
  have allF (t : ℕ) : F t := (stable t).mpr ((stable 10).mp atTen)
  dsimp only [OMA.R_oeis_a269304_R1.H2]
  intro n hn hgt _
  refine ⟨7, hgt, ?_, ?_⟩
  · exact ⟨le_rfl, Or.inl rfl⟩
  · have hc : n % 6 = 1 ∨ n % 6 = 3 := hn.2
    apply (h3 n hc).mp
    change G (9 * n)
    rcases hc with hc | hc
    · rw [show 9 * n = 6 * (9 * (n / 6) + 1) + 3 by omega]
      exact allF (9 * (n / 6) + 1)
    · rw [show 9 * n = 6 * (9 * (n / 6) + 4) + 3 by omega]
      exact allF (9 * (n / 6) + 4)

end OMA.R_oeis_a269304_R1_H2_R2
