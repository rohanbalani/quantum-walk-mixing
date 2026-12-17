/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import QuantumWalkMixing.Chain
public import Mathlib.Tactic.NormNum.Prime

/-!
# Schanuel's conjecture implies the Ahmadi–Belk–Tamon–Wendler conjecture

For each odd `n` with `5 ≤ n ≤ 25` this file gives a certificate for `no_uniform_of_chain`:

* `redN`: the power-basis coordinates of `ζ^m` for `φ(n) ≤ m < n`, with a proof `redN_spec`
  from the relations `∑_{j<p} ζ^(k + j n/p) = 0` for primes `p ∣ n`;
* `wN`, `chainN`: a chain of integer weight vectors from `wN` to `-wN`, two to four steps long.

Lean checks each chain by `decide +kernel`; the data were found by a computer search
(`scripts/gen_small_cycles.py`), which therefore need not be trusted.

Together with the even cycles (`EvenCycleMixing.even_cycle_no_uniform_mixing`, unconditional) and
`n ≥ 26` (`cycle_no_uniform_mixing_of_schanuel`), this gives `cycle_mixing_of_schanuel`: assuming
Schanuel's conjecture, no cycle `C_n` with `n ≥ 5` admits uniform mixing. This is the statement
`cycle_mixing` of formal-conjectures with Schanuel's conjecture as a hypothesis.
-/

@[expose] public noncomputable section

namespace AllCycles

open EvenCycleMixing

/-! ### `C_5` -/

/-- Power-basis coordinates of `ζ^4` in `ℚ(ζ_5)`. -/
def red5 : Fin 1 → Fin 4 → ℤ :=
  ![![-1, -1, -1, -1]]

lemma red5_spec : ∀ i : Fin (5 - 4),
    zetaK 5 ^ (4 + (i : ℕ)) = ∑ j, (red5 i j : ℚ) • zetaK 5 ^ (j : ℕ) := by
  have r5_0 := sum_zetaK_pow 5 5 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r5_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red5]
    linear_combination r5_0

/-- Start weight of the chain for `C_5`. -/
def w5 : Fin 4 → ℤ := ![1, 0, 0, 0]

/-- A chain of weights from `w5` to `-w5` for `C_5`. -/
def chain5 : List (Fin 5 × Fin 5 × (Fin 4 → ℤ) × Bool) :=
  [(1, 4, ![1, 0, 0, 1], true),
   (2, 1, ![0, 0, 0, 1], true),
   (1, 1, ![-1, 0, 1, 1], true),
   (2, 0, -w5, false)]

/-- Assuming Schanuel's conjecture, `C_5` does not admit uniform mixing. -/
theorem no_uniform_mixing_5 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 5 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 5 = 4 := by decide
  have hc : chainOK 5 (pTab 5 red5) w5 chain5 = true := by decide +kernel
  exact no_uniform_of_chain 5 hS (by norm_num) hd red5 red5_spec w5 chain5 hc rfl

/-! ### `C_7` -/

/-- Power-basis coordinates of `ζ^6` in `ℚ(ζ_7)`. -/
def red7 : Fin 1 → Fin 6 → ℤ :=
  ![![-1, -1, -1, -1, -1, -1]]

lemma red7_spec : ∀ i : Fin (7 - 6),
    zetaK 7 ^ (6 + (i : ℕ)) = ∑ j, (red7 i j : ℚ) • zetaK 7 ^ (j : ℕ) := by
  have r7_0 := sum_zetaK_pow 7 7 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r7_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red7]
    linear_combination r7_0

/-- Start weight of the chain for `C_7`. -/
def w7 : Fin 6 → ℤ := ![-1, 0, -1, 0, 0, 0]

/-- A chain of weights from `w7` to `-w7` for `C_7`. -/
def chain7 : List (Fin 7 × Fin 7 × (Fin 6 → ℤ) × Bool) :=
  [(1, 0, ![-1, 0, 0, 0, 0, 0], true),
   (3, 0, ![-1, 0, 0, 1, 1, 0], true),
   (2, 1, -w7, false)]

/-- Assuming Schanuel's conjecture, `C_7` does not admit uniform mixing. -/
theorem no_uniform_mixing_7 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 7 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 7 = 6 := by decide
  have hc : chainOK 7 (pTab 7 red7) w7 chain7 = true := by decide +kernel
  exact no_uniform_of_chain 7 hS (by norm_num) hd red7 red7_spec w7 chain7 hc rfl

/-! ### `C_9` -/

/-- Power-basis coordinates of `ζ^6, …, ζ^8` in `ℚ(ζ_9)`. -/
def red9 : Fin 3 → Fin 6 → ℤ :=
  ![![-1, 0, 0, -1, 0, 0],
    ![0, -1, 0, 0, -1, 0],
    ![0, 0, -1, 0, 0, -1]]

lemma red9_spec : ∀ i : Fin (9 - 6),
    zetaK 9 ^ (6 + (i : ℕ)) = ∑ j, (red9 i j : ℚ) • zetaK 9 ^ (j : ℕ) := by
  have r3_0 := sum_zetaK_pow 9 3 (by norm_num) (by norm_num) 0
  have r3_1 := sum_zetaK_pow 9 3 (by norm_num) (by norm_num) 1
  have r3_2 := sum_zetaK_pow 9 3 (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at r3_0 r3_1 r3_2
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red9]
    linear_combination r3_0
  · simp [Fin.sum_univ_succ, red9]
    linear_combination r3_1
  · simp [Fin.sum_univ_succ, red9]
    linear_combination r3_2

/-- Start weight of the chain for `C_9`. -/
def w9 : Fin 6 → ℤ := ![0, 0, 0, 0, -1, -1]

/-- A chain of weights from `w9` to `-w9` for `C_9`. -/
def chain9 : List (Fin 9 × Fin 9 × (Fin 6 → ℤ) × Bool) :=
  [(2, 5, ![1, 0, 0, 0, -1, 0], true),
   (3, 6, ![1, 0, 0, 0, 0, 1], true),
   (4, 1, -w9, false)]

/-- Assuming Schanuel's conjecture, `C_9` does not admit uniform mixing. -/
theorem no_uniform_mixing_9 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 9 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 9 = 6 := by decide
  have hc : chainOK 9 (pTab 9 red9) w9 chain9 = true := by decide +kernel
  exact no_uniform_of_chain 9 hS (by norm_num) hd red9 red9_spec w9 chain9 hc rfl

/-! ### `C_11` -/

/-- Power-basis coordinates of `ζ^10` in `ℚ(ζ_11)`. -/
def red11 : Fin 1 → Fin 10 → ℤ :=
  ![![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]

lemma red11_spec : ∀ i : Fin (11 - 10),
    zetaK 11 ^ (10 + (i : ℕ)) = ∑ j, (red11 i j : ℚ) • zetaK 11 ^ (j : ℕ) := by
  have r11_0 := sum_zetaK_pow 11 11 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r11_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red11]
    linear_combination r11_0

/-- Start weight of the chain for `C_11`. -/
def w11 : Fin 10 → ℤ := ![0, 0, 0, 0, -1, 0, -1, -1, 0, 1]

/-- A chain of weights from `w11` to `-w11` for `C_11`. -/
def chain11 : List (Fin 11 × Fin 11 × (Fin 10 → ℤ) × Bool) :=
  [(2, 7, ![0, 0, 1, 0, 0, 0, 1, -1, 0, 1], true),
   (4, 1, -w11, false)]

/-- Assuming Schanuel's conjecture, `C_11` does not admit uniform mixing. -/
theorem no_uniform_mixing_11 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 11 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 11 = 10 := by decide
  have hc : chainOK 11 (pTab 11 red11) w11 chain11 = true := by decide +kernel
  exact no_uniform_of_chain 11 hS (by norm_num) hd red11 red11_spec w11 chain11 hc rfl

/-! ### `C_13` -/

/-- Power-basis coordinates of `ζ^12` in `ℚ(ζ_13)`. -/
def red13 : Fin 1 → Fin 12 → ℤ :=
  ![![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]

lemma red13_spec : ∀ i : Fin (13 - 12),
    zetaK 13 ^ (12 + (i : ℕ)) = ∑ j, (red13 i j : ℚ) • zetaK 13 ^ (j : ℕ) := by
  have r13_0 := sum_zetaK_pow 13 13 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r13_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red13]
    linear_combination r13_0

/-- Start weight of the chain for `C_13`. -/
def w13 : Fin 12 → ℤ := ![-1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, -1]

/-- A chain of weights from `w13` to `-w13` for `C_13`. -/
def chain13 : List (Fin 13 × Fin 13 × (Fin 12 → ℤ) × Bool) :=
  [(4, 10, ![1, 0, 0, -1, 1, 0, -1, 0, 0, 0, 0, -1], true),
   (6, 7, -w13, false)]

/-- Assuming Schanuel's conjecture, `C_13` does not admit uniform mixing. -/
theorem no_uniform_mixing_13 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 13 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 13 = 12 := by decide
  have hc : chainOK 13 (pTab 13 red13) w13 chain13 = true := by decide +kernel
  exact no_uniform_of_chain 13 hS (by norm_num) hd red13 red13_spec w13 chain13 hc rfl

/-! ### `C_15` -/

/-- Power-basis coordinates of `ζ^8, …, ζ^14` in `ℚ(ζ_15)`. -/
def red15 : Fin 7 → Fin 8 → ℤ :=
  ![![-1, 1, 0, -1, 1, -1, 0, 1],
    ![-1, 0, 1, -1, 0, 0, -1, 1],
    ![-1, 0, 0, 0, 0, -1, 0, 0],
    ![0, -1, 0, 0, 0, 0, -1, 0],
    ![0, 0, -1, 0, 0, 0, 0, -1],
    ![1, -1, 0, 0, -1, 1, 0, -1],
    ![1, 0, -1, 1, -1, 0, 1, -1]]

lemma red15_spec : ∀ i : Fin (15 - 8),
    zetaK 15 ^ (8 + (i : ℕ)) = ∑ j, (red15 i j : ℚ) • zetaK 15 ^ (j : ℕ) := by
  have r3_0 := sum_zetaK_pow 15 3 (by norm_num) (by norm_num) 0
  have r3_1 := sum_zetaK_pow 15 3 (by norm_num) (by norm_num) 1
  have r3_2 := sum_zetaK_pow 15 3 (by norm_num) (by norm_num) 2
  have r3_3 := sum_zetaK_pow 15 3 (by norm_num) (by norm_num) 3
  have r3_4 := sum_zetaK_pow 15 3 (by norm_num) (by norm_num) 4
  have r5_0 := sum_zetaK_pow 15 5 (by norm_num) (by norm_num) 0
  have r5_1 := sum_zetaK_pow 15 5 (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at r3_0 r3_1 r3_2 r3_3 r3_4 r5_0 r5_1
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r3_0 + r3_3 - r5_1
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r5_0 - r3_2
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r3_0
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r3_1
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r3_2
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r5_1 - r3_0
  · simp [Fin.sum_univ_succ, red15]
    linear_combination r3_2 + r3_4 - r5_0

/-- Start weight of the chain for `C_15`. -/
def w15 : Fin 8 → ℤ := ![0, 0, 0, 0, -1, 0, 0, -1]

/-- A chain of weights from `w15` to `-w15` for `C_15`. -/
def chain15 : List (Fin 15 × Fin 15 × (Fin 8 → ℤ) × Bool) :=
  [(5, 8, ![1, 0, 0, 0, 0, 1, 0, 0], true),
   (1, 12, ![0, 0, 1, 0, -1, 0, 0, 1], true),
   (4, 3, -w15, false)]

/-- Assuming Schanuel's conjecture, `C_15` does not admit uniform mixing. -/
theorem no_uniform_mixing_15 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 15 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 15 = 8 := by decide
  have hc : chainOK 15 (pTab 15 red15) w15 chain15 = true := by decide +kernel
  exact no_uniform_of_chain 15 hS (by norm_num) hd red15 red15_spec w15 chain15 hc rfl

/-! ### `C_17` -/

/-- Power-basis coordinates of `ζ^16` in `ℚ(ζ_17)`. -/
def red17 : Fin 1 → Fin 16 → ℤ :=
  ![![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]

lemma red17_spec : ∀ i : Fin (17 - 16),
    zetaK 17 ^ (16 + (i : ℕ)) = ∑ j, (red17 i j : ℚ) • zetaK 17 ^ (j : ℕ) := by
  have r17_0 := sum_zetaK_pow 17 17 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r17_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red17]
    linear_combination r17_0

/-- Start weight of the chain for `C_17`. -/
def w17 : Fin 16 → ℤ := ![0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0]

/-- A chain of weights from `w17` to `-w17` for `C_17`. -/
def chain17 : List (Fin 17 × Fin 17 × (Fin 16 → ℤ) × Bool) :=
  [(8, 8, ![0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, -1, 0, 0], true),
   (2, 4, -w17, false)]

/-- Assuming Schanuel's conjecture, `C_17` does not admit uniform mixing. -/
theorem no_uniform_mixing_17 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 17 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 17 = 16 := by decide
  have hc : chainOK 17 (pTab 17 red17) w17 chain17 = true := by decide +kernel
  exact no_uniform_of_chain 17 hS (by norm_num) hd red17 red17_spec w17 chain17 hc rfl

/-! ### `C_19` -/

/-- Power-basis coordinates of `ζ^18` in `ℚ(ζ_19)`. -/
def red19 : Fin 1 → Fin 18 → ℤ :=
  ![![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]

lemma red19_spec : ∀ i : Fin (19 - 18),
    zetaK 19 ^ (18 + (i : ℕ)) = ∑ j, (red19 i j : ℚ) • zetaK 19 ^ (j : ℕ) := by
  have r19_0 := sum_zetaK_pow 19 19 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r19_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red19]
    linear_combination r19_0

/-- Start weight of the chain for `C_19`. -/
def w19 : Fin 18 → ℤ := ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0]

/-- A chain of weights from `w19` to `-w19` for `C_19`. -/
def chain19 : List (Fin 19 × Fin 19 × (Fin 18 → ℤ) × Bool) :=
  [(8, 11, ![1, -1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1], true),
   (3, 1, -w19, false)]

/-- Assuming Schanuel's conjecture, `C_19` does not admit uniform mixing. -/
theorem no_uniform_mixing_19 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 19 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 19 = 18 := by decide
  have hc : chainOK 19 (pTab 19 red19) w19 chain19 = true := by decide +kernel
  exact no_uniform_of_chain 19 hS (by norm_num) hd red19 red19_spec w19 chain19 hc rfl

/-! ### `C_21` -/

/-- Power-basis coordinates of `ζ^12, …, ζ^20` in `ℚ(ζ_21)`. -/
def red21 : Fin 9 → Fin 12 → ℤ :=
  ![![-1, 1, 0, -1, 1, 0, -1, 0, 1, -1, 0, 1],
    ![-1, 0, 1, -1, 0, 1, -1, -1, 1, 0, -1, 1],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
    ![1, -1, 0, 1, -1, -1, 1, 0, -1, 1, 0, -1],
    ![1, 0, -1, 1, 0, -1, 0, 1, -1, 0, 1, -1]]

lemma red21_spec : ∀ i : Fin (21 - 12),
    zetaK 21 ^ (12 + (i : ℕ)) = ∑ j, (red21 i j : ℚ) • zetaK 21 ^ (j : ℕ) := by
  have r3_0 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 0
  have r3_1 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 1
  have r3_2 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 2
  have r3_3 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 3
  have r3_4 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 4
  have r3_5 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 5
  have r3_6 := sum_zetaK_pow 21 3 (by norm_num) (by norm_num) 6
  have r7_0 := sum_zetaK_pow 21 7 (by norm_num) (by norm_num) 0
  have r7_1 := sum_zetaK_pow 21 7 (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at r3_0 r3_1 r3_2 r3_3 r3_4 r3_5 r3_6 r7_0 r7_1
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r7_0 - r3_1 - r3_4
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r7_0 + r7_1 - r3_1 - r3_2 - r3_4 - r3_5
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_0
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_1
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_2
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_3
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_4
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_1 + r3_4 + r3_5 - r7_0
  · simp [Fin.sum_univ_succ, red21]
    linear_combination r3_1 + r3_2 + r3_4 + r3_5 + r3_6 - r7_0 - r7_1

/-- Start weight of the chain for `C_21`. -/
def w21 : Fin 12 → ℤ := ![-1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- A chain of weights from `w21` to `-w21` for `C_21`. -/
def chain21 : List (Fin 21 × Fin 21 × (Fin 12 → ℤ) × Bool) :=
  [(2, 0, ![-1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1], true),
   (9, 13, -w21, false)]

/-- Assuming Schanuel's conjecture, `C_21` does not admit uniform mixing. -/
theorem no_uniform_mixing_21 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 21 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 21 = 12 := by decide
  have hc : chainOK 21 (pTab 21 red21) w21 chain21 = true := by decide +kernel
  exact no_uniform_of_chain 21 hS (by norm_num) hd red21 red21_spec w21 chain21 hc rfl

/-! ### `C_23` -/

/-- Power-basis coordinates of `ζ^22` in `ℚ(ζ_23)`. -/
def red23 : Fin 1 → Fin 22 → ℤ :=
  ![![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]

lemma red23_spec : ∀ i : Fin (23 - 22),
    zetaK 23 ^ (22 + (i : ℕ)) = ∑ j, (red23 i j : ℚ) • zetaK 23 ^ (j : ℕ) := by
  have r23_0 := sum_zetaK_pow 23 23 (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at r23_0
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red23]
    linear_combination r23_0

/-- Start weight of the chain for `C_23`. -/
def w23 : Fin 22 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0]

/-- A chain of weights from `w23` to `-w23` for `C_23`. -/
def chain23 : List (Fin 23 × Fin 23 × (Fin 22 → ℤ) × Bool) :=
  [(2, 10, ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], true),
   (5, 19, -w23, false)]

/-- Assuming Schanuel's conjecture, `C_23` does not admit uniform mixing. -/
theorem no_uniform_mixing_23 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 23 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 23 = 22 := by decide
  have hc : chainOK 23 (pTab 23 red23) w23 chain23 = true := by decide +kernel
  exact no_uniform_of_chain 23 hS (by norm_num) hd red23 red23_spec w23 chain23 hc rfl

/-! ### `C_25` -/

/-- Power-basis coordinates of `ζ^20, …, ζ^24` in `ℚ(ζ_25)`. -/
def red25 : Fin 5 → Fin 20 → ℤ :=
  ![![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1]]

lemma red25_spec : ∀ i : Fin (25 - 20),
    zetaK 25 ^ (20 + (i : ℕ)) = ∑ j, (red25 i j : ℚ) • zetaK 25 ^ (j : ℕ) := by
  have r5_0 := sum_zetaK_pow 25 5 (by norm_num) (by norm_num) 0
  have r5_1 := sum_zetaK_pow 25 5 (by norm_num) (by norm_num) 1
  have r5_2 := sum_zetaK_pow 25 5 (by norm_num) (by norm_num) 2
  have r5_3 := sum_zetaK_pow 25 5 (by norm_num) (by norm_num) 3
  have r5_4 := sum_zetaK_pow 25 5 (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at r5_0 r5_1 r5_2 r5_3 r5_4
  intro i
  fin_cases i
  · simp [Fin.sum_univ_succ, red25]
    linear_combination r5_0
  · simp [Fin.sum_univ_succ, red25]
    linear_combination r5_1
  · simp [Fin.sum_univ_succ, red25]
    linear_combination r5_2
  · simp [Fin.sum_univ_succ, red25]
    linear_combination r5_3
  · simp [Fin.sum_univ_succ, red25]
    linear_combination r5_4

/-- Start weight of the chain for `C_25`. -/
def w25 : Fin 20 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1]

/-- A chain of weights from `w25` to `-w25` for `C_25`. -/
def chain25 : List (Fin 25 × Fin 25 × (Fin 20 → ℤ) × Bool) :=
  [(6, 23, ![0, -1, 0, -1, 0, 0, -1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], true),
   (8, 1, -w25, false)]

/-- Assuming Schanuel's conjecture, `C_25` does not admit uniform mixing. -/
theorem no_uniform_mixing_25 (hS : SchanuelConjecture) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition 25 t j ⟨0, by omega⟩) := by
  have hd : Nat.totient 25 = 20 := by decide
  have hc : chainOK 25 (pTab 25 red25) w25 chain25 = true := by decide +kernel
  exact no_uniform_of_chain 25 hS (by norm_num) hd red25 red25_spec w25 chain25 hc rfl

/-! ### All cycles -/

/-- **Main theorem.** Assuming Schanuel's conjecture, no cycle `C_n` with `n ≥ 5` admits
instantaneous uniform mixing. The statement is `cycle_mixing` of formal-conjectures
(`FormalConjectures/Arxiv/quant-ph.0209106/CycleMixing.lean`), the conjecture of Ahmadi, Belk,
Tamon and Wendler, with Schanuel's conjecture as a hypothesis. -/
theorem cycle_mixing_of_schanuel (hS : SchanuelConjecture) (n : ℕ) (hn : 5 ≤ n) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition n t j ⟨0, by omega⟩) := by
  rcases Nat.even_or_odd n with he | ho
  · exact even_cycle_no_uniform_mixing n (by obtain ⟨k, hk⟩ := he; omega) he
  by_cases h26 : 26 ≤ n
  · exact cycle_no_uniform_mixing_of_schanuel hS n h26
  have hlt : n < 26 := by omega
  interval_cases n
  all_goals first
    | exact no_uniform_mixing_5 hS | exact no_uniform_mixing_7 hS | exact no_uniform_mixing_9 hS
    | exact no_uniform_mixing_11 hS | exact no_uniform_mixing_13 hS
    | exact no_uniform_mixing_15 hS | exact no_uniform_mixing_17 hS
    | exact no_uniform_mixing_19 hS | exact no_uniform_mixing_21 hS
    | exact no_uniform_mixing_23 hS | exact no_uniform_mixing_25 hS
    | (exfalso; obtain ⟨k, hk⟩ := ho; omega)

end AllCycles
