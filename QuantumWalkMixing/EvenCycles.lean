/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

/-!
# No (ε-)uniform mixing for continuous-time quantum walks on even cycles

Checked with Lean `v4.36.0` and Mathlib `v4.36.0` (see `lean-toolchain` and `lake-manifest.json`).
No `sorry`; `#print axioms` on the main results gives only `propext`, `Classical.choice`,
`Quot.sound`.  The proof and this formalization were developed with Claude (Anthropic).

## Setting

Let `n = m + m` and let `c : ℤ/n → ℝ` be real weights with `c (-s) = c s` and `c s = 0` for even `s`
(a weighted *bipartite circulant*; the cycle `C_n` with the formal-conjectures Hamiltonian `A/2` is
`c (±1) = 1/2`).  Let `H = circ c` (so `H i j = c (i - j)`) and `U t = exp (-i t H)`.
`P j t = |U t j 0|²` is the probability of finding the walker, started at vertex `0`, at vertex `j`.

## Main theorem (`bipartite_circulant_deviation`, `even_cycle_deviation`)

If `n ≥ 6`, then for every real `t` some vertex `j` has `|n * P j t - 1| ≥ 1/n`,
i.e. `|P j t - 1/n| ≥ 1/n²`.

## Corollaries

* `even_cycle_not_eps_uniform`: no even cycle `C_n` with `n ≥ 6` admits ε-uniform mixing.
  Monterde (arXiv:2603.20977, Thm 9) excludes `n ≢ 0 (mod 4)` and, for singular integer-weighted
  graphs, `n` not an even perfect square; this left `C_n` with `n = 4a²`, `a ≥ 2`
  (`C₁₆, C₃₆, C₆₄, …`) open, and arbitrary real weights open whenever `4 ∣ n`.
* `even_cycle_no_uniform_mixing`: the even case of the Ahmadi–Belk–Tamon–Wendler conjecture,
  stated with the definitions of `cycle_mixing` in google-deepmind/formal-conjectures
  (`FormalConjectures/Arxiv/quant-ph.0209106/CycleMixing.lean`), copied verbatim below.
  Godsil–Mullin–Roy (2017) proved this case (using Gelfond–Schneider when `4 ∣ n`); the proof
  here uses no transcendence theory.

## Proof

1. *Diagonalise.*  With `ω = exp (2πi/n)`, `H = F * diag μ * F⁻¹` where `F j k = ω^(j k)` and
   `μ k = ∑ s, c s * ω^(-(s k))`.  Hence `n * U t j 0 = zhat j := ∑ k, ω^(j k) * z k` with
   `z k = exp (-i t μ k)`.
2. *Symmetries.*  `μ` is real and even, so `‖z k‖ = 1` and `z (-k) = z k`.  Because `c` lives on
   odd residues, `μ (k + m) = -μ k`, so `z (k + m) = conj (z k)`.  Therefore
   `conj (zhat j) = (-1)^j * zhat j`: `zhat j = r j` for even `j` and `zhat j = i * r j` for odd
   `j`, with `r` real and `r (-j) = r j`.  Unitarity gives
   `∑ j, zhat (j + l) * conj (zhat j) = n² [l = 0]`, so `∑ j, r (j + l) * r j = 0` for every even
   `l ≠ 0`.
3. *Rounding.*  Suppose `|n * P j t - 1| < 1/n` for all `j`, i.e. `|r j ^ 2 - n| < 1`.  Let
   `σ j = sign (r j)`.  For `a, b ≥ 0` with `|a² - n| < 1` and `|b² - n| < 1` we have
   `|a b - n| < 1`, so every term of `∑ j, (r (j + l) * r j - n * σ (j + l) * σ j)` has absolute
   value `< 1`.  For even `l ≠ 0` this gives `|n * AC l| < n`, so the integer
   `AC l = ∑ j, σ (j + l) * σ j` is `0`.
4. *Combinatorics* (`comb_key`).  A symmetric `σ : ℤ/n → {±1}` with `AC l = 0` for all even
   `l ≠ 0` forces `n ≤ 4`.  Writing `σ = 1 - 2 s` gives `AC l ≡ n (mod 4)`, which rules out
   `n ≡ 2 (mod 4)`.  If `4 ∣ n`, put `M = n/2`.  For `e ∉ {0, M}`, pairing `j ↔ 2e - j` in
   `∑ j, σ (2e - j) * σ j = AC (-2e) = 0` (fixed points `e`, `e + M`) shows
   `s e + s (e + M) ≡ ∑ s - n/4 (mod 2)`.  So `σ e * σ (e + M)` is the same sign `ε` for all such
   `e`, and `AC M = 2 σ 0 σ M + (n - 2) ε ≠ 0` because `n ≥ 8`.  Contradiction. ∎
-/

open Complex Matrix Finset

@[expose] public noncomputable section

namespace EvenCycleMixing

/-! ## Part 1: a combinatorial lemma about ±1 sequences -/


/-- In `Fin (m + m)`, the solutions of `j + j = 0` are exactly `0` and the "antipode" `m`. -/
lemma fin_add_self_eq_zero_iff {m : ℕ} [NeZero (m + m)] (j : Fin (m + m)) :
    j + j = 0 ↔ j = 0 ∨ j = ⟨m, by have := NeZero.ne (m + m); omega⟩ := by
  have hj := j.isLt
  simp only [Fin.ext_iff, Fin.val_add_eq_ite, Fin.val_zero]
  split_ifs <;> omega

/-- In `Fin (m + m)`, `j + j = e + e` iff `j = e` or `j = e + m`. -/
lemma fin_add_self_eq_add_self_iff {m : ℕ} [NeZero (m + m)] (e j : Fin (m + m)) :
    j + j = e + e ↔ j = e ∨ j = e + ⟨m, by have := NeZero.ne (m + m); omega⟩ := by
  have key : j + j = e + e ↔ (j - e) + (j - e) = 0 := by
    constructor
    · intro h
      have : (j - e) + (j - e) = (j + j) - (e + e) := by abel
      rw [this, h, sub_self]
    · intro h
      have : j + j = (j - e) + (j - e) + (e + e) := by abel
      rw [this, h, zero_add]
  rw [key, fin_add_self_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr (h.trans (add_comm _ _))
  · exact Or.inl h
  · exact Or.inr (h.trans (add_comm _ _))

/-- The value of the sum of two equal elements of `Fin (m + m)` is even. -/
lemma fin_val_add_self_even {m : ℕ} (e : Fin (m + m)) : (e + e : Fin (m + m)).val % 2 = 0 := by
  have he := e.isLt
  rw [Fin.val_add_eq_ite]; split_ifs <;> omega

/-- The core combinatorial fact.  Let `σ : ℤ/n → {±1}` be symmetric (`σ (-j) = σ j`) and suppose its
periodic autocorrelation vanishes at every nonzero *even* shift.  Then `n ≤ 4`. -/
theorem comb_key (n : ℕ) [NeZero n] (hn : 6 ≤ n) (he : Even n) (σ : Fin n → ℤ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hsym : ∀ j, σ (-j) = σ j)
    (hac : ∀ l : Fin n, Even (l : ℕ) → l ≠ 0 → ∑ j, σ (j + l) * σ j = 0) : False := by
  classical
  -- encode `σ = 1 - 2 s` with `s ∈ {0,1}`
  set s : Fin n → ℤ := fun j => if σ j = 1 then 0 else 1 with hs_def
  have hσs : ∀ j, σ j = 1 - 2 * s j := by
    intro j; rcases hσ j with h | h <;> simp [hs_def, h]
  have hs01 : ∀ j, s j = 0 ∨ s j = 1 := by
    intro j; simp only [hs_def]; split_ifs <;> simp
  have hssym : ∀ j, s (-j) = s j := by intro j; simp [hs_def, hsym]
  have hss : ∀ j, s j * s j = s j := by intro j; rcases hs01 j with h | h <;> simp [h]
  -- the autocorrelation in terms of `s`
  have hAC : ∀ l, ∑ j, σ (j + l) * σ j
      = (n : ℤ) - 4 * ∑ j, s j + 4 * ∑ j, s (j + l) * s j := by
    intro l
    have hshift : ∑ j, s (j + l) = ∑ j, s j :=
      Fintype.sum_equiv (Equiv.addRight l) _ _ (fun _ => rfl)
    have hexp : ∀ j, σ (j + l) * σ j
        = 1 - 2 * s (j + l) - 2 * s j + 4 * (s (j + l) * s j) := by
      intro j; rw [hσs, hσs]; ring
    calc ∑ j, σ (j + l) * σ j
        = ∑ j, ((1 : ℤ) - 2 * s (j + l) - 2 * s j + 4 * (s (j + l) * s j)) :=
          Finset.sum_congr rfl (fun j _ => hexp j)
      _ = ∑ _j : Fin n, (1 : ℤ) - 2 * ∑ j, s (j + l) - 2 * ∑ j, s j
            + 4 * ∑ j, s (j + l) * s j := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by rw [hshift]; simp; ring
  obtain ⟨m, rfl⟩ := he
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · ---------------- case `n = 4k` ----------------
    subst hk
    have hk2 : 2 ≤ k := by omega
    set M : Fin (k + k + (k + k)) := ⟨k + k, by omega⟩ with hM_def
    have hM0 : M ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [hM_def] at this; omega
    have hMM : M + M = 0 := by
      ext; simp [Fin.val_add, hM_def]
    have hnegM : -M = M := neg_eq_of_add_eq_zero_right hMM
    -- Step 1: for every `e` with `e + e ≠ 0`, `s e + s (e + M) ≡ A - k (mod 2)`.
    have hpar : ∀ e : Fin (k + k + (k + k)), e + e ≠ 0 →
        (2 : ℤ) ∣ (s e + s (e + M)) - ((∑ j, s j) - k) := by
      intro e hee
      have hl0 : -(e + e) ≠ 0 := neg_ne_zero.mpr hee
      have hleven : Even ((-(e + e) : Fin (k + k + (k + k))) : ℕ) := by
        have h1 : (e + e : Fin (k + k + (k + k))).val % 2 = 0 := fin_val_add_self_even e
        have h2 := (e + e : Fin (k + k + (k + k))).isLt
        have h3 : (e + e : Fin (k + k + (k + k))).val ≠ 0 :=
          fun h => hee (Fin.ext (by simpa using h))
        rw [Fin.val_neg']
        generalize (e + e : Fin (k + k + (k + k))).val = x at h1 h2 h3 ⊢
        rw [Nat.mod_eq_of_lt (by omega), Nat.even_iff]
        omega
      have h0 := hac (-(e + e)) hleven hl0
      rw [hAC] at h0
      -- rewrite the correlation sum via the symmetry of `s`
      have hconv : ∑ j, s (j + -(e + e)) * s j = ∑ j, s ((e + e) - j) * s j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1
        rw [← hssym (j + -(e + e))]
        congr 1
        abel
      rw [hconv] at h0
      -- mod-2 evaluation of the convolution sum by pairing `j ↔ c - j`
      have hfix : ∀ j, j + j = e + e ↔ j = e ∨ j = e + M := fun j =>
        fin_add_self_eq_add_self_iff e j
      have heM : e ≠ e + M := by
        intro h; apply hM0
        have h' := congrArg (fun x => x - e) h
        simp only [sub_self, add_sub_cancel_left] at h'
        exact h'.symm
      have hmod : (((∑ j, s ((e + e) - j) * s j : ℤ)) : ZMod 2)
          = ((s e + s (e + M) : ℤ) : ZMod 2) := by
        push_cast
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j + j = e + e)]
        have hP : Finset.univ.filter (fun j => j + j = e + e) = {e, e + M} := by
          ext j; simp [hfix]
        have hQ : ∑ j ∈ Finset.univ.filter (fun j => ¬ (j + j = e + e)),
            ((s ((e + e) - j) : ZMod 2) * (s j : ZMod 2)) = 0 := by
          refine Finset.sum_involution (fun j _ => (e + e) - j) ?_ ?_ ?_ ?_
          · intro j _
            have h1 : (e + e) - ((e + e) - j) = j := sub_sub_cancel (e + e) j
            rw [h1, mul_comm, ← two_mul]
            have h2 : (2 : ZMod 2) = 0 := rfl
            rw [h2, zero_mul]
          · intro j hj _ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            apply hj
            calc j + j = ((e + e) - j) + j := by rw [h]
              _ = e + e := by abel
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            intro h
            apply hj
            have h3 : j + j = (e + e) + (e + e) - (((e + e) - j) + ((e + e) - j)) := by abel
            rw [h3, h]; abel
          · intro j _
            exact sub_sub_cancel (e + e) j
        rw [hQ, add_zero, hP, Finset.sum_pair heM]
        have h1 : (e + e) - e = e := by abel
        have h2 : (e + e) - (e + M) = e + M := by
          have : (e + e) - (e + M) = e + -M := by abel
          rw [this, hnegM]
        rw [h1, h2, ← Int.cast_mul, ← Int.cast_mul, hss, hss]
      -- from `h0` the convolution sum equals `A - k`
      have hsum : ∑ j, s ((e + e) - j) * s j = (∑ j, s j) - k := by
        have : ((k + k + (k + k) : ℕ) : ℤ) = 4 * k := by push_cast; ring
        rw [this] at h0; linarith
      rw [hsum] at hmod
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((∑ j, s j) - k) (s e + s (e + M)) 2).mp hmod
      exact_mod_cast this
    -- Step 2: the product `σ e * σ (e + M)` is the same for all `e` with `e + e ≠ 0`.
    have hprod : ∀ e e' : Fin (k + k + (k + k)), e + e ≠ 0 → e' + e' ≠ 0 →
        σ e * σ (e + M) = σ e' * σ (e' + M) := by
      intro e e' he he'
      have h1 := hpar e he
      have h2 := hpar e' he'
      have hdvd : (2 : ℤ) ∣ (s e + s (e + M)) - (s e' + s (e' + M)) := by
        have := dvd_sub h1 h2
        have heq : (s e + s (e + M)) - (s e' + s (e' + M))
            = ((s e + s (e + M)) - ((∑ j, s j) - k))
              - ((s e' + s (e' + M)) - ((∑ j, s j) - k)) := by
          ring
        rw [heq]; exact this
      rw [hσs, hσs, hσs, hσs]
      rcases hs01 e with h₁ | h₁ <;> rcases hs01 (e + M) with h₂ | h₂ <;>
        rcases hs01 e' with h₃ | h₃ <;> rcases hs01 (e' + M) with h₄ | h₄ <;>
        rw [h₁, h₂, h₃, h₄] at hdvd ⊢ <;> revert hdvd <;> norm_num
    -- Step 3: evaluate the autocorrelation at the even shift `M`.
    have hMeven : Even (M : ℕ) := ⟨k, by simp [hM_def]⟩
    have h0 := hac M hMeven hM0
    set e1 : Fin (k + k + (k + k)) := ⟨1, by omega⟩ with he1
    have he1e1 : e1 + e1 ≠ 0 := by
      rw [Ne, fin_add_self_eq_zero_iff, not_or]
      constructor
      · intro h; have := congrArg Fin.val h; simp [he1] at this
      · intro h; have := congrArg Fin.val h; simp [he1] at this; omega
    set μ := σ e1 * σ (e1 + M) with hμ
    have hμ1 : μ = 1 ∨ μ = -1 := by
      rcases hσ e1 with h | h <;> rcases hσ (e1 + M) with h' | h' <;> simp [hμ, h, h']
    have hrest : ∀ j ∈ (Finset.univ.erase (0 : Fin (k + k + (k + k)))).erase M,
        σ (j + M) * σ j = μ := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hjj : j + j ≠ 0 := by
        rw [Ne, fin_add_self_eq_zero_iff, not_or]; exact ⟨hj.2, hj.1⟩
      rw [mul_comm]; exact hprod j e1 hjj he1e1
    have hcard : ((Finset.univ.erase (0 : Fin (k + k + (k + k)))).erase M).card
        = k + k + (k + k) - 2 := by
      rw [Finset.card_erase_of_mem (by simp [hM0]), Finset.card_erase_of_mem (by simp)]
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + k + (k + k)))),
      ← Finset.add_sum_erase _ _ (show M ∈ Finset.univ.erase 0 by simp [hM0]),
      Finset.sum_congr rfl hrest, Finset.sum_const, hcard, zero_add, hMM] at h0
    have hcast : ((k + k + (k + k) - 2 : ℕ) : ℤ) = 4 * k - 2 := by
      have : 2 ≤ k + k + (k + k) := by omega
      push_cast [Nat.cast_sub this]; ring
    rw [nsmul_eq_mul, hcast] at h0
    rcases hσ 0 with a | a <;> rcases hσ M with b | b <;> rcases hμ1 with c' | c' <;>
      rw [a, b, c'] at h0 <;> nlinarith
  · ---------------- case `n ≡ 2 (mod 4)` ----------------
    subst hk
    have hl0 : (⟨2, by omega⟩ : Fin (2 * k + 1 + (2 * k + 1))) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have h0 := hac ⟨2, by omega⟩ ⟨1, rfl⟩ hl0
    rw [hAC] at h0
    have : (((2 * k + 1 + (2 * k + 1) : ℕ)) : ℤ) = 4 * k + 2 := by push_cast; ring
    rw [this] at h0
    omega


/-! ## Part 2: diagonalising circulant Hamiltonians -/

section Spectral


variable {n : ℕ} [NeZero n]

/-- The primitive `n`-th root of unity `exp(2πi/n)`. -/
def ζ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma ζ_prim : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The additive character `k ↦ ζ^k` of `ℤ/n`. -/
def ω (n : ℕ) (k : Fin n) : ℂ := ζ n ^ (k : ℕ)

lemma ω_add (a b : Fin n) : ω n (a + b) = ω n a * ω n b := by
  unfold ω
  rw [Fin.val_add, ← pow_eq_pow_mod _ ζ_prim.pow_eq_one, pow_add]

lemma ω_zero : ω n 0 = 1 := by simp [ω]

lemma ω_neg_mul (a : Fin n) : ω n (-a) * ω n a = 1 := by
  rw [← ω_add, neg_add_cancel, ω_zero]

lemma ω_norm (a : Fin n) : ‖ω n a‖ = 1 := by
  simp [ω, norm_pow, ζ_prim.norm'_eq_one (NeZero.ne n)]

lemma ω_ne_zero (a : Fin n) : ω n a ≠ 0 := by
  intro h; have := ω_norm a; rw [h, norm_zero] at this; exact zero_ne_one this

lemma ω_conj (a : Fin n) : (starRingEnd ℂ) (ω n a) = ω n (-a) := by
  have h1 : (starRingEnd ℂ) (ω n a) * ω n a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ω_norm]; simp
  exact mul_right_cancel₀ (ω_ne_zero a) (h1.trans (ω_neg_mul a).symm)

/-- Orthogonality of characters. -/
lemma sum_ω_mul (c : Fin n) :
    ∑ k : Fin n, ω n (k * c) = if c = 0 then (n : ℂ) else 0 := by
  have hpow : ∀ k : Fin n, ω n (k * c) = (ζ n ^ (c : ℕ)) ^ (k : ℕ) := by
    intro k; unfold ω
    rw [Fin.val_mul, ← pow_eq_pow_mod _ ζ_prim.pow_eq_one, ← pow_mul, mul_comm]
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ζ n ^ (c : ℕ)) ^ i) n]
  split_ifs with hc
  · subst hc; simp
  · have hc' : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext (by simpa using h))
    have hne : ζ n ^ (c : ℕ) ≠ 1 := ζ_prim.pow_ne_one_of_pos_of_lt hc' c.isLt
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, ζ_prim.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- The (unnormalised) Fourier matrix. -/
def Fm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => ω n (j * k)

/-- Its inverse. -/
def Gm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => (n : ℂ)⁻¹ * ω n (-(j * k))

lemma Fm_mul_Gm : Fm n * Gm n = 1 := by
  ext a b
  simp only [Fm, Gm, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have : ∀ k : Fin n, ω n (a * k) * ((n : ℂ)⁻¹ * ω n (-(k * b)))
      = (n : ℂ)⁻¹ * ω n (k * (a - b)) := by
    intro k
    rw [mul_left_comm, ← ω_add]
    congr 2
    rw [mul_sub, mul_comm k a, sub_eq_add_neg]
  simp_rw [this, ← Finset.mul_sum, sum_ω_mul, sub_eq_zero]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  · simp

/-- The circulant Hamiltonian with real weights `c`: `H i j = c (i - j)`. -/
def Hc (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := Matrix.circulant fun s => (c s : ℂ)

/-- Its eigenvalues. -/
def μ (c : Fin n → ℝ) (k : Fin n) : ℂ := ∑ s, (c s : ℂ) * ω n (-(s * k))

lemma Hc_mul_Fm (c : Fin n → ℝ) : Hc c * Fm n = Fm n * Matrix.diagonal (μ c) := by
  ext a k
  rw [Matrix.mul_diagonal]
  simp only [Hc, Fm, μ, Matrix.mul_apply, Matrix.circulant_apply, Matrix.of_apply,
    Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun s => ?_)).symm
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [mul_left_comm, ← ω_add]
  congr 2
  rw [sub_mul, sub_eq_add_neg]

lemma Hc_eq (c : Fin n → ℝ) : Hc c = Fm n * Matrix.diagonal (μ c) * Gm n := by
  calc Hc c = Hc c * (Fm n * Gm n) := by rw [Fm_mul_Gm, Matrix.mul_one]
    _ = Hc c * Fm n * Gm n := by rw [Matrix.mul_assoc]
    _ = _ := by rw [Hc_mul_Fm]

lemma exp_Hc (c : Fin n → ℝ) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • Hc c) =
      Fm n * Matrix.diagonal (fun k => Complex.exp (-Complex.I * t * μ c k)) * Gm n := by
  have hFG : Fm n * Gm n = 1 := Fm_mul_Gm
  have hinv : (Fm n)⁻¹ = Gm n := Matrix.inv_eq_right_inv hFG
  have hunit : IsUnit (Fm n) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hFG)
  have hsmul : (-Complex.I * t) • (Fm n * Matrix.diagonal (μ c) * Gm n)
      = Fm n * Matrix.diagonal ((-Complex.I * t) • μ c) * Gm n := by
    rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Hc_eq, hsmul, ← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  congr 3
  ext k
  rw [← Complex.exp_eq_exp_ℂ]
  simp [Pi.smul_apply, smul_eq_mul]

/-- The amplitudes of the walk started at vertex `0`. -/
lemma exp_Hc_apply (c : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    NormedSpace.exp ((-Complex.I * t) • Hc c) j 0
      = (n : ℂ)⁻¹ * ∑ k, ω n (j * k) * Complex.exp (-Complex.I * t * μ c k) := by
  rw [exp_Hc, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Fm, Gm, Matrix.of_apply, mul_zero, neg_zero,
    ω_zero, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring


end Spectral

/-! ## Part 3: structure of the amplitudes for bipartite circulants -/

section Half

variable {m : ℕ} [NeZero (m + m)]

/-- The antipodal element `m` of `ℤ/(m+m)`. -/
def half (m : ℕ) [NeZero (m + m)] : Fin (m + m) := ⟨m, by have := NeZero.ne (m + m); omega⟩

lemma half_val : ((half m : Fin (m + m)) : ℕ) = m := rfl

lemma ζ_pow_half : ζ (m + m) ^ m = -1 := by
  have hm : m ≠ 0 := by
    intro h; subst h; exact NeZero.ne (0 + 0) rfl
  have h2 : (m + m) / m = 2 := by
    rw [← two_mul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm)]
  have hp := (ζ_prim (n := m + m)).pow_of_dvd hm ⟨2, by ring⟩
  rw [h2] at hp
  exact hp.eq_neg_one_of_two_right

lemma ω_mul_half (j : Fin (m + m)) : ω (m + m) (j * half m) = (-1) ^ (j : ℕ) := by
  unfold ω
  rw [Fin.val_mul, ← pow_eq_pow_mod _ ζ_prim.pow_eq_one, half_val, mul_comm, pow_mul,
    ζ_pow_half]

omit [NeZero (m + m)] in
lemma val_add_even_iff (j l : Fin (m + m)) (hl : Even (l : ℕ)) :
    Even ((j + l : Fin (m + m)) : ℕ) ↔ Even (j : ℕ) := by
  have h1 := j.isLt; have h2 := l.isLt
  obtain ⟨r, hr⟩ := hl
  rw [Fin.val_add_eq_ite]
  split_ifs <;> simp only [Nat.even_iff] <;> omega

omit [NeZero (m + m)] in
lemma val_neg_even_iff (j : Fin (m + m)) :
    Even ((-j : Fin (m + m)) : ℕ) ↔ Even (j : ℕ) := by
  have h1 := j.isLt
  rw [Fin.val_neg']
  by_cases h : (j : ℕ) = 0
  · rw [h]; simp
  · rw [Nat.mod_eq_of_lt (by omega)]; simp only [Nat.even_iff]; omega

end Half

section Amplitudes

variable {n : ℕ} [NeZero n]

lemma μ_conj (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (k : Fin n) :
    (starRingEnd ℂ) (μ c k) = μ c k := by
  unfold μ
  rw [map_sum]
  simp only [map_mul, Complex.conj_ofReal, ω_conj, neg_neg]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun s => ?_)
  simp only [Equiv.neg_apply, hsym, neg_mul, neg_neg]

lemma μ_real (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (k : Fin n) :
    ((μ c k).re : ℂ) = μ c k :=
  Complex.conj_eq_iff_re.mp (μ_conj c hsym k)

lemma μ_neg (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (k : Fin n) : μ c (-k) = μ c k := by
  have : μ c (-k) = (starRingEnd ℂ) (μ c k) := by
    unfold μ; rw [map_sum]; simp only [map_mul, Complex.conj_ofReal, ω_conj, mul_neg]
  rw [this, μ_conj c hsym]

/-- The eigenvalue phases `z_k = exp(-i t μ_k)`. -/
def zz (c : Fin n → ℝ) (t : ℝ) (k : Fin n) : ℂ := Complex.exp (-Complex.I * t * μ c k)

/-- The discrete Fourier transform of the phases; `zhat j = n · U(t)_{j0}`. -/
def zhat (c : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℂ := ∑ k, ω n (j * k) * zz c t k

lemma zz_norm (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (t : ℝ) (k : Fin n) :
    ‖zz c t k‖ = 1 := by
  unfold zz
  rw [← μ_real c hsym k]
  have : -Complex.I * (t : ℂ) * ((μ c k).re : ℂ) = ((-(t * (μ c k).re) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma zz_mul_conj (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (t : ℝ) (k : Fin n) :
    zz c t k * (starRingEnd ℂ) (zz c t k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zz_norm c hsym]; simp

lemma zz_neg (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (t : ℝ) (k : Fin n) :
    zz c t (-k) = zz c t k := by
  unfold zz; rw [μ_neg c hsym]

lemma zhat_neg (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (t : ℝ) (j : Fin n) :
    zhat c t (-j) = zhat c t j := by
  unfold zhat
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => ?_)
  simp only [Equiv.neg_apply]
  rw [zz_neg c hsym, neg_mul, mul_neg]

lemma zhat_corr (c : Fin n → ℝ) (hsym : ∀ s, c (-s) = c s) (t : ℝ) (l : Fin n) :
    ∑ j, zhat c t (j + l) * (starRingEnd ℂ) (zhat c t j) = if l = 0 then (n : ℂ) ^ 2 else 0 := by
  have hz := zz_mul_conj c hsym t
  calc ∑ j, zhat c t (j + l) * (starRingEnd ℂ) (zhat c t j)
      = ∑ j, ∑ k, ∑ k', ω n (l * k) * ω n (j * (k - k'))
          * (zz c t k * (starRingEnd ℂ) (zz c t k')) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        unfold zhat
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
        rw [map_mul, ω_conj]
        have h1 : ω n ((j + l) * k) * ω n (-(j * k')) = ω n (l * k) * ω n (j * (k - k')) := by
          rw [← ω_add, ← ω_add]; congr 1; rw [add_mul, mul_sub]; abel
        calc ω n ((j + l) * k) * zz c t k * (ω n (-(j * k')) * (starRingEnd ℂ) (zz c t k'))
            = (ω n ((j + l) * k) * ω n (-(j * k'))) * (zz c t k * (starRingEnd ℂ) (zz c t k')) := by
              ring
          _ = _ := by rw [h1]
    _ = ∑ k, ∑ k', ω n (l * k) * (∑ j, ω n (j * (k - k')))
          * (zz c t k * (starRingEnd ℂ) (zz c t k')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k' _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ k, ω n (l * k) * (n : ℂ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp_rw [sum_ω_mul, sub_eq_zero]
        rw [Finset.sum_eq_single k]
        · simp [hz k]
        · intro k' _ hk'
          simp [Ne.symm hk']
        · simp
    _ = if l = 0 then (n : ℂ) ^ 2 else 0 := by
        rw [← Finset.sum_mul]
        have : ∑ k, ω n (l * k) = ∑ k, ω n (k * l) := by simp_rw [mul_comm l]
        rw [this, sum_ω_mul]
        split_ifs <;> ring

lemma exp_Hc_apply' (c : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    NormedSpace.exp ((-Complex.I * t) • Hc c) j 0 = (n : ℂ)⁻¹ * zhat c t j := by
  rw [exp_Hc_apply]; rfl

end Amplitudes

section Bipartite

variable {m : ℕ} [NeZero (m + m)]

lemma μ_add_half (c : Fin (m + m) → ℝ) (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0)
    (k : Fin (m + m)) : μ c (k + half m) = - μ c k := by
  unfold μ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hs : Even (s : ℕ)
  · simp [hodd s hs]
  · have hodd' : Odd (s : ℕ) := Nat.not_even_iff_odd.mp hs
    rw [mul_add, neg_add, ω_add, ← ω_conj (s * half m), ω_mul_half, hodd'.neg_one_pow]
    simp

lemma zz_conj (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) (k : Fin (m + m)) :
    (starRingEnd ℂ) (zz c t k) = zz c t (k + half m) := by
  unfold zz
  rw [← Complex.exp_conj, μ_add_half c hodd]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, μ_conj c hsym]
  ring

lemma zhat_conj (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) (j : Fin (m + m)) :
    (starRingEnd ℂ) (zhat c t j) = (-1) ^ (j : ℕ) * zhat c t j := by
  rw [← ω_mul_half]
  conv_rhs => rw [← zhat_neg c hsym t j]
  unfold zhat
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (half m)) _ _ (fun k => ?_)
  simp only [map_mul, ω_conj, zz_conj c hsym hodd, Equiv.coe_addRight]
  rw [← mul_assoc, ← ω_add]
  congr 2
  rw [neg_mul, mul_add]; abel

/-- The DFT values are real at even frequencies and purely imaginary at odd ones. -/
def rr (c : Fin (m + m) → ℝ) (t : ℝ) (j : Fin (m + m)) : ℝ :=
  if Even (j : ℕ) then (zhat c t j).re else (zhat c t j).im

lemma zhat_eq (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) (j : Fin (m + m)) :
    zhat c t j = if Even (j : ℕ) then ((rr c t j : ℝ) : ℂ) else Complex.I * (rr c t j : ℂ) := by
  have h := zhat_conj c hsym hodd t j
  unfold rr
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul] at h
    exact (Complex.conj_eq_iff_re.mp h).symm
  · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow] at h
    have hre : (zhat c t j).re = 0 := by
      have := congrArg Complex.re h
      simp at this; linarith
    apply Complex.ext <;> simp [hre]

lemma norm_zhat_sq (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) (j : Fin (m + m)) :
    ‖zhat c t j‖ ^ 2 = rr c t j ^ 2 := by
  rw [zhat_eq c hsym hodd t j]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma zhat_mul_conj_even (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) (j l : Fin (m + m))
    (hl : Even (l : ℕ)) :
    zhat c t (j + l) * (starRingEnd ℂ) (zhat c t j) = ((rr c t (j + l) * rr c t j : ℝ) : ℂ) := by
  rw [zhat_eq c hsym hodd t (j + l), zhat_eq c hsym hodd t j]
  have hpar := val_add_even_iff j l hl
  by_cases hj : Even (j : ℕ)
  · rw [ite_eq_left (hpar.mpr hj), ite_eq_left hj]
    simp
  · rw [ite_eq_right (fun h => hj (hpar.mp h)), ite_eq_right hj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination (-((rr c t (j + l) : ℂ) * (rr c t j : ℂ))) * Complex.I_sq

lemma rr_neg (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s) (t : ℝ) (j : Fin (m + m)) :
    rr c t (-j) = rr c t j := by
  unfold rr
  rw [zhat_neg c hsym t j]
  simp only [val_neg_even_iff j]

lemma rr_corr_even (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) (l : Fin (m + m))
    (hl : Even (l : ℕ)) :
    ∑ j, rr c t (j + l) * rr c t j = if l = 0 then ((m + m : ℕ) : ℝ) ^ 2 else 0 := by
  have h := zhat_corr c hsym t l
  simp_rw [zhat_mul_conj_even c hsym hodd t _ l hl] at h
  rw [← Complex.ofReal_sum] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re] at h'
  rw [h']
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp

end Bipartite

/-! ## Part 4: the main estimate -/

lemma abs_mul_sub_lt {a b N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 2 ≤ N)
    (ha2 : |a ^ 2 - N| < 1) (hb2 : |b ^ 2 - N| < 1) : |a * b - N| < 1 := by
  rw [abs_lt] at ha2 hb2 ⊢
  obtain ⟨ha1, ha2⟩ := ha2
  obtain ⟨hb1, hb2⟩ := hb2
  constructor
  · by_contra h
    push Not at h
    have h1 : a * b ≤ N - 1 := by linarith
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have h2 : (a * b) ^ 2 ≤ (N - 1) ^ 2 := pow_le_pow_left₀ hab h1 2
    have h3 : (N - 1) * (N - 1) < a ^ 2 * b ^ 2 := by
      have hpos : 0 < N - 1 := by linarith
      calc (N - 1) * (N - 1) < a ^ 2 * (N - 1) := by
            apply mul_lt_mul_of_pos_right _ hpos; linarith
        _ < a ^ 2 * b ^ 2 := by
            apply mul_lt_mul_of_pos_left _ (by nlinarith); linarith
    nlinarith
  · nlinarith [sq_nonneg (a - b)]

/-- **Main theorem (bipartite circulants).**  Let `n = m + m ≥ 6` and let `H` be the circulant
Hamiltonian on `ℤ/n` with real, symmetric weights `c` supported on odd residues (i.e. the weighted
Cayley graph is bipartite).  Then at *every* time `t` some vertex `j` has
`|n · P_j(t) - 1| ≥ 1/n`, where `P_j(t) = |exp(-itH)_{j0}|²`. -/
theorem bipartite_circulant_deviation (m : ℕ) [NeZero (m + m)] (hm : 3 ≤ m)
    (c : Fin (m + m) → ℝ) (hsym : ∀ s, c (-s) = c s)
    (hodd : ∀ s : Fin (m + m), Even (s : ℕ) → c s = 0) (t : ℝ) :
    ∃ j : Fin (m + m), 1 / ((m + m : ℕ) : ℝ) ≤
      |((m + m : ℕ) : ℝ) * ‖NormedSpace.exp ((-Complex.I * t) • Hc c) j 0‖ ^ 2 - 1| := by
  by_contra hcon
  push Not at hcon
  have hNpos : (0 : ℝ) < ((m + m : ℕ) : ℝ) := by
    have : 0 < m + m := by omega
    exact_mod_cast this
  have hN6 : (6 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by
    have : 6 ≤ m + m := by omega
    exact_mod_cast this
  -- Step 1: the deviation bound in terms of the DFT values
  have hdev : ∀ j, |rr c t j ^ 2 - ((m + m : ℕ) : ℝ)| < 1 := by
    intro j
    have h := hcon j
    rw [exp_Hc_apply', norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
      norm_zhat_sq c hsym hodd t j] at h
    have hN0 : ((m + m : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
    have hkey : ((m + m : ℕ) : ℝ) * (((m + m : ℕ) : ℝ)⁻¹ ^ 2 * rr c t j ^ 2) - 1
        = (rr c t j ^ 2 - ((m + m : ℕ) : ℝ)) / ((m + m : ℕ) : ℝ) := by
      field_simp
    rw [hkey, abs_div, abs_of_pos hNpos, div_lt_div_iff_of_pos_right hNpos] at h
    exact h
  -- Step 2: round to signs
  set σ : Fin (m + m) → ℤ := fun j => if 0 ≤ rr c t j then 1 else -1 with hσdef
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := by
    intro j; simp only [hσdef]; split_ifs <;> simp
  have hσabs : ∀ j, rr c t j = (σ j : ℝ) * |rr c t j| := by
    intro j; simp only [hσdef]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  have hσsym : ∀ j, σ (-j) = σ j := by
    intro j; simp only [hσdef, rr_neg c hsym t j]
  -- Step 3: each correlation term is within 1 of `N σσ`
  have hterm : ∀ j l, |rr c t (j + l) * rr c t j
      - ((m + m : ℕ) : ℝ) * ((σ (j + l) * σ j : ℤ) : ℝ)| < 1 := by
    intro j l
    have ha := hdev (j + l)
    have hb := hdev j
    rw [← sq_abs (rr c t (j + l))] at ha
    rw [← sq_abs (rr c t j)] at hb
    have hlt := abs_mul_sub_lt (abs_nonneg _) (abs_nonneg _) (by linarith) ha hb
    have heq : rr c t (j + l) * rr c t j - ((m + m : ℕ) : ℝ) * ((σ (j + l) * σ j : ℤ) : ℝ)
        = ((σ (j + l) * σ j : ℤ) : ℝ) * (|rr c t (j + l)| * |rr c t j| - ((m + m : ℕ) : ℝ)) := by
      conv_lhs => rw [hσabs (j + l), hσabs j]
      push_cast; ring
    rw [heq, abs_mul]
    have hpm : |((σ (j + l) * σ j : ℤ) : ℝ)| = 1 := by
      rcases hσ (j + l) with h1 | h1 <;> rcases hσ j with h2 | h2 <;> simp [h1, h2]
    rw [hpm, one_mul]; exact hlt
  -- Step 4: the autocorrelation of `σ` vanishes at nonzero even shifts
  have hAC : ∀ l : Fin (m + m), Even (l : ℕ) → l ≠ 0 → ∑ j, σ (j + l) * σ j = 0 := by
    intro l hl hl0
    have hsum := rr_corr_even c hsym hodd t l hl
    rw [ite_eq_right hl0] at hsum
    set A : ℤ := ∑ j, σ (j + l) * σ j with hA
    have hbound : |((m + m : ℕ) : ℝ) * (A : ℝ)| < ((m + m : ℕ) : ℝ) := by
      have h1 : ((m + m : ℕ) : ℝ) * (A : ℝ)
          = -∑ j, (rr c t (j + l) * rr c t j
              - ((m + m : ℕ) : ℝ) * ((σ (j + l) * σ j : ℤ) : ℝ)) := by
        rw [Finset.sum_sub_distrib, hsum, hA, ← Finset.mul_sum]; push_cast; ring
      rw [h1, abs_neg]
      calc |∑ j, (rr c t (j + l) * rr c t j - ((m + m : ℕ) : ℝ) * ((σ (j + l) * σ j : ℤ) : ℝ))|
          ≤ ∑ j, |rr c t (j + l) * rr c t j - ((m + m : ℕ) : ℝ) * ((σ (j + l) * σ j : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _j : Fin (m + m), (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hterm j l)
        _ = ((m + m : ℕ) : ℝ) := by simp
    rw [abs_mul, abs_of_pos hNpos] at hbound
    have hA1 : |(A : ℝ)| < 1 := by
      by_contra h; push Not at h; nlinarith
    have hA1' : |A| < 1 := by exact_mod_cast hA1
    exact Int.abs_lt_one_iff.mp hA1'
  exact comb_key (m + m) (by omega) ⟨m, rfl⟩ σ hσ hσsym hAC

/-! ## Part 5: the cycle

The definitions `cycleHamiltonian`, `transition` and `IsUniform` are copied verbatim from
google-deepmind/formal-conjectures, `FormalConjectures/Arxiv/quant-ph.0209106/CycleMixing.lean`
(Copyright 2026 The Formal Conjectures Authors; Apache License, Version 2.0). -/

/-- The adjacency matrix of `C_n` divided by two (the degree of every vertex when `n ≥ 3`). -/
def cycleHamiltonian (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ

/-- The transition matrix `exp (-i t H)` at real time `t` of the continuous-time walk. -/
def transition (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • cycleHamiltonian n)

/-- Every vertex has probability exactly `1/n`. -/
def IsUniform {n : ℕ} (ψ : Fin n → ℂ) : Prop :=
  ∀ j, (n : ℝ) * ‖ψ j‖ ^ 2 = 1

/-- The edge weights of the cycle as a circulant: `1/2` on the residues `±1`. -/
def cycW (n : ℕ) (s : Fin n) : ℝ := if (s : ℕ) = 1 ∨ (s : ℕ) + 1 = n then 1 / 2 else 0

lemma sub_val_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ((b - a : Fin n) : ℕ) = 1 ↔ ((a - b : Fin n) : ℕ) + 1 = n := by
  have ha := a.isLt; have hb := b.isLt
  rcases le_or_gt a b with h | h
  · have h1 : ((b - a : Fin n) : ℕ) = b - a := Fin.coe_sub_iff_le.mpr h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h1]; omega
    · have h2 : ((a - b : Fin n) : ℕ) = n + a - b := Fin.coe_sub_iff_lt.mpr h'
      rw [h1, h2]; have : (a : ℕ) < b := h'; omega
  · have h1 : ((b - a : Fin n) : ℕ) = n + b - a := Fin.coe_sub_iff_lt.mpr h
    have h2 : ((a - b : Fin n) : ℕ) = a - b := Fin.coe_sub_iff_le.mpr h.le
    rw [h1, h2]; have : (b : ℕ) < a := h; omega

lemma cycleHamiltonian_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) : cycleHamiltonian n = Hc (cycW n) := by
  ext i j
  simp only [cycleHamiltonian, Hc, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.cycleGraph_adj', Matrix.circulant_apply, cycW, smul_eq_mul]
  simp only [sub_val_eq_one_iff hn i j]
  split_ifs <;> push_cast <;> norm_num

lemma cycW_symm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : Fin n) : cycW n (-s) = cycW n s := by
  unfold cycW
  have hs := s.isLt
  have key : (((-s : Fin n) : ℕ) = 1 ∨ ((-s : Fin n) : ℕ) + 1 = n) ↔
      ((s : ℕ) = 1 ∨ (s : ℕ) + 1 = n) := by
    rw [Fin.val_neg']
    by_cases h : (s : ℕ) = 0
    · rw [h]; simp only [Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [key]

lemma cycW_odd {n : ℕ} [NeZero n] (he : Even n) (s : Fin n) (hs : Even (s : ℕ)) : cycW n s = 0 := by
  unfold cycW
  rw [ite_eq_right]
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := hs
  omega

/-- **Theorem.**  For every even `n ≥ 6` and every time `t`, the continuous-time quantum walk on the
cycle `C_n` started at vertex `0` has some vertex `j` whose probability deviates from `1/n` by at
least `1/n²`:  `|n · P_j(t) - 1| ≥ 1/n`. -/
theorem even_cycle_deviation (n : ℕ) (hn : 6 ≤ n) (he : Even n) (t : ℝ) :
    ∃ j : Fin n, 1 / (n : ℝ) ≤ |(n : ℝ) * ‖transition n t j ⟨0, by omega⟩‖ ^ 2 - 1| := by
  obtain ⟨m, rfl⟩ := he
  have : NeZero (m + m) := ⟨by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (m + m)) = 0 := Fin.ext (by simp)
  have hH := cycleHamiltonian_eq (n := m + m) (by omega)
  obtain ⟨j, hj⟩ := bipartite_circulant_deviation m (by omega) (cycW (m + m))
    (cycW_symm (by omega)) (cycW_odd ⟨m, rfl⟩) t
  refine ⟨j, ?_⟩
  rw [h0, transition, hH]
  exact hj

/-- **Corollary (Godsil–Mullin–Roy, new elementary proof).** No even cycle `C_n` with `n ≥ 6`
admits instantaneous uniform mixing. -/
theorem even_cycle_no_uniform_mixing (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition n t j ⟨0, by omega⟩) := by
  rintro ⟨t, -, hU⟩
  obtain ⟨j, hj⟩ := even_cycle_deviation n hn he t
  rw [hU j, sub_self, abs_zero] at hj
  have : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  linarith

/-- `C_n` admits ε-uniform mixing if all vertex probabilities can be made simultaneously
arbitrarily close to `1/n`. -/
def AdmitsEpsUniformMixing (n : ℕ) (hn : 0 < n) : Prop :=
  ∀ ε > 0, ∃ t : ℝ, ∀ j : Fin n, |‖transition n t j ⟨0, hn⟩‖ ^ 2 - 1 / (n : ℝ)| < ε

/-- **Main corollary.** No even cycle `C_n` with `n ≥ 6` admits ε-uniform mixing. -/
theorem even_cycle_not_eps_uniform (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
    ¬ AdmitsEpsUniformMixing n (by omega) := by
  intro h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨t, ht⟩ := h (1 / (n : ℝ) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := even_cycle_deviation n hn he t
  have h1 := ht j
  set x := ‖transition n t j ⟨0, by omega⟩‖ ^ 2 with hx
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have : |(n : ℝ) * x - 1| = (n : ℝ) * |x - 1 / (n : ℝ)| := by
    have h' : (n : ℝ) * x - 1 = (n : ℝ) * (x - 1 / (n : ℝ)) := by field_simp
    rw [h', abs_mul, abs_of_pos hnpos]
  rw [this] at hj
  have h2 : (n : ℝ) * |x - 1 / (n : ℝ)| < (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
    mul_lt_mul_of_pos_left h1 hnpos
  have h3 : (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) := by field_simp
  linarith

end EvenCycleMixing
