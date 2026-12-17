/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import QuantumWalkMixing.EvenCycles
public import QuantumWalkMixing.Width
public import QuantumWalkMixing.CommonFactor
public import QuantumWalkMixing.CycloNorm
public import QuantumWalkMixing.SchanuelReduction
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Module

/-!
# Schanuel's conjecture implies that no cycle `C_n` with `n ≥ 26` admits uniform mixing

Let `z_k = exp (-i t cos (2πk/n))`. Uniform mixing at time `t` forces the autocorrelations
`∑ₖ z_{k+s} \bar z_k` to vanish for `s ≠ 0`. Writing the cosines in a `ℤ`-basis `λ_1, …, λ_r` of
the lattice they span, these become polynomial equations `F_s(u) = 0` in `u_i = exp (-i t λ_i)`.
Schanuel's conjecture gives `r - 1` algebraically independent `u_i`, hence a common factor `G` of
all `F_s` with two distinct monomials `p ≠ q` (`exists_common_factor`). For each Galois conjugate
`σ_a`, comparing `σ_a`-widths (`weight_sub_le_width_of_dvd`) with `s = a⁻¹` bounds the conjugate
of `v = p - q ∈ Λ` by `4 sin (π/n)`; but `2v` is a nonzero algebraic integer, so the product of its
conjugates is at least `1` (`one_le_prod_abs_sigma`). This is impossible once `8 sin (π/n) < 1`,
i.e. for `n ≥ 26`.
-/

open Complex

@[expose] public noncomputable section

namespace AllCycles

open EvenCycleMixing

section Spectral

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma ζ_eq_zetaC : EvenCycleMixing.ζ n = zetaC n := rfl

/-- The eigenvalues of the cycle Hamiltonian are the cosines. -/
lemma μ_cycW (hn : 3 ≤ n) (k : Fin n) :
    EvenCycleMixing.μ (cycW n) k = ((cosVal n k : ℝ) : ℂ) := by
  have h1 : (1 : Fin n) ≠ -1 := by
    intro h
    have h2 := congrArg Fin.val h
    rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)] at h2
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at h2
    omega
  unfold EvenCycleMixing.μ
  rw [Fintype.sum_eq_add (1 : Fin n) (-1 : Fin n) h1]
  · have hc1 : cycW n 1 = 1 / 2 := by
      unfold cycW
      rw [ite_eq_left]; left
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hcm1 : cycW n (-1) = 1 / 2 := by
      unfold cycW
      rw [ite_eq_left]; right
      rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
    rw [hc1, hcm1, one_mul, neg_mul, one_mul, neg_neg, ofReal_cosVal]
    have hinv : ω n (-k) = (ω n k)⁻¹ := eq_inv_of_mul_eq_one_left (ω_neg_mul k)
    rw [hinv]
    simp only [ω, ζ_eq_zetaC]
    push_cast
    ring
  · intro s ⟨hs1, hs2⟩
    have : cycW n s = 0 := by
      unfold cycW
      rw [ite_eq_right]
      rintro (h | h)
      · exact hs1 (Fin.ext (by rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega)]))
      · apply hs2
        apply Fin.ext
        rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        omega
    rw [this]; simp

lemma zz_cycW (hn : 3 ≤ n) (t : ℝ) (k : Fin n) :
    zz (cycW n) t k = Complex.exp (-Complex.I * t * (cosVal n k : ℝ)) := by
  rw [zz, μ_cycW hn]

/-- The dual correlation identity: `∑_j |ẑ_j|² ω^{-js} = n ∑_k z_{k+s} \bar z_k`. -/
lemma sum_zhat_mul_conj_mul_ω (c : Fin n → ℝ) (t : ℝ) (s : Fin n) :
    ∑ j, zhat c t j * (starRingEnd ℂ) (zhat c t j) * ω n (-(j * s))
      = (n : ℂ) * ∑ k, zz c t (k + s) * (starRingEnd ℂ) (zz c t k) := by
  calc ∑ j, zhat c t j * (starRingEnd ℂ) (zhat c t j) * ω n (-(j * s))
      = ∑ j, ∑ k, ∑ l, ω n (j * (k - l - s)) * (zz c t k * (starRingEnd ℂ) (zz c t l)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        unfold zhat
        rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [map_mul, ω_conj]
        have h1 : ω n (j * k) * ω n (-(j * l)) * ω n (-(j * s)) = ω n (j * (k - l - s)) := by
          rw [← ω_add, ← ω_add]; congr 1; rw [mul_sub, mul_sub]; abel
        rw [← h1]; ring
    _ = ∑ k, ∑ l, (∑ j, ω n (j * (k - l - s))) * (zz c t k * (starRingEnd ℂ) (zz c t l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ l, (n : ℂ) * (zz c t (l + s) * (starRingEnd ℂ) (zz c t l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp_rw [sum_ω_mul]
        rw [Finset.sum_eq_single (l + s)]
        · rw [ite_eq_left (by abel)]
        · intro k _ hk
          rw [ite_eq_right]
          · simp
          · intro h; apply hk
            have : k = l + s + (k - l - s) := by abel
            rw [this, h, add_zero]
        · simp
    _ = (n : ℂ) * ∑ k, zz c t (k + s) * (starRingEnd ℂ) (zz c t k) := by
        rw [Finset.mul_sum]

/-- **Uniform mixing forces the autocorrelations of the phases to vanish.** -/
lemma autocorr_eq_zero_of_isUniform (hn : 3 ≤ n) (t : ℝ)
    (hU : IsUniform (fun j => transition n t j ⟨0, by omega⟩)) (s : Fin n) (hs : s ≠ 0) :
    ∑ k, zz (cycW n) t (k + s) * (starRingEnd ℂ) (zz (cycW n) t k) = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
  have htr : ∀ j, transition n t j ⟨0, by omega⟩ = (n : ℂ)⁻¹ * zhat (cycW n) t j := by
    intro j
    rw [h0, transition, cycleHamiltonian_eq hn, exp_Hc_apply']
  have hflat : ∀ j, zhat (cycW n) t j * (starRingEnd ℂ) (zhat (cycW n) t j) = n := by
    intro j
    have h := hU j
    simp only at h
    rw [htr, norm_mul, norm_inv, Complex.norm_natCast, mul_pow] at h
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have h2 : ‖zhat (cycW n) t j‖ ^ 2 = n := by
      field_simp at h
      linarith
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
    push_cast; rfl
  have key := sum_zhat_mul_conj_mul_ω (cycW n) t s
  simp_rw [hflat] at key
  rw [← Finset.mul_sum] at key
  have hsum : ∑ j : Fin n, ω n (-(j * s)) = 0 := by
    have : ∀ j : Fin n, ω n (-(j * s)) = ω n (j * (-s)) := fun j => by rw [mul_neg]
    simp_rw [this]
    rw [sum_ω_mul, ite_eq_right (neg_ne_zero.mpr hs)]
  rw [hsum, mul_zero] at key
  exact (mul_eq_zero.mp key.symm).resolve_left hn0

end Spectral

section Lattice

variable (n : ℕ) [NeZero n]

instance : Module.Finite ℤ (cosLattice n) :=
  Module.Finite.span_of_finite ℤ (Set.finite_range _)

/-- The rank of the cosine lattice. -/
abbrev rk : ℕ := Module.finrank ℤ (cosLattice n)

/-- A `ℤ`-basis of the cosine lattice. -/
def lb : Module.Basis (Fin (rk n)) ℤ (cosLattice n) := Module.finBasis ℤ (cosLattice n)

/-- The basis vectors as real numbers. -/
def lam (i : Fin (rk n)) : ℝ := ((lb n i : cosLattice n) : ℝ)

/-- Coordinates of `cos (2πk/n)` in the basis. -/
def coord (k : Fin n) : Fin (rk n) →₀ ℤ := (lb n).repr ⟨cosVal n k, cosVal_mem n k⟩

omit [NeZero n] in
lemma lattice_sum (c : Fin (rk n) → ℤ) :
    ((∑ i, c i • lb n i : cosLattice n) : ℝ) = ∑ i, (c i : ℝ) * lam n i := by
  simp [lam, zsmul_eq_mul]

omit [NeZero n] in
lemma cosVal_eq_sum (k : Fin n) : cosVal n k = ∑ i, (coord n k i : ℝ) * lam n i := by
  rw [← lattice_sum]
  simp [coord]

omit [NeZero n] in
lemma lam_linearIndependent : LinearIndependent ℚ (lam n) := by
  have hZ : LinearIndependent ℤ (lam n) :=
    (lb n).linearIndependent.map' (cosLattice n).subtype (Submodule.ker_subtype _)
  exact (LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)).mp hZ

lemma lam_isAlgebraic (i : Fin (rk n)) : IsAlgebraic ℚ ((lam n i : ℝ) : ℂ) := by
  have h : ((lam n i : ℝ) : ℂ) = (Kn n).val (toKn n (lb n i)) := rfl
  rw [h, isAlgebraic_algHom_iff (Kn n).val Subtype.val_injective]
  exact Algebra.IsAlgebraic.isAlgebraic _

end Lattice

section Polys

variable (n : ℕ) [NeZero n]

/-- A shift making all exponents nonnegative. -/
def shiftM : ℤ := 2 * ∑ k : Fin n, ∑ i, |coord n k i|

omit [NeZero n] in
lemma abs_coord_le (k : Fin n) (i : Fin (rk n)) : 2 * |coord n k i| ≤ shiftM n := by
  unfold shiftM
  have h1 : |coord n k i| ≤ ∑ i', |coord n k i'| :=
    Finset.single_le_sum (f := fun i' => |coord n k i'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h2 : ∑ i', |coord n k i'| ≤ ∑ k' : Fin n, ∑ i', |coord n k' i'| :=
    Finset.single_le_sum (f := fun k' => ∑ i', |coord n k' i'|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ k)
  linarith

omit [NeZero n] in
lemma shift_nonneg (k k' : Fin n) (i : Fin (rk n)) :
    0 ≤ shiftM n + coord n k' i - coord n k i := by
  have h1 := abs_coord_le n k i
  have h2 := abs_coord_le n k' i
  have h3 := neg_abs_le (coord n k' i)
  have h4 := le_abs_self (coord n k i)
  linarith

/-- The exponent of the `k`-th term of `F_s`. -/
def expo (s k : Fin n) : Fin (rk n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (shiftM n + coord n (k + s) i - coord n k i).toNat

omit [NeZero n] in
lemma expo_apply (s k : Fin n) (i : Fin (rk n)) :
    ((expo n s k i : ℕ) : ℤ) = shiftM n + coord n (k + s) i - coord n k i := by
  simp [expo, Int.toNat_of_nonneg (shift_nonneg n k (k + s) i)]

/-- The polynomial `F_s = ∑ₖ X^{e(s,k)}`, whose value at `u` is a multiple of the `s`-th
autocorrelation of the phases. -/
def Fpoly (s : Fin n) : MvPolynomial (Fin (rk n)) ℚ :=
  ∑ k : Fin n, MvPolynomial.monomial (expo n s k) 1

lemma Fpoly_ne_zero (s : Fin n) : Fpoly n s ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h
  simp only [Fpoly, map_sum, MvPolynomial.eval_monomial, one_pow, Finsupp.prod,
    Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_zero] at this
  exact NeZero.ne n (by simpa using this)

omit [NeZero n] in
lemma mem_support_Fpoly {s : Fin n} {e : Fin (rk n) →₀ ℕ} (he : e ∈ (Fpoly n s).support) :
    ∃ k, e = expo n s k := by
  classical
  have := MvPolynomial.support_sum he
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)⟩

/-- The point `u_i = exp (-i t λ_i)`. -/
def uvec (t : ℝ) (i : Fin (rk n)) : ℂ := Complex.exp (-Complex.I * t * lam n i)

omit [NeZero n] in
lemma aeval_monomial_expo (t : ℝ) (s k : Fin n) :
    MvPolynomial.aeval (uvec n t) (MvPolynomial.monomial (expo n s k) (1 : ℚ))
      = Complex.exp (-Complex.I * t * (shiftM n * ∑ i, (lam n i : ℂ)))
        * (Complex.exp (-Complex.I * t * (cosVal n ((k + s : Fin n) : ℕ) : ℝ))
          * Complex.exp (Complex.I * t * (cosVal n k : ℝ))) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp only [uvec, ← Complex.exp_nat_mul]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : ∀ i, ((expo n s k i : ℕ) : ℂ)
      = ((shiftM n + coord n (k + s) i - coord n k i : ℤ) : ℂ) :=
    fun i => by exact_mod_cast expo_apply n s k i
  simp_rw [h1]
  rw [cosVal_eq_sum n (k + s), cosVal_eq_sum n k]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma aeval_Fpoly (hn : 3 ≤ n) (t : ℝ) (s : Fin n) :
    MvPolynomial.aeval (uvec n t) (Fpoly n s)
      = Complex.exp (-Complex.I * t * (shiftM n * ∑ i, (lam n i : ℂ)))
        * ∑ k, zz (cycW n) t (k + s) * (starRingEnd ℂ) (zz (cycW n) t k) := by
  rw [Fpoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [aeval_monomial_expo, zz_cycW hn, zz_cycW hn, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

end Polys

section Weights

variable (n : ℕ) [NeZero n]

/-- The weight `e ↦ σ_a(∑ eᵢ λᵢ)` on exponent vectors. -/
def wt (a : (ZMod n)ˣ) : (Fin (rk n) →₀ ℕ) →+ ℝ where
  toFun e := ∑ i, (e i : ℝ) * sigma n a (lb n i)
  map_zero' := by simp
  map_add' e e' := by simp [add_mul, Finset.sum_add_distrib]

lemma wt_eq (a : (ZMod n)ˣ) (e : Fin (rk n) →₀ ℕ) :
    wt n a e = sigma n a (∑ i, ((e i : ℕ) : ℤ) • lb n i) := by
  simp [wt, map_sum]

lemma wt_sub_eq (a : (ZMod n)ˣ) (p q : Fin (rk n) →₀ ℕ) :
    wt n a p - wt n a q = sigma n a (∑ i, (((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ)) • lb n i) := by
  rw [wt_eq, wt_eq, ← map_sub, ← Finset.sum_sub_distrib]
  simp [sub_smul]

omit [NeZero n] in
lemma sum_smul_eq_zero {c : Fin (rk n) → ℤ} (h : ∑ i, c i • lb n i = 0) : c = 0 := by
  have := (lb n).repr_sum_self c
  rw [h, map_zero] at this
  funext i
  have := congrFun this i
  simpa using this.symm

lemma wt_injective (a : (ZMod n)ˣ) : Function.Injective (wt n a) := by
  intro p q h
  have h' : wt n a p - wt n a q = 0 := sub_eq_zero.mpr h
  rw [wt_sub_eq] at h'
  have h0 := sum_smul_eq_zero n ((injective_iff_map_eq_zero _).mp (sigma_injective n a) _ h')
  ext i
  have := congrFun h0 i
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

lemma cosVal_mod (m m' : ℕ) (h : m % n = m' % n) : cosVal n m = cosVal n m' := by
  unfold cosVal
  have hm := Nat.div_add_mod m n
  have hm' := Nat.div_add_mod m' n
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e1 : 2 * Real.pi * (m : ℝ) / n
      = 2 * Real.pi * ((m % n : ℕ) : ℝ) / n + (m / n : ℕ) * (2 * Real.pi) := by
    conv_lhs => rw [← hm]
    push_cast
    field_simp
    ring
  have e2 : 2 * Real.pi * (m' : ℝ) / n
      = 2 * Real.pi * ((m' % n : ℕ) : ℝ) / n + (m' / n : ℕ) * (2 * Real.pi) := by
    conv_lhs => rw [← hm']
    push_cast
    field_simp
    ring
  rw [e1, e2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, h]

lemma abs_cos_diff_le (A : ℕ) (s k : Fin n) :
    |cosVal n (A * ((k + s : Fin n) : ℕ)) - cosVal n (A * (k : ℕ))|
      ≤ 2 * |Real.sin (Real.pi * (A * (s : ℕ)) / n)| := by
  have hmod : (A * ((k + s : Fin n) : ℕ)) % n = (A * ((k : ℕ) + (s : ℕ))) % n := by
    rw [Fin.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [cosVal_mod n _ _ hmod]
  unfold cosVal
  rw [Real.cos_sub_cos]
  have e : (2 * Real.pi * ((A * ((k : ℕ) + (s : ℕ)) : ℕ) : ℝ) / n
      - 2 * Real.pi * ((A * (k : ℕ) : ℕ) : ℝ) / n) / 2 = Real.pi * (A * (s : ℕ)) / n := by
    push_cast; ring
  rw [e, abs_mul, abs_mul]
  have := Real.abs_sin_le_one ((2 * Real.pi * ((A * ((k : ℕ) + (s : ℕ)) : ℕ) : ℝ) / n
      + 2 * Real.pi * ((A * (k : ℕ) : ℕ) : ℝ) / n) / 2)
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  nlinarith [abs_nonneg (Real.sin (Real.pi * (A * (s : ℕ)) / n))]

lemma abs_sin_inv (hn : 2 ≤ n) (a : (ZMod n)ˣ) :
    |Real.sin (Real.pi * (((a : ZMod n).val : ℕ) * (((a⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℕ)) / n)|
      = Real.sin (Real.pi / n) := by
  have hmul : ((a : ZMod n).val * ((a⁻¹ : (ZMod n)ˣ) : ZMod n).val) % n = 1 := by
    have h := congrArg ZMod.val (Units.mul_inv a)
    rw [ZMod.val_mul, ZMod.val_one'' (by omega)] at h
    exact h
  set P := (a : ZMod n).val * ((a⁻¹ : (ZMod n)ˣ) : ZMod n).val
  have hP := Nat.div_add_mod P n
  rw [hmul] at hP
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : Real.pi * ((P : ℕ) : ℝ) / n = Real.pi / n + (P / n : ℕ) * Real.pi := by
    conv_lhs => rw [← hP]
    push_cast; field_simp; ring
  have hcast : (((a : ZMod n).val : ℕ) : ℝ) * (((a⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℕ)
      = ((P : ℕ) : ℝ) := by
    push_cast [P]; ring
  rw [hcast, e, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply abs_of_nonneg
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · apply div_le_self Real.pi_pos.le
    exact_mod_cast (show 1 ≤ n by omega)

/-- The lattice vector `∑ eᵢ λᵢ` of an exponent vector `e`. -/
def toLat : (Fin (rk n) →₀ ℕ) →+ cosLattice n where
  toFun e := ∑ i, ((e i : ℕ) : ℤ) • lb n i
  map_zero' := by simp
  map_add' e e' := by simp [add_smul, Finset.sum_add_distrib]

omit [NeZero n] in
lemma toLat_apply (e : Fin (rk n) →₀ ℕ) : toLat n e = ∑ i, ((e i : ℕ) : ℤ) • lb n i := rfl

omit [NeZero n] in
/-- The exponent of the `k`-th monomial of `F_s` is `μ_{k+s} - μ_k`, up to a common shift. -/
lemma toLat_expo (s k : Fin n) :
    toLat n (expo n s k) = (shiftM n) • ∑ i, lb n i
      + (⟨cosVal n ((k + s : Fin n) : ℕ), cosVal_mem n (k + s)⟩
        - ⟨cosVal n k, cosVal_mem n k⟩ : cosLattice n) := by
  rw [toLat_apply]
  simp_rw [expo_apply]
  rw [← (lb n).sum_repr ⟨cosVal n ((k + s : Fin n) : ℕ), cosVal_mem n (k + s)⟩,
    ← (lb n).sum_repr ⟨cosVal n k, cosVal_mem n k⟩, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [coord] at *
  module

end Weights

/-- Under Schanuel's conjecture, uniform mixing on `C_n` (`n ≥ 3`) forces all the `F_s` with
`s ≠ 0` to share a factor with two distinct monomials. -/
theorem exists_common_factor_of_uniform (hS : SchanuelConjecture) (n : ℕ) [NeZero n]
    (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    (hU : IsUniform (fun j => transition n t j ⟨0, by omega⟩)) :
    ∃ G : MvPolynomial (Fin (rk n)) ℚ, (∀ s : Fin n, s ≠ 0 → G ∣ Fpoly n s) ∧
      ∃ p ∈ G.support, ∃ q ∈ G.support, p ≠ q := by
  -- the autocorrelations vanish, so all `F_s` vanish at `u`
  have hFu : ∀ s : {s : Fin n // s ≠ 0}, MvPolynomial.aeval (uvec n t) (Fpoly n s.1) = 0 := by
    intro s
    rw [aeval_Fpoly n hn, autocorr_eq_zero_of_isUniform hn t hU s.1 s.2, mul_zero]
  -- Schanuel gives `r - 1` algebraically independent coordinates
  obtain ⟨S, hS1, hS2⟩ := exists_algebraicIndependent_of_schanuel hS (lam n)
    (lam_linearIndependent n) (lam_isAlgebraic n) t ht.ne'
  have hone : (1 : Fin n) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  -- hence a common factor with two distinct monomials
  obtain ⟨G, hG, p, hp, q, hq, hpq⟩ := exists_common_factor (uvec n t)
    (fun i => Complex.exp_ne_zero _) (fun s : {s : Fin n // s ≠ 0} => Fpoly n s.1) ⟨1, hone⟩
    (Fpoly_ne_zero n 1) hFu S hS1 hS2
  exact ⟨G, fun s hs => hG ⟨s, hs⟩, p, hp, q, hq, hpq⟩

/-- **Main theorem.** Assuming Schanuel's conjecture, no cycle `C_n` with `n ≥ 26` admits
instantaneous uniform mixing (definitions as in formal-conjectures' `cycle_mixing`). -/
theorem cycle_no_uniform_mixing_of_schanuel (hS : SchanuelConjecture) (n : ℕ) (hn : 26 ≤ n) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition n t j ⟨0, by omega⟩) := by
  rintro ⟨t, ht, hU⟩
  have : NeZero n := ⟨by omega⟩
  -- Steps 1-3: a common factor of all `F_s` with two distinct monomials
  obtain ⟨G, hG, p, hp, q, hq, hpq⟩ := exists_common_factor_of_uniform hS n (by omega) ht hU
  -- Step 4: the conjugates of `v = p - q` are small
  set v : cosLattice n := ∑ i, (((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ)) • lb n i with hv
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := sum_smul_eq_zero n h
    apply hpq
    ext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  have hsmall : ∀ a : (ZMod n)ˣ, |2 * sigma n a v| ≤ 8 * Real.sin (Real.pi / n) := by
    intro a
    set s : Fin n := ⟨((a⁻¹ : (ZMod n)ˣ) : ZMod n).val, ZMod.val_lt _⟩ with hs
    have : Fact (1 < n) := ⟨by omega⟩
    have hs0 : s ≠ 0 := by
      intro h
      have h1 := congrArg Fin.val h
      simp only [hs, Fin.val_zero] at h1
      rw [ZMod.val_eq_zero] at h1
      exact (Units.ne_zero _) h1
    set W := wt n a (expo n s 0) - (cosVal n ((a : ZMod n).val * ((0 + s : Fin n) : ℕ))
      - cosVal n ((a : ZMod n).val * ((0 : Fin n) : ℕ))) with hW
    have hwexpo : ∀ k, wt n a (expo n s k) = sigma n a ((shiftM n) • ∑ i, lb n i)
        + (cosVal n ((a : ZMod n).val * ((k + s : Fin n) : ℕ))
          - cosVal n ((a : ZMod n).val * (k : ℕ))) := by
      intro k
      rw [wt_eq]
      have hsum : (∑ i, ((expo n s k i : ℕ) : ℤ) • lb n i)
          = (shiftM n) • ∑ i, lb n i + (⟨cosVal n ((k + s : Fin n) : ℕ), cosVal_mem n (k + s)⟩
            - ⟨cosVal n k, cosVal_mem n k⟩ : cosLattice n) := toLat_expo n s k
      rw [hsum, map_add, map_sub, sigma_cos, sigma_cos]
    have hbounds : ∀ e ∈ (Fpoly n s).support,
        wt n a e ≤ sigma n a ((shiftM n) • ∑ i, lb n i) + 2 * Real.sin (Real.pi / n) ∧
        sigma n a ((shiftM n) • ∑ i, lb n i) - 2 * Real.sin (Real.pi / n) ≤ wt n a e := by
      intro e he
      obtain ⟨k, rfl⟩ := mem_support_Fpoly n he
      rw [hwexpo]
      have h1 := abs_cos_diff_le n ((a : ZMod n).val) s k
      have h2 := abs_sin_inv (n := n) (by omega) a
      simp only [hs] at h1
      rw [h2] at h1
      constructor <;> [linarith [le_abs_self (cosVal n ((a : ZMod n).val * ((k + s : Fin n) : ℕ))
          - cosVal n ((a : ZMod n).val * (k : ℕ)))];
        linarith [neg_abs_le (cosVal n ((a : ZMod n).val * ((k + s : Fin n) : ℕ))
          - cosVal n ((a : ZMod n).val * (k : ℕ)))]]
    have hF0 := Fpoly_ne_zero n s
    have hGs : G ∣ Fpoly n s := hG s hs0
    have w1 := weight_sub_le_width_of_dvd (wt n a) (wt_injective n a) hF0 hGs hp hq _ _
      (fun e he => (hbounds e he).1) (fun e he => (hbounds e he).2)
    have w2 := weight_sub_le_width_of_dvd (wt n a) (wt_injective n a) hF0 hGs hq hp _ _
      (fun e he => (hbounds e he).1) (fun e he => (hbounds e he).2)
    have hsv : sigma n a v = wt n a p - wt n a q := by rw [wt_sub_eq]
    rw [hsv, abs_mul, abs_two]
    have : |wt n a p - wt n a q| ≤ 4 * Real.sin (Real.pi / n) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  -- Step 5: contradiction with the norm bound
  have hnorm := one_le_prod_abs_sigma n v hv0
  have hsin : 8 * Real.sin (Real.pi / n) < 1 := by
    have h1 : Real.sin (Real.pi / n) ≤ Real.pi / n := Real.sin_le (by positivity)
    have h2 : Real.pi / n ≤ Real.pi / 26 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      exact_mod_cast hn
    have h3 := Real.pi_lt_d2
    have h4 : Real.pi / 26 < 1 / 8 := by rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    linarith
  have hsin0 : 0 ≤ 8 * Real.sin (Real.pi / n) := by
    have : 0 ≤ Real.sin (Real.pi / n) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ n by omega)))
    linarith
  have hprod : ∏ a : (ZMod n)ˣ, |2 * sigma n a v|
      ≤ (8 * Real.sin (Real.pi / n)) ^ Fintype.card (ZMod n)ˣ := by
    calc ∏ a : (ZMod n)ˣ, |2 * sigma n a v|
        ≤ ∏ _a : (ZMod n)ˣ, 8 * Real.sin (Real.pi / n) :=
          Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) (fun a _ => hsmall a)
      _ = (8 * Real.sin (Real.pi / n)) ^ Fintype.card (ZMod n)ˣ := by
          rw [Finset.prod_const, Finset.card_univ]
  have hcard : 0 < Fintype.card (ZMod n)ˣ := Fintype.card_pos
  have hlt : (8 * Real.sin (Real.pi / n)) ^ Fintype.card (ZMod n)ˣ < 1 :=
    pow_lt_one₀ hsin0 hsin hcard.ne'
  linarith

end AllCycles
