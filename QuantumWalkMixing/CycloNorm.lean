/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Galois conjugates of the lattice spanned by `cos (2πk/n)`, and a norm bound
-/

open Complex

@[expose] public noncomputable section

namespace AllCycles

variable (n : ℕ) [NeZero n]

/-- `cos (2πk/n)`. -/
def cosVal (k : ℕ) : ℝ := Real.cos (2 * Real.pi * k / n)

/-- The lattice `Λ_n`: the `ℤ`-span of the numbers `cos (2πk/n)`, `0 ≤ k < n`. -/
def cosLattice : Submodule ℤ ℝ := Submodule.span ℤ (Set.range fun k : Fin n => cosVal n k)

omit [NeZero n] in
lemma cosVal_mem (k : Fin n) : cosVal n k ∈ cosLattice n :=
  Submodule.subset_span ⟨k, rfl⟩

/-- `ζ = exp (2πi/n)`. -/
def zetaC : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma zetaC_prim : IsPrimitiveRoot (zetaC n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

omit [NeZero n] in
lemma zetaC_ne_zero : zetaC n ≠ 0 := Complex.exp_ne_zero _

omit [NeZero n] in
lemma zetaC_pow (k : ℕ) : zetaC n ^ k = Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I) := by
  rw [zetaC, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

omit [NeZero n] in
lemma ofReal_cosVal (k : ℕ) :
    ((cosVal n k : ℝ) : ℂ) = (zetaC n ^ k + (zetaC n ^ k)⁻¹) / 2 := by
  rw [zetaC_pow, ← Complex.exp_neg, cosVal, Complex.ofReal_cos, Complex.cos]
  congr 2
  ring_nf

/-- The cyclotomic field `ℚ(ζ)` inside `ℂ`. -/
abbrev Kn : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zetaC n}

instance : IsCyclotomicExtension {n} ℚ (Kn n) :=
  (zetaC_prim n).intermediateField_adjoin_isCyclotomicExtension ℚ

instance : IsGalois ℚ (Kn n) := IsCyclotomicExtension.isGalois {n} ℚ (Kn n)

instance : FiniteDimensional ℚ (Kn n) := IsCyclotomicExtension.finiteDimensional {n} ℚ (Kn n)

/-- `ζ` as an element of `ℚ(ζ)`. -/
def zetaK : Kn n := ⟨zetaC n, IntermediateField.mem_adjoin_simple_self ℚ _⟩

lemma zetaK_pow_n : zetaK n ^ n = 1 := by
  apply Subtype.ext
  simp only [zetaK, IntermediateField.coe_pow, IntermediateField.coe_one]
  exact (zetaC_prim n).pow_eq_one

omit [NeZero n] in
lemma zetaK_ne_zero : zetaK n ≠ 0 := by
  intro h
  have := congrArg (fun x : Kn n => (x : ℂ)) h
  simp only [zetaK, IntermediateField.coe_zero] at this
  exact zetaC_ne_zero n this

omit [NeZero n] in
lemma coe_zetaK_pow (k : ℕ) : ((zetaK n ^ k : Kn n) : ℂ) = zetaC n ^ k := by
  simp [zetaK]

omit [NeZero n] in
lemma coe_two_Kn : ((2 : Kn n) : ℂ) = 2 := by
  have : (2 : Kn n) = algebraMap ℚ (Kn n) 2 := by simp
  rw [this, IntermediateField.coe_algebraMap_apply]
  simp

omit [NeZero n] in
/-- Every element of `Λ_n` lies in `ℚ(ζ)`. -/
lemma mem_Kn_of_mem {x : ℝ} (hx : x ∈ cosLattice n) : (x : ℂ) ∈ Kn n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [ofReal_cosVal]
    have h1 : zetaC n ^ (k : ℕ) ∈ Kn n :=
      pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
    exact div_mem (add_mem h1 (inv_mem h1)) (by
      have : (2 : ℂ) = algebraMap ℚ ℂ 2 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    have : ((a • x : ℝ) : ℂ) = (a : ℂ) * (x : ℂ) := by push_cast; simp [zsmul_eq_mul]
    rw [this]
    exact mul_mem (by
      have : (a : ℂ) = algebraMap ℚ ℂ a := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _) hx

/-- The inclusion `Λ_n → ℚ(ζ)`. -/
def toKn : cosLattice n →+ Kn n where
  toFun v := ⟨(v : ℝ), mem_Kn_of_mem n v.2⟩
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

omit [NeZero n] in
lemma coe_toKn (v : cosLattice n) : ((toKn n v : Kn n) : ℂ) = ((v : ℝ) : ℂ) := rfl

omit [NeZero n] in
lemma toKn_injective : Function.Injective (toKn n) := by
  intro v w h
  have := congrArg (fun x : Kn n => (x : ℂ)) h
  simp only [coe_toKn, Complex.ofReal_inj] at this
  exact Subtype.ext this

omit [NeZero n] in
lemma toKn_cosVal (k : Fin n) :
    toKn n ⟨cosVal n k, cosVal_mem n k⟩ = (zetaK n ^ (k : ℕ) + (zetaK n ^ (k : ℕ))⁻¹) / 2 := by
  apply Subtype.ext
  rw [coe_toKn, ofReal_cosVal]
  simp [zetaK, coe_two_Kn]

lemma irreducible_cyclotomic_rat : Irreducible (Polynomial.cyclotomic n ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)

/-- The Galois automorphism `ζ ↦ ζ^a`. -/
def tau (a : (ZMod n)ˣ) : Kn n ≃ₐ[ℚ] Kn n :=
  (IsCyclotomicExtension.autEquivPow (Kn n) (irreducible_cyclotomic_rat n)).symm a

lemma tau_zetaK (a : (ZMod n)ˣ) : tau n a (zetaK n) = zetaK n ^ ((a : ZMod n).val) := by
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (Kn n) (irreducible_cyclotomic_rat n)
    (tau n a) (zetaK_pow_n n)]
  simp [tau]

lemma tau_cos (a : (ZMod n)ˣ) (k : Fin n) :
    ((tau n a (toKn n ⟨cosVal n k, cosVal_mem n k⟩) : Kn n) : ℂ)
      = ((cosVal n ((a : ZMod n).val * k) : ℝ) : ℂ) := by
  rw [toKn_cosVal, map_div₀, map_add, map_inv₀, map_pow, tau_zetaK, ofReal_cosVal]
  have h2 : tau n a 2 = 2 := by
    have : (2 : Kn n) = algebraMap ℚ (Kn n) 2 := by simp
    rw [this, AlgEquiv.commutes]
  rw [h2, ← pow_mul]
  simp [zetaK, coe_two_Kn]

/-- The conjugate embedding `σ_a : Λ_n → ℝ`. -/
def sigma (a : (ZMod n)ˣ) : cosLattice n →+ ℝ :=
  (Complex.reAddGroupHom.comp ((Kn n).val.toAddMonoidHom.comp
    ((tau n a).toAlgHom.toAddMonoidHom.comp (toKn n))))

lemma sigma_apply (a : (ZMod n)ˣ) (v : cosLattice n) :
    sigma n a v = ((tau n a (toKn n v) : Kn n) : ℂ).re := rfl

/-- The conjugates are real: `τ_a(v) = σ_a(v)` as complex numbers. -/
lemma tau_eq_sigma (a : (ZMod n)ˣ) (v : cosLattice n) :
    ((tau n a (toKn n v) : Kn n) : ℂ) = ((sigma n a v : ℝ) : ℂ) := by
  obtain ⟨x, hx⟩ := v
  rw [sigma_apply]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [tau_cos]; simp
    | zero =>
      have : (⟨0, Submodule.zero_mem _⟩ : cosLattice n) = 0 := rfl
      rw [this, map_zero, map_zero]; simp
    | add x y hx' hy' hx hy =>
      have : (⟨x + y, Submodule.add_mem _ hx' hy'⟩ : cosLattice n) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [this, map_add, map_add]
      simp only [IntermediateField.coe_add, Complex.add_im, hx, hy, add_zero]
    | smul c x hx' hx =>
      have : (⟨c • x, Submodule.smul_mem _ c hx'⟩ : cosLattice n) = c • ⟨x, hx'⟩ := rfl
      rw [this, map_zsmul, map_zsmul]
      have hc : (((c • tau n a (toKn n ⟨x, hx'⟩)) : Kn n) : ℂ)
          = (c : ℂ) * ((tau n a (toKn n ⟨x, hx'⟩) : Kn n) : ℂ) := by
        rw [zsmul_eq_mul]; push_cast; rfl
      rw [hc, Complex.mul_im, hx]
      simp

lemma sigma_cos (a : (ZMod n)ˣ) (k : Fin n) :
    sigma n a ⟨cosVal n k, cosVal_mem n k⟩ = cosVal n ((a : ZMod n).val * k) := by
  rw [sigma_apply, tau_cos]; simp

lemma sigma_injective (a : (ZMod n)ˣ) : Function.Injective (sigma n a) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := tau_eq_sigma n a v
  rw [hv, Complex.ofReal_zero] at h
  have h' : tau n a (toKn n v) = 0 := Subtype.ext (by simpa using h)
  rw [map_eq_zero_iff _ (tau n a).injective] at h'
  exact (toKn_injective n) (by rw [h', map_zero])


lemma isIntegral_zetaK_pow (k : ℕ) : IsIntegral ℤ (zetaK n ^ k) := by
  refine IsIntegral.of_pow (NeZero.pos n) ?_
  rw [← pow_mul, mul_comm, pow_mul, zetaK_pow_n, one_pow]
  exact isIntegral_one

lemma isIntegral_zetaK_pow_inv (k : ℕ) : IsIntegral ℤ ((zetaK n ^ k)⁻¹) := by
  refine IsIntegral.of_pow (NeZero.pos n) ?_
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul, zetaK_pow_n, one_pow, inv_one]
  exact isIntegral_one

/-- `2v` is an algebraic integer for every `v ∈ Λ_n`. -/
lemma isIntegral_two_mul (v : cosLattice n) : IsIntegral ℤ (2 * toKn n v) := by
  obtain ⟨x, hx⟩ := v
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [toKn_cosVal, mul_div_cancel₀ _ two_ne_zero]
    exact (isIntegral_zetaK_pow n k).add (isIntegral_zetaK_pow_inv n k)
  | zero =>
    have : (⟨0, Submodule.zero_mem _⟩ : cosLattice n) = 0 := rfl
    rw [this, map_zero, mul_zero]; exact isIntegral_zero
  | add x y hx' hy' hx hy =>
    have : (⟨x + y, Submodule.add_mem _ hx' hy'⟩ : cosLattice n) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [this, map_add, mul_add]; exact hx.add hy
  | smul c x hx' hx =>
    have : (⟨c • x, Submodule.smul_mem _ c hx'⟩ : cosLattice n) = c • ⟨x, hx'⟩ := rfl
    rw [this, map_zsmul, mul_smul_comm]
    rw [zsmul_eq_mul]
    have := (isIntegral_algebraMap (R := ℤ) (A := Kn n) (x := c)).mul hx
    simpa using this

/-- **Norm bound.** For `0 ≠ v ∈ Λ_n`, the product of the conjugates of `2v` is at least `1` in
absolute value. -/
lemma one_le_prod_abs_sigma (v : cosLattice n) (hv : v ≠ 0) :
    (1 : ℝ) ≤ ∏ a : (ZMod n)ˣ, |2 * sigma n a v| := by
  set y : Kn n := 2 * toKn n v with hy
  have hy0 : y ≠ 0 := by
    refine mul_ne_zero two_ne_zero (fun h => hv ?_)
    exact toKn_injective n (by rw [h, map_zero])
  have hint : IsIntegral ℤ (Algebra.norm ℚ y) := Algebra.isIntegral_norm ℚ (isIntegral_two_mul n v)
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hnorm0 : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).mpr hy0
  have hN0 : N ≠ 0 := by
    rintro rfl; rw [map_zero] at hN; exact hnorm0 hN.symm
  have hprod := Algebra.norm_eq_prod_automorphisms ℚ y
  have hC : ((Algebra.norm ℚ y : ℚ) : ℂ) = ∏ g : Kn n ≃ₐ[ℚ] Kn n, ((g y : Kn n) : ℂ) := by
    have := congrArg (fun z : Kn n => (z : ℂ)) hprod
    simpa [IntermediateField.coe_algebraMap_apply, IntermediateField.coe_prod] using this
  have habs : |((Algebra.norm ℚ y : ℚ) : ℝ)| = ∏ g : Kn n ≃ₐ[ℚ] Kn n, ‖((g y : Kn n) : ℂ)‖ := by
    rw [← norm_prod, ← hC]
    simp
  have hre : ∏ g : Kn n ≃ₐ[ℚ] Kn n, ‖((g y : Kn n) : ℂ)‖
      = ∏ a : (ZMod n)ˣ, |2 * sigma n a v| := by
    symm
    refine Fintype.prod_equiv (IsCyclotomicExtension.autEquivPow (Kn n)
      (irreducible_cyclotomic_rat n)).symm.toEquiv _ _ (fun a => ?_)
    change |2 * sigma n a v| = ‖((tau n a y : Kn n) : ℂ)‖
    rw [hy, map_mul, map_ofNat, IntermediateField.coe_mul, coe_two_Kn, tau_eq_sigma, norm_mul]
    simp [abs_mul]
  rw [← hre, ← habs, ← hN]
  have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
  have h' : ((algebraMap ℤ ℚ N : ℚ) : ℝ) = (N : ℝ) := by simp
  rw [h']
  exact_mod_cast this

end AllCycles
