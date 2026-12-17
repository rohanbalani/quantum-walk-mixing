/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.Complex.Basic

/-!
# A common factor from algebraic dependence

If polynomials `F_s ∈ ℚ[X_1, …, X_r]` all vanish at a point `u ∈ (ℂ^*)^r` whose coordinates have
transcendence degree at least `r - 1`, then they share a factor with at least two monomials.
-/

@[expose] public noncomputable section

namespace AllCycles

open MvPolynomial

/-- Evaluating after singling out the variable `j`. -/
lemma eval₂_optionEquivLeft_rename {r : ℕ} (u : Fin r → ℂ) (j : Fin r)
    (f : MvPolynomial (Fin r) ℚ) :
    Polynomial.eval₂ (MvPolynomial.aeval (fun b : {i : Fin r // i ≠ j} => u b.1)).toRingHom (u j)
      (MvPolynomial.optionEquivLeft ℚ {i : Fin r // i ≠ j}
        (MvPolynomial.rename (Equiv.optionSubtypeNe j).symm f)) = MvPolynomial.aeval u f := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    have hX : Polynomial.eval₂
        (MvPolynomial.aeval (fun b : {i : Fin r // i ≠ j} => u b.1)).toRingHom
        (u j) (MvPolynomial.optionEquivLeft ℚ {i : Fin r // i ≠ j}
          (MvPolynomial.X ((Equiv.optionSubtypeNe j).symm i))) = u i := by
      by_cases hi : i = j
      · subst hi
        rw [Equiv.optionSubtypeNe_symm_self, MvPolynomial.optionEquivLeft_X_none,
          Polynomial.eval₂_X]
      · rw [Equiv.optionSubtypeNe_symm_of_ne hi, MvPolynomial.optionEquivLeft_X_some,
          Polynomial.eval₂_C]
        simp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, MvPolynomial.rename_X,
      MvPolynomial.aeval_X, hX]

theorem exists_common_factor {r : ℕ} {ι : Type*} (u : Fin r → ℂ) (hu : ∀ i, u i ≠ 0)
    (F : ι → MvPolynomial (Fin r) ℚ) (i₀ : ι) (hF0 : F i₀ ≠ 0)
    (hFu : ∀ s, MvPolynomial.aeval u (F s) = 0)
    (S : Finset (Fin r)) (hS : r ≤ S.card + 1)
    (hind : AlgebraicIndependent ℚ (fun i : S => u i)) :
    ∃ G : MvPolynomial (Fin r) ℚ, (∀ s, G ∣ F s) ∧
      ∃ p ∈ G.support, ∃ q ∈ G.support, p ≠ q := by
  by_cases hSu : ∀ j, j ∈ S
  · exfalso
    have hall : AlgebraicIndependent ℚ u := by
      let e : S ≃ Fin r := Equiv.subtypeUnivEquiv hSu
      have := hind.comp e.symm e.symm.injective
      convert this using 1
      funext i; rfl
    apply hF0
    apply hall
    rw [hFu, map_zero]
  push Not at hSu
  obtain ⟨j, hj⟩ := hSu
  have hS' : ∀ i, i ≠ j → i ∈ S := by
    have hsub : S ⊆ Finset.univ.erase j := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hi), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase j).card ≤ S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro i hi
    rw [heq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  -- the ring `R = ℚ[X_i : i ≠ j]` and the identification `ℚ[X] ≃ R[X_j]`
  set σ := {i : Fin r // i ≠ j}
  set R := MvPolynomial σ ℚ
  set e : Option σ ≃ Fin r := Equiv.optionSubtypeNe j
  set Φ : MvPolynomial (Fin r) ℚ ≃ₐ[ℚ] Polynomial R :=
    (MvPolynomial.renameEquiv ℚ e.symm).trans (MvPolynomial.optionEquivLeft ℚ σ)
  set ev : R →ₐ[ℚ] ℂ := MvPolynomial.aeval (fun b : σ => u b.1)
  have hev : Function.Injective ev := by
    have f_inj : Function.Injective (fun b : σ => (⟨b.1, hS' b.1 b.2⟩ : S)) := by
      intro a b h; exact Subtype.ext (congrArg (fun x : S => (x : Fin r)) h)
    have := hind.comp _ f_inj
    exact this
  -- evaluation is compatible with `Φ`
  have hkey : ∀ f : MvPolynomial (Fin r) ℚ,
      Polynomial.eval₂ ev.toRingHom (u j) (Φ f) = MvPolynomial.aeval u f :=
    fun f => eval₂_optionEquivLeft_rename u j f
  -- pass to the fraction field `K` of `R`
  set K := FractionRing R
  let evK : K →+* ℂ := IsFractionRing.lift hev
  let _ : Algebra K ℂ := evK.toAlgebra
  have hlift : ∀ a : R, algebraMap K ℂ (algebraMap R K a) = ev a := fun a =>
    IsFractionRing.lift_algebraMap hev a
  have hmap : ∀ f : MvPolynomial (Fin r) ℚ,
      Polynomial.aeval (u j) ((Φ f).map (algebraMap R K)) = MvPolynomial.aeval u f := by
    intro f
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hkey f]
    congr 1
    exact RingHom.ext hlift
  have hmapinj : Function.Injective (Polynomial.map (algebraMap R K)) :=
    Polynomial.map_injective _ (IsFractionRing.injective R K)
  have hne : (Φ (F i₀)).map (algebraMap R K) ≠ 0 := by
    intro h
    apply hF0
    have : Φ (F i₀) = 0 := hmapinj (by rw [h, Polynomial.map_zero])
    exact Φ.injective (by rw [this, map_zero])
  have hint : IsIntegral K (u j) :=
    (show IsAlgebraic K (u j) from ⟨_, hne, by rw [hmap, hFu]⟩).isIntegral
  set m := minpoly K (u j)
  have hm_dvd : ∀ s, m ∣ (Φ (F s)).map (algebraMap R K) := fun s =>
    minpoly.dvd K (u j) (by rw [hmap, hFu])
  -- clear denominators and take the primitive part
  set q := IsLocalization.integerNormalization (nonZeroDivisors R) m
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) m
  let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
  set P := q.primPart
  have hP : P.IsPrimitive := Polynomial.isPrimitive_primPart q
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have hq0 : q ≠ 0 := by
    rw [Ne, IsFractionRing.integerNormalization_eq_zero_iff]; exact hm0
  have hcont : q.content ≠ 0 := by
    rw [Ne, Polynomial.content_eq_zero_iff]; exact hq0
  set β := algebraMap R K b
  set γ := algebraMap R K q.content
  have hβ : β ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hγ : γ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hcont)
  have hPm : P.map (algebraMap R K) = Polynomial.C (β / γ) * m := by
    have h1 : q.map (algebraMap R K) = Polynomial.C γ * P.map (algebraMap R K) := by
      conv_lhs => rw [Polynomial.eq_C_content_mul_primPart q]
      rw [Polynomial.map_mul, Polynomial.map_C]
    have h2 : q.map (algebraMap R K) = Polynomial.C β * m := by
      rw [hq, ← algebraMap_smul K b m, Polynomial.smul_eq_C_mul]
    have h3 : Polynomial.C γ * P.map (algebraMap R K) = Polynomial.C β * m := h1.symm.trans h2
    calc P.map (algebraMap R K)
        = Polynomial.C γ⁻¹ * (Polynomial.C γ * P.map (algebraMap R K)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hγ, Polynomial.C_1, one_mul]
      _ = Polynomial.C (β / γ) * m := by
          rw [h3, ← mul_assoc, ← Polynomial.C_mul, div_eq_mul_inv, mul_comm β]
  -- `P` divides every `Φ F_s`
  have hPdvd : ∀ s, P ∣ Φ (F s) := by
    intro s
    apply hP.dvd_of_fraction_map_dvd_fraction_map (K := K)
    obtain ⟨h, hh⟩ := hm_dvd s
    refine ⟨Polynomial.C (γ / β) * h, ?_⟩
    rw [hh, hPm]
    have h1 : Polynomial.C (β / γ) * m * (Polynomial.C (γ / β) * h)
        = (Polynomial.C (β / γ) * Polynomial.C (γ / β)) * (m * h) := by ring
    rw [h1, ← Polynomial.C_mul, show β / γ * (γ / β) = 1 by field_simp, Polynomial.C_1, one_mul]
  refine ⟨Φ.symm P, fun s => ?_, ?_⟩
  · have := map_dvd Φ.symm (hPdvd s)
    rwa [AlgEquiv.symm_apply_apply] at this
  -- two distinct monomials
  have hN : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hcoeff : ∀ k, algebraMap R K (P.coeff k) = β / γ * m.coeff k := by
    intro k
    rw [← Polynomial.coeff_map, hPm, Polynomial.coeff_C_mul]
  have hP0 : P.coeff 0 ≠ 0 := by
    intro h
    have := hcoeff 0
    rw [h, map_zero] at this
    exact mul_ne_zero (div_ne_zero hβ hγ) (minpoly.coeff_zero_ne_zero hint (hu j)) this.symm
  have hPN : P.coeff m.natDegree ≠ 0 := by
    intro h
    have := hcoeff m.natDegree
    have hlc : m.coeff m.natDegree = 1 := (minpoly.monic hint).leadingCoeff
    rw [h, map_zero, hlc, mul_one] at this
    exact div_ne_zero hβ hγ this.symm
  obtain ⟨d₀, hd₀⟩ : (P.coeff 0).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hP0
  obtain ⟨d₁, hd₁⟩ : (P.coeff m.natDegree).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hPN
  set Q := (MvPolynomial.optionEquivLeft ℚ σ).symm P
  have hQ : MvPolynomial.optionEquivLeft ℚ σ Q = P := by simp [Q]
  have hG : Φ.symm P = MvPolynomial.rename e Q := by
    simp [Φ, Q, MvPolynomial.renameEquiv]
  have hcQ : ∀ (k : ℕ) (d : σ →₀ ℕ), Q.coeff (d.optionElim k) = (P.coeff k).coeff d := by
    intro k d
    rw [← MvPolynomial.optionEquivLeft_coeff_coeff, hQ]
  have hcG : ∀ y, (Φ.symm P).coeff (Finsupp.mapDomain e y) = Q.coeff y := by
    intro y
    rw [hG, MvPolynomial.coeff_rename_mapDomain e e.injective]
  refine ⟨Finsupp.mapDomain e (d₀.optionElim 0), ?_,
    Finsupp.mapDomain e (d₁.optionElim m.natDegree), ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, hcG, hcQ]; exact (MvPolynomial.mem_support_iff.mp hd₀)
  · rw [MvPolynomial.mem_support_iff, hcG, hcQ]; exact (MvPolynomial.mem_support_iff.mp hd₁)
  · intro h
    have h' := Finsupp.mapDomain_injective e.injective h
    have := congrArg (fun f : Option σ →₀ ℕ => f none) h'
    simp only [Finsupp.optionElim_apply_none] at this
    omega

end AllCycles
