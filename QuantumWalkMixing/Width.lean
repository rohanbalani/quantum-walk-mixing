/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# A width inequality for factors of multivariate polynomials

For an injective additive weight `w` on exponent vectors, the `w`-width (maximum minus minimum
over the support) of a factor of a nonzero polynomial is at most the width of the polynomial
(`weight_sub_le_width_of_dvd`). If two injective weights single out the same extreme monomial of a
polynomial, they also single out the same extreme monomial of each of its factors
(`top_eq_of_dvd`). Weights may take values in any linearly ordered abelian group.
-/

open MvPolynomial Finset

@[expose] public section

namespace AllCycles

variable {σ R : Type*} [CommRing R] [IsDomain R]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- If `w` is an injective additive weight on exponents, then the product of the `w`-maximal
monomials of two nonzero polynomials survives in their product. -/
lemma exists_max_mem_support_mul (w : (σ →₀ ℕ) →+ Γ) (hw : Function.Injective w)
    {G H : MvPolynomial σ R} (hG : G ≠ 0) (hH : H ≠ 0) :
    ∃ a ∈ G.support, ∃ b ∈ H.support, a + b ∈ (G * H).support ∧
      (∀ a' ∈ G.support, w a' ≤ w a) ∧ (∀ b' ∈ H.support, w b' ≤ w b) := by
  classical
  have hGn : G.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hG
  have hHn : H.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hH
  obtain ⟨a, ha, hamax⟩ := G.support.exists_max_image w hGn
  obtain ⟨b, hb, hbmax⟩ := H.support.exists_max_image w hHn
  refine ⟨a, ha, b, hb, ?_, hamax, hbmax⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) (MvPolynomial.mem_support_iff.mp hb)
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    by_cases hx : x ∈ G.support
    · by_cases hy : y ∈ H.support
      · exfalso
        have h1 := hamax x hx
        have h2 := hbmax y hy
        have h3 : w x + w y = w a + w b := by rw [← map_add, ← map_add, hxy]
        have hx' : w x = w a := by
          refine le_antisymm h1 (not_lt.mp fun hlt => ?_)
          have := add_lt_add_of_lt_of_le hlt h2
          rw [h3] at this
          exact lt_irrefl _ this
        have hy' : w y = w b := by
          rw [hx'] at h3
          exact add_left_cancel h3
        exact hne (Prod.ext (hw hx') (hw hy'))
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hx, zero_mul]
  · intro h; exact absurd (by simp) h

/-- **Width lemma.** For an injective additive weight `w` and a factor `G` of a nonzero `F`,
the `w`-values of any two monomials of `G` differ by at most the `w`-width of `F`. -/
lemma weight_sub_le_width_of_dvd (w : (σ →₀ ℕ) →+ ℝ) (hw : Function.Injective w)
    {F G : MvPolynomial σ R} (hF : F ≠ 0) (hGF : G ∣ F)
    {p q : σ →₀ ℕ} (hp : p ∈ G.support) (hq : q ∈ G.support) (M m : ℝ)
    (hM : ∀ e ∈ F.support, w e ≤ M) (hm : ∀ e ∈ F.support, m ≤ w e) :
    w p - w q ≤ M - m := by
  obtain ⟨H, rfl⟩ := hGF
  have hG : G ≠ 0 := left_ne_zero_of_mul hF
  have hH : H ≠ 0 := right_ne_zero_of_mul hF
  obtain ⟨a, ha, b, hb, hab, hamax, hbmax⟩ := exists_max_mem_support_mul w hw hG hH
  have hw' : Function.Injective (-w) := fun x y h => hw (neg_injective h)
  obtain ⟨a', ha', b', hb', hab', hamin, hbmin⟩ := exists_max_mem_support_mul (-w) hw' hG hH
  have h1 := hM _ hab
  have h2 := hm _ hab'
  have h3 := hamax p hp
  have h4 := hamin q hq
  have h5 := hbmin b hb
  simp only [AddMonoidHom.neg_apply, map_add, neg_le_neg_iff] at h1 h2 h3 h4 h5 ⊢
  linarith

/-- **Top transfer.** Let `G ∣ F ≠ 0` and let `w`, `w'` be injective weights. If the `w`-maximal and
the `w'`-maximal monomials of `F` coincide, then so do the `w`-maximal and `w'`-maximal monomials
of `G`. -/
lemma top_eq_of_dvd (w w' : (σ →₀ ℕ) →+ Γ) (hw : Function.Injective w)
    (hw' : Function.Injective w') {F G : MvPolynomial σ R} (hF : F ≠ 0) (hGF : G ∣ F)
    {f : σ →₀ ℕ} (hf : f ∈ F.support) (hfw : ∀ e ∈ F.support, w e ≤ w f)
    (hfw' : ∀ e ∈ F.support, w' e ≤ w' f) {g g' : σ →₀ ℕ} (hg : g ∈ G.support)
    (hg' : g' ∈ G.support) (hgw : ∀ e ∈ G.support, w e ≤ w g)
    (hgw' : ∀ e ∈ G.support, w' e ≤ w' g') : g = g' := by
  classical
  obtain ⟨H, rfl⟩ := hGF
  have hG : G ≠ 0 := left_ne_zero_of_mul hF
  have hH : H ≠ 0 := right_ne_zero_of_mul hF
  -- the maximal monomial of `G * H` is the sum of those of `G` and `H`
  have key : ∀ v : (σ →₀ ℕ) →+ Γ, Function.Injective v →
      (∀ e ∈ (G * H).support, v e ≤ v f) → ∀ c ∈ G.support, (∀ e ∈ G.support, v e ≤ v c) →
      ∃ b ∈ H.support, f = c + b ∧ ∀ b' ∈ H.support, v b' ≤ v b := by
    intro v hv hfv c hc hcv
    obtain ⟨a, ha, b, hb, hab, hamax, hbmax⟩ := exists_max_mem_support_mul v hv hG hH
    obtain rfl : a = c := hv (le_antisymm (hcv a ha) (hamax c hc))
    refine ⟨b, hb, ?_, hbmax⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp (MvPolynomial.support_mul G H hf)
    have h1 : v f ≤ v (a + b) := by
      rw [← hxy, map_add, map_add]
      exact add_le_add (hamax x hx) (hbmax y hy)
    exact hv (le_antisymm h1 (hfv _ hab))
  obtain ⟨b, -, hfb, hbmax⟩ := key w hw hfw g hg hgw
  obtain ⟨b', hb', hfb', -⟩ := key w' hw' hfw' g' hg' hgw'
  have h3 : w g + w b = w g' + w b' := by rw [← map_add, ← map_add, ← hfb, ← hfb']
  have h4 : w g' = w g := by
    refine le_antisymm (hgw g' hg') (not_lt.mp fun hlt => ?_)
    have := add_lt_add_of_lt_of_le hlt (hbmax b' hb')
    rw [h3] at this
    exact lt_irrefl _ this
  exact (hw h4).symm

omit [IsDomain R] in
/-- A monomial of `G` that maximizes both `w` and `-w` on the support is the only one. -/
lemma eq_of_le_of_neg_le (w : (σ →₀ ℕ) →+ Γ) (hw : Function.Injective w) {G : MvPolynomial σ R}
    {g e : σ →₀ ℕ} (he : e ∈ G.support) (h1 : ∀ e ∈ G.support, w e ≤ w g)
    (h2 : ∀ e ∈ G.support, (-w) e ≤ (-w) g) : e = g :=
  hw (le_antisymm (h1 e he) (by simpa using h2 e he))

end AllCycles
