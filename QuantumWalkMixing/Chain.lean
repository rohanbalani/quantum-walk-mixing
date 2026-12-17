/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import QuantumWalkMixing.AllCycles
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Ruling out a common factor with a chain of weights

Under Schanuel's conjecture, uniform mixing on `C_n` gives a polynomial `G` with two distinct
monomials dividing every `F_s`, `s ≠ 0` (`exists_common_factor_of_uniform`). For `n ≥ 26` a norm
argument rules this out (`cycle_no_uniform_mixing_of_schanuel`). This file gives a second,
certificate-based argument, used for the odd cycles with `5 ≤ n ≤ 25` in `SmallCycles.lean`.

**Top transfer** (`top_eq_of_dvd`): if two injective weights `W, W'` single out the same extreme
monomial of some `F_s`, they single out the same extreme monomial of `G`. So a chain of weights
`W₀, W₁, …, W_N = -W₀`, each consecutive pair certified by some `F_s`, shows that the
`W₀`-maximal monomial of `G` is also `W₀`-minimal; as `W₀` is injective, `G` is a monomial
(`no_uniform_of_chain`).

The weights are `e ↦ (φ_w(∑ eᵢλᵢ), ±σ₁(∑ eᵢλᵢ))` in lexicographic order, where `φ_w` pairs an
integer vector `w` with the power-basis coordinates of `2v ∈ ℚ(ζ_n)`. The second component makes
every weight injective; a certificate only compares first components, which are integers computed
from a table of power-basis coordinates of `ζ^m`. Checking a certificate is a finite computation
(`decide`).
-/

open Complex

@[expose] public noncomputable section

namespace AllCycles

open EvenCycleMixing

/-! ## Lexicographic pairs of real weights -/

section LexWeights

variable {M : Type*} [AddCommMonoid M]

/-- The lexicographic pair `e ↦ (φ e, ψ e)` of two real weights. -/
def lexPair (φ ψ : M →+ ℝ) : M →+ Lex (ℝ × ℝ) where
  toFun e := toLex (φ e, ψ e)
  map_zero' := by simp
  map_add' a b := by simp; rfl

lemma lexPair_apply (φ ψ : M →+ ℝ) (e : M) : lexPair φ ψ e = toLex (φ e, ψ e) := rfl

lemma lexPair_injective (φ ψ : M →+ ℝ) (hψ : Function.Injective ψ) :
    Function.Injective (lexPair φ ψ) := by
  intro a b h
  apply hψ
  have := congrArg (fun x => (ofLex x).2) h
  simpa [lexPair_apply] using this

lemma lexPair_lt (φ ψ : M →+ ℝ) {a b : M} (h : φ a < φ b) : lexPair φ ψ a < lexPair φ ψ b := by
  rw [lexPair_apply, lexPair_apply, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

lemma neg_lexPair (φ ψ : M →+ ℝ) : -lexPair φ ψ = lexPair (-φ) (-ψ) := by
  ext e
  rfl

end LexWeights

/-! ## The power basis of `ℚ(ζ_n)` -/

section PowerBasis

variable (n : ℕ) [NeZero n]

lemma zetaK_prim : IsPrimitiveRoot (zetaK n) n :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp (zetaC_prim n)

/-- The power basis `1, ζ, …, ζ^(φ(n)-1)` of `ℚ(ζ_n)`. -/
def pbK : PowerBasis ℚ (Kn n) := (zetaK_prim n).powerBasis ℚ

lemma pbK_dim : (pbK n).dim = n.totient := by
  rw [← (pbK n).finrank, IsCyclotomicExtension.finrank (Kn n) (irreducible_cyclotomic_rat n)]

/-- The power basis, indexed by `Fin d` where `d = φ(n)`. -/
def bK {d : ℕ} (hd : n.totient = d) : Module.Basis (Fin d) ℚ (Kn n) :=
  (pbK n).basis.reindex (finCongr ((pbK_dim n).trans hd))

lemma bK_apply {d : ℕ} (hd : n.totient = d) (j : Fin d) : bK n hd j = zetaK n ^ (j : ℕ) := by
  simp [bK, pbK]
  rfl

lemma equivFun_pow_of_lt {d : ℕ} (hd : n.totient = d) {m : ℕ} (hm : m < d) :
    (bK n hd).equivFun (zetaK n ^ m) = Pi.single ⟨m, hm⟩ 1 := by
  rw [show zetaK n ^ m = bK n hd ⟨m, hm⟩ from (bK_apply n hd ⟨m, hm⟩).symm]
  funext j
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

lemma equivFun_of_eq_sum {d : ℕ} (hd : n.totient = d) (c : Fin d → ℚ) {x : Kn n}
    (h : x = ∑ j, c j • zetaK n ^ (j : ℕ)) : (bK n hd).equivFun x = c := by
  have : ∑ j, c j • zetaK n ^ (j : ℕ) = (bK n hd).equivFun.symm c := by
    rw [Module.Basis.equivFun_symm_apply]
    simp [bK_apply]
  rw [h, this, LinearEquiv.apply_symm_apply]

/-- For a prime `p ∣ n`, the `p` powers `ζ^(k + j n/p)` sum to zero. -/
lemma sum_zetaK_pow (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (k : ℕ) :
    ∑ j ∈ Finset.range p, zetaK n ^ (k + j * (n / p)) = 0 := by
  have h1 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hpn) hp.pos).ne'
  have h2 := (zetaK_prim n).pow_of_dvd h1 (Nat.div_dvd_of_dvd hpn)
  rw [Nat.div_div_self hpn (NeZero.ne n)] at h2
  have h3 := h2.geom_sum_eq_zero hp.one_lt
  calc ∑ j ∈ Finset.range p, zetaK n ^ (k + j * (n / p))
      = zetaK n ^ k * ∑ j ∈ Finset.range p, (zetaK n ^ (n / p)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_add, ← pow_mul, mul_comm (n / p) j]
    _ = 0 := by rw [h3, mul_zero]

lemma zetaK_pow_inv (k : Fin n) : (zetaK n ^ (k : ℕ))⁻¹ = zetaK n ^ ((-k : Fin n) : ℕ) := by
  rw [eq_comm]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  have h : n ∣ ((-k : Fin n) : ℕ) + (k : ℕ) := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Fin.val_add, neg_add_cancel, Fin.val_zero]
  obtain ⟨c, hc⟩ := h
  rw [hc, pow_mul, zetaK_pow_n, one_pow]

end PowerBasis

/-! ## Weights from power-basis coordinates -/

section Weights

variable (n : ℕ) [NeZero n] {d : ℕ}

/-- Power-basis coordinates of `ζ^m`, `m < n`: unit vectors for `m < d`, and above that the
rows of a table `R` of reductions of `ζ^d, …, ζ^(n-1)`. -/
def pTab (R : Fin (n - d) → Fin d → ℤ) (m : Fin n) (j : Fin d) : ℤ :=
  if h : (m : ℕ) < d then (if (j : ℕ) = m then 1 else 0)
  else R ⟨m - d, by have := m.isLt; omega⟩ j

lemma pTab_correct (hd : n.totient = d) (R : Fin (n - d) → Fin d → ℤ)
    (hR : ∀ i : Fin (n - d), zetaK n ^ (d + (i : ℕ)) = ∑ j, (R i j : ℚ) • zetaK n ^ (j : ℕ))
    (m : Fin n) : (bK n hd).equivFun (zetaK n ^ (m : ℕ)) = fun j => (pTab n R m j : ℚ) := by
  by_cases hm : (m : ℕ) < d
  · rw [equivFun_pow_of_lt n hd hm]
    funext j
    simp only [pTab, hm, ↓reduceDIte, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> simp
  · apply equivFun_of_eq_sum
    have h := hR ⟨m - d, by have := m.isLt; omega⟩
    have e : d + (m - d) = (m : ℕ) := by omega
    simp only [e] at h
    simpa [pTab, hm] using h

/-- The weight `v ↦ ∑ⱼ wⱼ · (coefficient of ζ^j in 2v)` on the lattice `Λ_n`. -/
def phiW (hd : n.totient = d) (w : Fin d → ℤ) : cosLattice n →+ ℝ where
  toFun v := ((∑ j, (w j : ℚ) * (bK n hd).equivFun (2 * toKn n v) j : ℚ) : ℝ)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

lemma phiW_neg (hd : n.totient = d) (w : Fin d → ℤ) : phiW n hd (-w) = -phiW n hd w := by
  ext v
  simp [phiW, Finset.sum_neg_distrib]

lemma phiW_cos (hd : n.totient = d) (P : Fin n → Fin d → ℤ)
    (hP : ∀ m : Fin n, (bK n hd).equivFun (zetaK n ^ (m : ℕ)) = fun j => (P m j : ℚ))
    (w : Fin d → ℤ) (k : Fin n) :
    phiW n hd w ⟨cosVal n k, cosVal_mem n k⟩ = ((∑ j, w j * (P k j + P (-k) j) : ℤ) : ℝ) := by
  have h2 : (2 : Kn n) * toKn n ⟨cosVal n k, cosVal_mem n k⟩
      = zetaK n ^ (k : ℕ) + zetaK n ^ ((-k : Fin n) : ℕ) := by
    rw [toKn_cosVal, zetaK_pow_inv, mul_div_cancel₀ _ two_ne_zero]
  simp only [phiW, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h2, map_add, hP, Pi.add_apply]
  push_cast
  simp [mul_add]

/-- The value of the first component of a chain weight on the `k`-th monomial of `F_s`,
up to a constant. -/
def valT (P : Fin n → Fin d → ℤ) (w : Fin d → ℤ) (s k : Fin n) : ℤ :=
  ∑ j, w j * ((P (k + s) j + P (-(k + s)) j) - (P k j + P (-k) j))

lemma phiW_expo (hd : n.totient = d) (P : Fin n → Fin d → ℤ)
    (hP : ∀ m : Fin n, (bK n hd).equivFun (zetaK n ^ (m : ℕ)) = fun j => (P m j : ℚ))
    (w : Fin d → ℤ) (s k : Fin n) :
    phiW n hd w (toLat n (expo n s k))
      = phiW n hd w ((shiftM n) • ∑ i, lb n i) + (valT n P w s k : ℝ) := by
  rw [toLat_expo, map_add, map_sub, phiW_cos n hd P hP, phiW_cos n hd P hP]
  simp only [valT]
  push_cast
  simp [mul_sub, Finset.sum_sub_distrib]

/-- The chain weights: `(φ_w ∘ λ, ±σ₁ ∘ λ)` in lexicographic order. -/
def cw (hd : n.totient = d) (w : Fin d → ℤ) (b : Bool) :
    (Fin (rk n) →₀ ℕ) →+ Lex (ℝ × ℝ) :=
  lexPair ((phiW n hd w).comp (toLat n)) (if b then wt n 1 else -wt n 1)

lemma cw_injective (hd : n.totient = d) (w : Fin d → ℤ) (b : Bool) :
    Function.Injective (cw n hd w b) := by
  apply lexPair_injective
  cases b
  · exact neg_injective.comp (wt_injective n 1)
  · exact wt_injective n 1

lemma cw_neg (hd : n.totient = d) (w : Fin d → ℤ) : cw n hd (-w) false = -cw n hd w true := by
  rw [cw, cw, neg_lexPair, phiW_neg]
  rfl

omit [NeZero n] in
lemma expo_mem_support (s k : Fin n) : expo n s k ∈ (Fpoly n s).support := by
  classical
  rw [MvPolynomial.mem_support_iff, Fpoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨k, by simp⟩)

/-- The index `k₀` gives the strict maximum of `valT` on `F_s`. -/
def IsTopIdx (P : Fin n → Fin d → ℤ) (w : Fin d → ℤ) (s k₀ : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ k₀ → valT n P w s k < valT n P w s k₀

instance (P : Fin n → Fin d → ℤ) (w : Fin d → ℤ) (s k₀ : Fin n) :
    Decidable (IsTopIdx n P w s k₀) := by
  unfold IsTopIdx; infer_instance

lemma cw_top (hd : n.totient = d) (P : Fin n → Fin d → ℤ)
    (hP : ∀ m : Fin n, (bK n hd).equivFun (zetaK n ^ (m : ℕ)) = fun j => (P m j : ℚ))
    (w : Fin d → ℤ) (b : Bool) {s k₀ : Fin n} (h : IsTopIdx n P w s k₀) :
    ∀ e ∈ (Fpoly n s).support, cw n hd w b e ≤ cw n hd w b (expo n s k₀) := by
  intro e he
  obtain ⟨k, rfl⟩ := mem_support_Fpoly n he
  by_cases hk : k = k₀
  · rw [hk]
  · apply le_of_lt
    apply lexPair_lt
    simp only [AddMonoidHom.comp_apply, phiW_expo n hd P hP]
    have := h k hk
    have : (valT n P w s k : ℝ) < valT n P w s k₀ := by exact_mod_cast this
    linarith

/-! ## Chains -/

/-- Each step of a chain records `(s, k, w', b')`: the polynomial `F_s`, its common top index
`k` for the current weight and the next one, and the next weight `(w', b')`. -/
def chainOK (P : Fin n → Fin d → ℤ) :
    (Fin d → ℤ) → List (Fin n × Fin n × (Fin d → ℤ) × Bool) → Bool
  | _, [] => true
  | w, (s, k, w', _) :: rest =>
      decide (s ≠ 0) && decide (IsTopIdx n P w s k) && decide (IsTopIdx n P w' s k) &&
        chainOK P w' rest

/-- The last weight of a chain. -/
def chainEnd : (Fin d → ℤ) × Bool → List (Fin n × Fin n × (Fin d → ℤ) × Bool) →
    (Fin d → ℤ) × Bool
  | x, [] => x
  | _, (_, _, w', b') :: rest => chainEnd (w', b') rest

lemma chain_sound (hd : n.totient = d) (P : Fin n → Fin d → ℤ)
    (hP : ∀ m : Fin n, (bK n hd).equivFun (zetaK n ^ (m : ℕ)) = fun j => (P m j : ℚ))
    {G : MvPolynomial (Fin (rk n)) ℚ} (hG : ∀ s : Fin n, s ≠ 0 → G ∣ Fpoly n s) :
    ∀ (steps : List (Fin n × Fin n × (Fin d → ℤ) × Bool)) (w : Fin d → ℤ) (b : Bool)
      (g g' : Fin (rk n) →₀ ℕ), chainOK n P w steps = true →
      g ∈ G.support → (∀ e ∈ G.support, cw n hd w b e ≤ cw n hd w b g) →
      g' ∈ G.support →
      (∀ e ∈ G.support, cw n hd (chainEnd n (w, b) steps).1 (chainEnd n (w, b) steps).2 e ≤
        cw n hd (chainEnd n (w, b) steps).1 (chainEnd n (w, b) steps).2 g') →
      g = g'
  | [], w, b, g, g', _, hg, hgmax, hg', hg'max =>
      cw_injective n hd w b (le_antisymm (hg'max g hg) (hgmax g' hg'))
  | (s, k, w', b') :: rest, w, b, g, g', hc, hg, hgmax, hg', hg'max => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hs, h1⟩, h2⟩, hrest⟩ := hc
      obtain ⟨g'', hg'', hg''max⟩ := G.support.exists_max_image (cw n hd w' b') ⟨g, hg⟩
      have e1 : g = g'' :=
        top_eq_of_dvd (cw n hd w b) (cw n hd w' b') (cw_injective n hd w b)
          (cw_injective n hd w' b') (Fpoly_ne_zero n s) (hG s hs) (expo_mem_support n s k)
          (cw_top n hd P hP w b h1) (cw_top n hd P hP w' b' h2) hg hg'' hgmax hg''max
      exact e1.trans (chain_sound hd P hP hG rest w' b' g'' g' hrest hg'' hg''max hg' hg'max)

/-- **Chain certificate.** Under Schanuel's conjecture, a valid chain from `w₀` to `-w₀` rules out
uniform mixing on `C_n`. -/
theorem no_uniform_of_chain (hS : SchanuelConjecture) (hn : 3 ≤ n) (hd : n.totient = d)
    (R : Fin (n - d) → Fin d → ℤ)
    (hR : ∀ i : Fin (n - d), zetaK n ^ (d + (i : ℕ)) = ∑ j, (R i j : ℚ) • zetaK n ^ (j : ℕ))
    (w₀ : Fin d → ℤ) (steps : List (Fin n × Fin n × (Fin d → ℤ) × Bool))
    (hc : chainOK n (pTab n R) w₀ steps = true) (he : chainEnd n (w₀, true) steps = (-w₀, false)) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition n t j ⟨0, by omega⟩) := by
  rintro ⟨t, ht, hU⟩
  obtain ⟨G, hG, p, hp, q, hq, hpq⟩ := exists_common_factor_of_uniform hS n hn ht hU
  have hP := pTab_correct n hd R hR
  obtain ⟨g, hg, hgmax⟩ := G.support.exists_max_image (cw n hd w₀ true) ⟨p, hp⟩
  obtain ⟨g', hg', hg'max⟩ := G.support.exists_max_image (cw n hd (-w₀) false) ⟨p, hp⟩
  have heq : g = g' := chain_sound n hd (pTab n R) hP hG steps w₀ true g g' hc hg hgmax hg'
    (by rw [he]; exact hg'max)
  subst heq
  have key : ∀ e ∈ G.support, e = g := fun e he' =>
    eq_of_le_of_neg_le (cw n hd w₀ true) (cw_injective n hd w₀ true) he' hgmax
      (by rw [← cw_neg]; exact hg'max)
  exact hpq ((key p hp).trans (key q hq).symm)

end Weights

end AllCycles
