/-
Copyright (c) 2026 Rohan Balani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohan Balani
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Schanuel's conjecture and the exponentials `exp (-i t λ_i)`
-/

open Complex

@[expose] public noncomputable section

namespace AllCycles

/-- **Schanuel's conjecture**, stated exactly as in google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/Schanuel.lean`, `Schanuel.schanuel_conjecture`) and openai/math
(`lean/ComparatorChallenges/Schanuel.lean`,
`OAI.NumberTheory.Transcendence.schanuel`). -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Under Schanuel's conjecture, if `λ_1, …, λ_r` are `ℚ`-linearly independent real algebraic
numbers and `t ≠ 0`, then at least `r - 1` of the numbers `exp (-i t λ_i)` are algebraically
independent. -/
theorem exists_algebraicIndependent_of_schanuel (hS : SchanuelConjecture) {r : ℕ}
    (lam : Fin r → ℝ) (hlam : LinearIndependent ℚ lam)
    (hlam_alg : ∀ i, IsAlgebraic ℚ ((lam i : ℝ) : ℂ)) (t : ℝ) (ht : t ≠ 0) :
    ∃ S : Finset (Fin r), r ≤ S.card + 1 ∧
      AlgebraicIndependent ℚ (fun i : S => Complex.exp (-Complex.I * t * lam i)) := by
  classical
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact ⟨∅, by simp, algebraicIndependent_empty_type⟩
  set i₀ : Fin r := ⟨0, hr⟩
  set c : ℂ := -Complex.I * t with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast ht)
  set x : Fin r → ℂ := fun i => c * lam i with hx
  -- linear independence of `x`
  have hxli : LinearIndependent ℚ x := by
    have h1 : LinearIndependent ℚ (fun i => ((lam i : ℝ) : ℂ)) := by
      have := hlam.map' ((Complex.ofRealLI.toLinearMap).restrictScalars ℚ)
        (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
      exact this
    have := h1.map' ((LinearMap.mulLeft ℂ c).restrictScalars ℚ)
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc0))
    exact this
  have hSch := hS r x hxli
  set L := IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Complex.exp ∘ x)) with hL
  have hxL : ∀ i, x i ∈ L := fun i => IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have huL : ∀ i, Complex.exp (x i) ∈ L :=
    fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  set u' : Fin r → L := fun i => ⟨Complex.exp (x i), huL i⟩
  set x' : Fin r → L := fun i => ⟨x i, hxL i⟩
  set T : Set L := Set.range u' ∪ {x' i₀}
  have hlam0 : lam i₀ ≠ 0 := hlam.ne_zero i₀
  have hx0 : x' i₀ ≠ 0 := by
    intro h
    have := congrArg (fun y : L => (y : ℂ)) h
    simp only [x', IntermediateField.coe_zero, hx] at this
    exact mul_ne_zero hc0 (by exact_mod_cast hlam0) this
  -- every generator of `L` is algebraic over `ℚ[T]`
  have hgen : ∀ z ∈ Algebra.adjoin ℚ (Set.range x ∪ Set.range (Complex.exp ∘ x)),
      ∀ hz : z ∈ L, IsAlgebraic (Algebra.adjoin ℚ T) (⟨z, hz⟩ : L) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      intro hzL
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · -- `x i = (λ_i / λ_{i₀}) * x i₀`
        set q : L := ⟨x i, hzL⟩ / x' i₀
        have hq : IsAlgebraic ℚ q := by
          rw [← isAlgebraic_algHom_iff L.val Subtype.val_injective]
          have : L.val q = ((lam i / lam i₀ : ℝ) : ℂ) := by
            simp only [q, IntermediateField.coe_val, IntermediateField.coe_div, x', hx]
            push_cast
            field_simp
          rw [this]
          have h1 := (hlam_alg i).mul ((IsAlgebraic.inv_iff).mpr (hlam_alg i₀))
          simpa [div_eq_mul_inv] using h1
        have hq' : IsAlgebraic (Algebra.adjoin ℚ T) q :=
          hq.extendScalars (FaithfulSMul.algebraMap_injective _ _)
        have hx0' : IsAlgebraic (Algebra.adjoin ℚ T) (x' i₀) :=
          isAlgebraic_algebraMap (⟨x' i₀, Algebra.subset_adjoin (Or.inr rfl)⟩ :
            Algebra.adjoin ℚ T)
        have heq : (⟨x i, hzL⟩ : L) = q * x' i₀ := by
          simp only [q, div_mul_cancel₀ _ hx0]
        rw [heq]
        exact hq'.mul hx0'
      · have : (⟨(Complex.exp ∘ x) i, hzL⟩ : L) = u' i := rfl
        rw [this]
        exact isAlgebraic_algebraMap (⟨u' i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ :
          Algebra.adjoin ℚ T)
    | algebraMap q =>
      intro hzL
      have : (⟨algebraMap ℚ ℂ q, hzL⟩ : L) = algebraMap ℚ L q := rfl
      rw [this, IsScalarTower.algebraMap_apply ℚ (Algebra.adjoin ℚ T) L]
      exact isAlgebraic_algebraMap _
    | add a b ha hb iha ihb =>
      intro hzL
      have hab : (⟨a + b, hzL⟩ : L) = ⟨a, IntermediateField.algebra_adjoin_le_adjoin ℚ _ ha⟩ +
          ⟨b, IntermediateField.algebra_adjoin_le_adjoin ℚ _ hb⟩ := rfl
      rw [hab]
      exact (iha _).add (ihb _)
    | mul a b ha hb iha ihb =>
      intro hzL
      have hab : (⟨a * b, hzL⟩ : L) = ⟨a, IntermediateField.algebra_adjoin_le_adjoin ℚ _ ha⟩ *
          ⟨b, IntermediateField.algebra_adjoin_le_adjoin ℚ _ hb⟩ := rfl
      rw [hab]
      exact (iha _).mul (ihb _)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ T) L := by
    constructor
    intro y
    obtain ⟨a, ha, b, hb, hy⟩ := (IntermediateField.mem_adjoin_iff_div).mp y.2
    have haL := IntermediateField.algebra_adjoin_le_adjoin ℚ _ ha
    have hbL := IntermediateField.algebra_adjoin_le_adjoin ℚ _ hb
    have hA := hgen a ha haL
    have hB := hgen b hb hbL
    by_cases hb0 : (⟨b, hbL⟩ : L) = 0
    · have : y = 0 := by
        apply Subtype.ext
        have hb0' : b = 0 := by simpa using congrArg (fun w : L => (w : ℂ)) hb0
        rw [hy, hb0', div_zero]; rfl
      rw [this]; exact isAlgebraic_zero
    · refine IsAlgebraic.of_mul (y := (⟨b, hbL⟩ : L)) (mem_nonZeroDivisors_of_ne_zero hb0) hB ?_
      have : (⟨b, hbL⟩ : L) * y = ⟨a, haL⟩ := by
        apply Subtype.ext
        have hb0' : b ≠ 0 := fun h => hb0 (Subtype.ext h)
        simp only [IntermediateField.coe_mul]
        rw [hy]; field_simp
      rw [this]; exact hA
  obtain ⟨B, hBT, hB⟩ := exists_isTranscendenceBasis_subset (R := ℚ) T
  -- `B` has at least `r` elements
  have hTfin : T.Finite := (Set.finite_range u').union (Set.finite_singleton _)
  have hBfin : B.Finite := hTfin.subset hBT
  have hcardB : r ≤ B.ncard := by
    have h1 : (r : Cardinal) ≤ Cardinal.mk B := by
      rw [hB.cardinalMk_eq_trdeg]; exact hSch
    have : Finite B := hBfin.to_subtype
    rw [← Nat.cast_card, Nat.card_coe_set_eq] at h1
    exact_mod_cast h1
  -- remove `x i₀`
  set B' : Set L := B \ {x' i₀}
  have hB'fin : B'.Finite := hBfin.sdiff
  have hcardB' : B.ncard ≤ B'.ncard + 1 := by
    have := Set.ncard_le_ncard_sdiff_add_ncard B {x' i₀}
    rwa [Set.ncard_singleton] at this
  have hB'u : ∀ y ∈ B', y ∈ Set.range u' := by
    intro y hy
    rcases hBT hy.1 with h | h
    · exact h
    · exact absurd h hy.2
  have hindB' : AlgebraicIndependent ℚ (fun y : B' => ((y : L) : ℂ)) := by
    have h1 : AlgebraicIndependent ℚ ((↑) : B' → L) :=
      hB.1.comp (Set.inclusion Set.sdiff_subset) (Set.inclusion_injective Set.sdiff_subset)
    exact h1.map' (f := L.val) Subtype.val_injective
  -- choose indices
  let idx : L → Fin r := fun y => if h : y ∈ Set.range u' then Classical.choose h else i₀
  have hidx : ∀ y ∈ B', u' (idx y) = y := by
    intro y hy
    simp only [idx, dite_eq_left (hB'u y hy)]
    exact Classical.choose_spec (hB'u y hy)
  have hinj : Set.InjOn idx B' := by
    intro y hy y' hy' h
    rw [← hidx y hy, ← hidx y' hy', h]
  set S := hB'fin.toFinset.image idx
  have hScard : S.card = B'.ncard := by
    rw [Finset.card_image_of_injOn (by simpa using hinj), Set.ncard_eq_toFinset_card _ hB'fin]
  have hSmem : ∀ i ∈ S, u' i ∈ B' := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
    rw [Set.Finite.mem_toFinset] at hy
    rw [hidx y hy]; exact hy
  have hidxS : ∀ i ∈ S, idx (u' i) = i := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
    rw [Set.Finite.mem_toFinset] at hy
    rw [hidx y hy]
  let g : S → B' := fun i => ⟨u' i, hSmem i i.2⟩
  have hg : Function.Injective g := by
    intro i i' h
    have h' : u' i = u' i' := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hidxS i i.2, ← hidxS i' i'.2, h']
  refine ⟨S, by omega, ?_⟩
  have := hindB'.comp g hg
  convert this using 1
  funext i
  rfl

end AllCycles
