import Mathlib
import Target

theorem Lev.char_sum_bound (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : AddChar G ℂ) (A : Finset G) (hχ : ∃ g : G, χ g ≠ 1)
    (hA : 3 * Fintype.card G ≤ 4 * A.card) :
    ‖∑ a ∈ A, χ a‖ ≤ (Fintype.card G : ℝ) - (A.card : ℝ) ∧
    (Fintype.card G : ℝ) - (A.card : ℝ) ≤ (A.card : ℝ) / 3 := by
  have hne : χ ≠ 1 := by
    intro h
    obtain ⟨g, hg⟩ := hχ
    exact hg (by rw [h]; rfl)
  have hsum : ∑ a : G, χ a = 0 := AddChar.sum_eq_zero_of_ne_one hne
  have hsplit : ∑ a ∈ A, χ a + ∑ a ∈ Aᶜ, χ a = 0 := by
    rw [Finset.sum_add_sum_compl, hsum]
  have heq : ∑ a ∈ A, χ a = -∑ a ∈ Aᶜ, χ a := eq_neg_of_add_eq_zero_left hsplit
  have hnorm : ∀ a : G, ‖χ a‖ = 1 := fun a => AddChar.norm_apply χ a
  have hcard : (Aᶜ.card : ℝ) = (Fintype.card G : ℝ) - (A.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]
  constructor
  · rw [heq, norm_neg, ← hcard]
    calc ‖∑ a ∈ Aᶜ, χ a‖ ≤ ∑ a ∈ Aᶜ, ‖χ a‖ := norm_sum_le _ _
      _ = (Aᶜ.card : ℝ) := by simp [hnorm]
  · have h' : (3 : ℝ) * (Fintype.card G : ℝ) ≤ 4 * (A.card : ℝ) := by exact_mod_cast hA
    linarith

theorem wishpool_solution : wishpool_target_prop := Lev.char_sum_bound
