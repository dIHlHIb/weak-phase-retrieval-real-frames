import Small
/-! Relate the product formulation to a single sign on common support. -/
namespace Weak
open Finset
noncomputable section
variable {n m : ℕ}

def phase (a : ℝ) : ℝ := if a < 0 then -1 else if 0 < a then 1 else 0

theorem sign_rule {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (phase a = phase b ↔ 0 ≤ a*b) ∧ (phase a = -phase b ↔ a*b ≤ 0) := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with k | k
  · have p := mul_pos_of_neg_of_neg h k
    norm_num [phase,h,k,p.le,not_le.mpr p]
  · have p := mul_neg_of_neg_of_pos h k
    norm_num [phase,h,k,not_lt.mpr k.le,p.le,not_le.mpr p]
  · have p := mul_neg_of_pos_of_neg h k
    norm_num [phase,h,k,not_lt.mpr h.le,p.le,not_le.mpr p]
  · have p := mul_pos h k
    norm_num [phase,h,k,not_lt.mpr h.le,not_lt.mpr k.le,p.le,not_le.mpr p]

theorem common_support (x y : V n) :
    Agree x y ↔ ∃ θ : ℝ, |θ| = 1 ∧
      ∀ a, x a ≠ 0 → y a ≠ 0 → phase (x a) = θ * phase (y a) := by
  constructor
  · rintro (h | h)
    · exact ⟨1, by simp, fun a ha hb => by simpa using (sign_rule ha hb).1.mpr (h a)⟩
    · exact ⟨-1, by simp, fun a ha hb => by simpa using (sign_rule ha hb).2.mpr (h a)⟩
  · rintro ⟨θ, hθ, h⟩
    rcases abs_eq_abs.mp (show |θ| = |(1:ℝ)| by simpa) with rfl | rfl
    · left
      intro a
      by_cases ha : x a = 0
      · simp [ha]
      by_cases hb : y a = 0
      · simp [hb]
      exact (sign_rule ha hb).1.mp (by simpa using h a ha hb)
    · right
      intro a
      by_cases ha : x a = 0
      · simp [ha]
      by_cases hb : y a = 0
      · simp [hb]
      exact (sign_rule ha hb).2.mp (by simpa using h a ha hb)

def Frame (F : Rows n m) := ∀ x, Kill F univ x → x = 0

theorem auto_frame (hn : 2 ≤ n) {F : Rows n m} (h : WPR F) : Frame F := by
  intro x hx
  by_contra hnz
  exact no_wide_side h (S := univ) (by simp; omega) hnz hx

def FrameMinimum (n m : ℕ) : Prop :=
  (∃ F : Rows n m, Frame F ∧ WPR F) ∧ ∀ k, ∀ F : Rows n k, Frame F → WPR F → m ≤ k

theorem frame_min (hn : 2 ≤ n) (h : Minimum n m) : FrameMinimum n m := by
  obtain ⟨⟨G,hG⟩,lo⟩ := h
  exact ⟨⟨G, auto_frame hn hG,hG⟩,fun k F _ => lo k F⟩

theorem frame_minima : FrameMinimum 1 1 ∧ FrameMinimum 2 2 ∧
    FrameMinimum 3 4 ∧ FrameMinimum 4 7 := by
  obtain ⟨_,h2,h3,h4⟩ := small_minima
  refine ⟨?_,frame_min (by decide) h2,frame_min (by decide) h3,frame_min (by decide) h4⟩
  constructor
  · exact ⟨vandermonde 1 1, vander_spark 1 1 univ (by decide), dim_one _⟩
  · intro k F hf _
    by_contra! hl
    obtain ⟨x,hx,hu⟩ := normal F univ (by rw [card_univ, Fintype.card_fin]; exact hl)
    exact hx (hf x hu)
end
end Weak
