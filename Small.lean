import Four
import Upper

namespace Weak
noncomputable section

theorem dim_one {m : ℕ} (F : Rows 1 m) : WPR F := by
  intro x y _
  rcases le_total 0 (x 0 * y 0) with hp | hp
  · left; intro i; fin_cases i; exact hp
  · right; intro i; fin_cases i; exact hp

theorem via_products {n : ℕ} {x y : V n}
    (h : ∀ i j, i ≠ j → x i * x j = y i * y j) : Agree x y := by
  by_cases he : ∀ i, 0 ≤ x i * y i
  · exact .inl he
  push_neg at he
  obtain ⟨i,hi⟩ := he
  right
  intro j
  by_cases hij : i = j
  · subst j; exact hi.le
  by_contra! hp
  have hn := mul_neg_of_neg_of_pos hi hp
  rw [mul_mul_mul_comm, h i j hij] at hn
  exact not_lt_of_ge (mul_self_nonneg _) hn

def signs2 : Rows 2 2 := ![row ![1,1], row ![1,-1]]
def signs3 : Rows 3 4 :=
  ![row ![1,1,1],row ![1,1,-1],row ![1,-1,1],row ![1,-1,-1]]

theorem dim_two : WPR signs2 := by
  intro x y he
  have h0 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he 0)
  have h1 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he 1)
  simp [signs2, row, Fin.sum_univ_succ] at h0 h1
  have e : x 0 * x 1 = y 0 * y 1 := by linarith
  apply via_products
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact e | exact (mul_comm _ _).trans (e.trans (mul_comm _ _))

theorem dim_three : WPR signs3 := by
  intro x y he
  have h0 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he 0)
  have h1 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he 1)
  have h2 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he 2)
  have h3 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he 3)
  simp [signs3, row, Fin.sum_univ_succ] at h0 h1 h2 h3
  have a : x 0 * x 1 = y 0 * y 1 := by linarith
  have b : x 0 * x 2 = y 0 * y 2 := by linarith
  have c : x 1 * x 2 = y 1 * y 2 := by linarith
  apply via_products
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact a | exact b | exact c |
      rw [mul_comm]; exact (by first | exact a.trans (mul_comm _ _) |
        exact b.trans (mul_comm _ _) | exact c.trans (mul_comm _ _))

def printed : Four :=
  ![row ![1,1,1,-1],row ![-1,1,1,1],row ![1,-1,1,1],
    row ![1,1,-1,-1],row ![1,-1,1,-1],row ![1,-1,-1,1]]
def x0 : V 4 := ![2,2,0,1]
def x1 : V 4 := ![1,1,0,-1]
def magnitudes : V 6 := ![3,1,1,3,1,1]

theorem witness : (∀ i, |printed i x0| = magnitudes i ∧ |printed i x1| = magnitudes i)
    ∧ ¬ Agree x0 x1 := by
  constructor
  · intro i
    fin_cases i <;> simp only [printed, x0, x1, magnitudes, row, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Finset.univ_eq_empty, Finset.sum_empty] <;> norm_num
  · intro h
    rcases h with h | h
    · have hh : 0 ≤ (1:ℝ) * -1 := h 3
      norm_num at hh
    · have hh : (2:ℝ) * 1 ≤ 0 := h 0
      norm_num at hh

theorem printed_fails : ¬ WPR printed :=
  fun h => witness.2 (h x0 x1 (fun i => (witness.1 i).1.trans (witness.1 i).2.symm))

def Minimum (n m : ℕ) : Prop :=
  (∃ F : Rows n m, WPR F) ∧ ∀ k, ∀ F : Rows n k, WPR F → m ≤ k

theorem small_minima : Minimum 1 0 ∧ Minimum 2 2 ∧ Minimum 3 4 ∧ Minimum 4 7 :=
  ⟨⟨⟨0, dim_one _⟩,fun _ _ _ => Nat.zero_le _⟩,
   ⟨⟨signs2,dim_two⟩,fun _ _ h => few (by decide) h⟩,
   ⟨⟨signs3,dim_three⟩,fun _ _ h => few (by decide) h⟩,
   ⟨⟨vandermonde 4 7, upper_all (n := 4) (by decide)⟩,fun _ _ h => four_lower h⟩⟩

end
end Weak
