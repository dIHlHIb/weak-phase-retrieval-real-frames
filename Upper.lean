import Reduction
/-! Vandermonde construction via synthetic division. -/
namespace Weak
open Finset
noncomputable section
variable {n m : ℕ}

def eval : (n : ℕ) → V n → ℝ → ℝ
  | 0, _, _ => 0
  | k+1, x, t => x 0 + t * eval k (Fin.tail x) t

def quotient : (n : ℕ) → V n → ℝ → V n
  | 0, _, _ => 0
  | k+1, x, a => Fin.cons (α := fun _ => ℝ) (eval (k+1) x a) (quotient k (Fin.tail x) a)

theorem division (x : V n) (a t : ℝ) :
    (t-a)*eval n (quotient n x a) t = t*eval n x t - a*eval n x a := by
  induction n with
  | zero => simp [eval]
  | succ k ih =>
    have he : Fin.tail (quotient (k+1) x a) = quotient k (Fin.tail x) a := by
      funext i; simp [Fin.tail,quotient]
    rw [eval, he]
    have h0 : quotient (k+1) x a 0 = eval (k+1) x a := by simp [quotient]
    rw [h0, eval, eval]
    have hh := congrArg (fun z : ℝ => t*z) (ih (Fin.tail x))
    dsimp only at hh
    linarith

theorem zeros_head_tail {x : V (n+1)} {a : ℝ} (h : eval (n+1) x a = 0)
    (ht : Fin.tail x = 0) : x = 0 := by
  have ez (k : ℕ) : eval k 0 a = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [eval, show Fin.tail (0 : V (k+1)) = (0 : V k) from rfl, ih]
      simp
  rw [eval, ht, ez, mul_zero, add_zero] at h
  funext i
  exact Fin.cases (motive := fun j => x j = 0) h (fun j => congrFun ht j) i

theorem quotient_zero {x : V n} {a : ℝ} (h : quotient n x a = 0) : x = 0 := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    apply zeros_head_tail (a := a)
    · simpa [quotient] using congrFun h 0
    · apply ih
      funext i
      simpa [quotient] using congrFun h i.succ

theorem many_roots (nodes : Fin m → ℝ) (inj : Function.Injective nodes)
    (S : Finset (Fin m)) (hs : n ≤ S.card) (x : V n)
    (h : ∀ i ∈ S, eval n x (nodes i) = 0) : x = 0 := by
  induction n generalizing S with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    apply zeros_head_tail (h i hi)
    apply quotient_zero (a := nodes i)
    apply ih (S.erase i) (by rw [card_erase_of_mem hi]; omega)
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have ht := h i hi
    have hu := h j hj'
    rw [eval] at ht hu
    apply (mul_eq_zero.mp (show (nodes j - nodes i) *
      eval k (quotient k (Fin.tail x) (nodes i)) (nodes j) = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr (inj.ne hne))
    rw [division]; linarith

def evaluation (n : ℕ) (t : ℝ) : Form n where
  toFun x := eval n x t
  map_add' x y := by
    induction n with
    | zero => simp [eval]
    | succ k ih =>
      rw [eval, eval, eval, show Fin.tail (x+y) = Fin.tail x + Fin.tail y from rfl, ih]
      simp only [Pi.add_apply]
      ring
  map_smul' c x := by
    change eval n (c • x) t = c * eval n x t
    induction n with
    | zero => simp [eval]
    | succ k ih =>
      rw [eval, eval, show Fin.tail (c • x) = c • Fin.tail x from rfl, ih]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

def vandermonde (n m : ℕ) : Rows n m := fun i => evaluation n i.val

theorem vander_spark (n m : ℕ) : Spark (vandermonde n m) := by
  intro S hs x hx
  exact many_roots (fun i : Fin m => (i.val : ℝ))
    (fun _ _ h => Fin.val_injective (Nat.cast_injective h)) S hs x hx

theorem spark_wpr {F : Rows n m} (hn : 0 < n) (hm : 2*n-1 ≤ m) (hs : Spark F) :
    WPR F := by
  intro x y h
  let S := univ.filter (fun i => F i (x-y) = 0)
  by_cases hc : n ≤ S.card
  · have he := hs S hc (x-y) (fun _ hi => (mem_filter.mp hi).2)
    rw [sub_eq_zero.mp he]
    exact .inl fun _ => mul_self_nonneg _
  have ht : Kill F Sᶜ (x+y) := by
    intro i hi
    have hz : F i x ≠ F i y := by
      intro he
      exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,by simp [he]⟩)
    simp [(abs_eq_abs.mp (h i)).resolve_left hz]
  have he := hs Sᶜ (by rw [card_compl, Fintype.card_fin]; omega) (x+y) ht
  rw [eq_neg_of_add_eq_zero_left he]
  right
  intro i
  rw [Pi.neg_apply, neg_mul]
  exact neg_nonpos.mpr (mul_self_nonneg _)

theorem upper_all (hn : 0 < n) : WPR (vandermonde n (2*n-1)) :=
  spark_wpr hn le_rfl (vander_spark _ _)
end
end Weak
