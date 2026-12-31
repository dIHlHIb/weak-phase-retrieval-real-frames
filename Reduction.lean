import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases

/-! Weak retrieval for real linear measurements. All families are indexed. -/
namespace Weak
open Finset
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := V n →ₗ[ℝ] ℝ
abbrev Rows (n m : ℕ) := Fin m → Form n

variable {n m : ℕ}

def coord (a : Fin n) : Form n where
  toFun x := x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (v : V n) : Form n where
  toFun x := ∑ a, v a * x a
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_left_comm]

def Agree (x y : V n) : Prop :=
  (∀ a, 0 ≤ x a * y a) ∨ (∀ a, x a * y a ≤ 0)

def WPR (F : Rows n m) : Prop :=
  ∀ x y, (∀ i, |F i x| = |F i y|) → Agree x y

def Kill (F : Rows n m) (S : Finset (Fin m)) (x : V n) : Prop :=
  ∀ i ∈ S, F i x = 0

def Spark (F : Rows n m) : Prop :=
  ∀ S : Finset (Fin m), n ≤ S.card → ∀ x, Kill F S x → x = 0

theorem nz_coord {x : V n} (hx : x ≠ 0) : ∃ a, x a ≠ 0 := by
  by_contra! h
  exact hx (funext h)

/-- Elimination with a prescribed set of available coordinates. -/
theorem small_kernel (F : Rows n m) (S : Finset (Fin m)) (T : Finset (Fin n))
    (h : S.card < T.card) :
    ∃ x, x ≠ 0 ∧ Kill F S x ∧ ∀ a ∉ T, x a = 0 := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card from h)
    refine ⟨fun a => if a = i then 1 else 0, ?_, by simp [Kill], ?_⟩
    · intro he
      simpa using congrFun he i
    · intro a ha
      exact if_neg (show a ≠ i from fun e => ha (e.symm ▸ hi))
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at h
    obtain ⟨x, hx, hS, hT⟩ := ih T (by omega)
    by_cases hz : F i x = 0
    · exact ⟨x, hx, by simpa [Kill, hz] using hS, hT⟩
    obtain ⟨a, ha⟩ := nz_coord hx
    obtain ⟨y, hy, kS, kT⟩ := ih (T.erase a) (by
      rw [card_erase_of_mem (show a ∈ T from by by_contra ht; exact ha (hT a ht))]
      omega)
    refine ⟨F i x • y - F i y • x, ?_, ?_, ?_⟩
    · intro he
      have hh := congrFun he a
      simp [kT a (not_mem_erase _ _), ha] at hh
      apply hy
      funext b
      have hh' := congrFun he b
      simp [hh, hz] at hh'
      exact hh'
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [mul_comm]
      · simp [kS j hj, hS j hj]
    · intro b hb
      simp [hT b hb, kT b (by simp [hb])]

theorem normal (F : Rows n m) (S : Finset (Fin m)) (h : S.card < n) :
    ∃ x, x ≠ 0 ∧ Kill F S x := by
  obtain ⟨x, hx, hs, _⟩ := small_kernel F S univ (by simpa)
  exact ⟨x, hx, hs⟩

/-- For any normals, one absolute list dominates the other. -/
theorem comparable {F : Rows n m} (h : WPR F) {u v : V n}
    (e : ∀ i, F i u = 0 ∨ F i v = 0) :
    (∀ a, |u a| ≤ |v a|) ∨ (∀ a, |v a| ≤ |u a|) := by
  have hd : ∀ i, |F i (u + v)| = |F i (u - v)| := by
    intro i
    rcases e i with hi | hi <;> simp [hi]
  rcases h _ _ hd with H | H
  · right
    intro a
    have hh := H a
    simp only [Pi.add_apply, Pi.sub_apply] at hh
    exact sq_le_sq.mp (by linarith)
  · left
    intro a
    have hh := H a
    simp only [Pi.add_apply, Pi.sub_apply] at hh
    exact sq_le_sq.mp (by linarith)

def mass (x : V n) := ∑ a, |x a|

theorem mass_pos {x : V n} (hx : x ≠ 0) : 0 < mass x := by
  obtain ⟨i, hi⟩ := nz_coord hx
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ _, abs_pos.mpr hi⟩

theorem mass_scale (x : V n) {c : ℝ} (hc : 0 < c) : mass (c • x) = c * mass x := by
  simp [mass, abs_mul, abs_of_pos hc, mul_sum]

/-- No division by an entry. In particular a zero on either side is a joint zero. -/
theorem match_normal {F : Rows n m} (h : WPR F) {u v : V n}
    (hu : u ≠ 0) (hv : v ≠ 0) (e : ∀ i, F i u = 0 ∨ F i v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, |u a| = |(c • v) a| := by
  let c := mass u / mass v
  have hc := div_pos (mass_pos hu) (mass_pos hv)
  have eq : mass u = mass (c • v) := by
    rw [mass_scale v hc, div_mul_cancel₀ _ (mass_pos hv).ne']
  refine ⟨c, hc, ?_⟩
  have H := comparable h (u := u) (v := c • v) (fun i =>
    (e i).imp_right (fun hi => by simp [hi]))
  rcases H with H | H
  · exact fun a => (sum_eq_sum_iff_of_le (fun b _ => H b)).mp eq a (mem_univ _)
  · exact fun a => ((sum_eq_sum_iff_of_le (fun b _ => H b)).mp eq.symm a (mem_univ _)).symm

theorem reduction (F : Rows n m) :
    WPR F ↔ ∀ u v : V n, u ≠ 0 → v ≠ 0 → (∀ i, F i u = 0 ∨ F i v = 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ a, |u a| = |(c • v) a| := by
  refine ⟨fun h _ _ hu hv => match_normal h hu hv, ?_⟩
  intro h x y e
  by_cases hu : x + y = 0
  · right
    intro a
    have ha : x a + y a = 0 := congrFun hu a
    rw [show y a = -x a by linarith]
    rw [mul_neg]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  by_cases hv : x - y = 0
  · left
    rw [sub_eq_zero.mp hv]
    exact fun _ => mul_self_nonneg _
  obtain ⟨c, hc, hs⟩ := h _ _ hu hv (fun i => by
    rcases abs_eq_abs.mp (e i) with he | he <;> simp [he])
  have id (a : Fin n) : 4 * (x a * y a) = (c^2 - 1) * (x a - y a)^2 := by
    have hh := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (hs a)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hh
    linarith
  rcases le_total 0 (c^2 - 1) with hp | hp
  · left
    intro a
    linarith [id a, mul_nonneg hp (sq_nonneg (x a - y a))]
  · right
    intro a
    linarith [id a, mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg (x a - y a))]

theorem no_wide_side {F : Rows n m} (h : WPR F) {S : Finset (Fin m)}
    (hc : Sᶜ.card + 1 < n) {x : V n} (hx : x ≠ 0) (hs : Kill F S x) : False := by
  obtain ⟨a, ha⟩ := nz_coord hx
  obtain ⟨y, hy, ht, hz⟩ := small_kernel F Sᶜ (univ.erase a) (by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega)
  obtain ⟨c, _, hxy⟩ := match_normal h hx hy (fun i =>
    if hi : i ∈ S then .inl (hs i hi) else .inr (ht i (mem_compl.mpr hi)))
  exact ha (by simpa [hz a (not_mem_erase _ _)] using hxy a)

theorem few {F : Rows n m} (hn : 2 ≤ n) (h : WPR F) : 2*n-2 ≤ m := by
  by_contra! hlt
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (show min m (n-1) ≤ (univ : Finset (Fin m)).card by simp)
  obtain ⟨x, hx, hS⟩ := normal F S (by omega)
  exact no_wide_side h (S := S) (by rw [card_compl, Fintype.card_fin]; omega) hx hS

theorem spark {F : Rows n m} (hn : 2 ≤ n) (hm : m = 2*n-2) (h : WPR F) :
    Spark F := by
  intro S hc x hs
  by_contra hx
  exact no_wide_side h (S := S) (by rw [card_compl, Fintype.card_fin]; omega) hx hs

theorem interpolate {F : Rows n m} (hs : Spark F) {S : Finset (Fin m)}
    (hc : S.card = n) (y : Fin m → ℝ) : ∃ x, ∀ i ∈ S, F i x = y i := by
  have ex : ∀ i : Fin m, ∃ x, ∀ j ∈ S, F j x = if j = i then y i else 0 := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨x, hx, he⟩ := normal F (S.erase i) (by
        rw [card_erase_of_mem hi, hc]
        have := card_pos.mpr (show S.Nonempty from ⟨_,hi⟩)
        omega)
      have hn : F i x ≠ 0 := by
        intro hh
        apply hx
        apply hs S hc.ge x
        intro j hj
        by_cases hji : j = i
        · exact hji.symm ▸ hh
        exact he j (mem_erase.mpr ⟨hji, hj⟩)
      refine ⟨(y i / F i x) • x, ?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [div_mul_cancel₀ _ hn]
      · simp [hji, he j (mem_erase.mpr ⟨hji, hj⟩)]
    · exact ⟨0, fun j hj => by simp [show j ≠ i from fun e => hi (e ▸ hj)]⟩
  choose v hv using ex
  refine ⟨∑ i ∈ S, v i, ?_⟩
  intro j hj
  rw [map_sum, sum_eq_single_of_mem j hj]
  · simpa using hv j j hj
  · intro b _ hb
    simpa [Ne.symm hb] using hv b j hj

theorem interpolate_le {F : Rows n m} (hs : Spark F) (hm : n ≤ m)
    {S : Finset (Fin m)} (hc : S.card ≤ n) (y : Fin m → ℝ) :
    ∃ x, ∀ i ∈ S, F i x = y i := by
  obtain ⟨U, hU, _, hu⟩ := exists_subsuperset_card_eq (subset_univ S) hc (by simpa)
  obtain ⟨x, hx⟩ := interpolate hs hu y
  exact ⟨x, fun i hi => hx i (hU hi)⟩

end
end Weak
