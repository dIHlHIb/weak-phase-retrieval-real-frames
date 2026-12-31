import Reduction

/-! A coordinate plane contains no nonzero combination of at most n−2 rows. -/
namespace Weak
open Finset
noncomputable section
variable {n m : ℕ} {F : Rows n m}

def Covered (F : Rows n m) (S : Finset (Fin m)) (L : Form n) : Prop :=
  ∀ x, Kill F S x → L x = 0

theorem separate (hs : Spark F) (hm : n ≤ m) {S T : Finset (Fin m)}
    {L : Form n} (hL : L ≠ 0) (hS : Covered F S L) (hT : Covered F T L)
    (hd : Disjoint S T) : n < S.card + T.card := by
  by_contra! hc
  apply hL
  apply LinearMap.ext
  intro x
  obtain ⟨z, hz⟩ := interpolate_le hs hm ((card_union_le S T).trans hc)
    (fun i => if i ∈ S then F i x else 0)
  have h1 : L (x - z) = 0 := by
    apply hS
    intro i hi
    simp [hz i (mem_union_left _ hi), hi]
  have h2 : L z = 0 := by
    apply hT
    intro i hi
    simpa [show i ∉ S from fun h => disjoint_left.mp hd h hi] using
      hz i (mem_union_right _ hi)
  simpa [h2] using h1

theorem dual_cover (hs : Spark F) {B : Finset (Fin m)} (hc : B.card = n)
    (v : Fin m → V n) (hv : ∀ i, ∀ j ∈ B, F j (v i) = if j = i then (1:ℝ) else 0)
    (L : Form n) : Covered F (B.filter (fun i => L (v i) ≠ 0)) L := by
  intro x hx
  have eq : x = ∑ i ∈ B, F i x • v i := by
    apply sub_eq_zero.mp
    apply hs B hc.ge
    intro j hj
    rw [map_sub, map_sum, sum_eq_single_of_mem j hj]
    · simp [hv j j hj]
    · intro i _ hij
      simp [hv i j hj, Ne.symm hij]
  rw [eq, map_sum]
  apply sum_eq_zero
  intro i hi
  by_cases hn : L (v i) = 0
  · simp [hn]
  · simp [hx i (mem_filter.mpr ⟨hi, hn⟩)]

def two (a b : Fin n) (p q : ℝ) : Form n := p • coord a + q • coord b

@[simp] theorem two_apply (a b : Fin n) (p q : ℝ) (x : V n) :
    two a b p q x = p * x a + q * x b := rfl

theorem two_ne {a b : Fin n} (hab : a ≠ b) {p q : ℝ} (hp : p ≠ 0 ∨ q ≠ 0) :
    two a b p q ≠ 0 := by
  intro e
  rcases hp with hp | hq
  · apply hp
    simpa [hab.symm] using DFunLike.congr_fun e (fun i => if i = a then 1 else 0)
  · apply hq
    simpa [hab] using DFunLike.congr_fun e (fun i => if i = b then 1 else 0)

/-- When the signs on the two coordinates are equal, use L. Otherwise
    use the reflection of L. This also handles either coefficient being zero. -/
theorem alternate {u v : V n} {a b : Fin n} {p q c : ℝ}
    (hc : 0 < c) (he : ∀ i, |u i| = |(c • v) i|) (hu : two a b p q u = 0) :
    two a b p q v = 0 ∨ two a b p (-q) v = 0 := by
  rw [two_apply] at hu
  have hh : |p * (c * v a)| = |q * (c * v b)| := by
    change |p * (c • v) a| = |q * (c • v) b|
    rw [abs_mul, abs_mul q, ← he a, ← he b, ← abs_mul, ← abs_mul]
    exact abs_eq_abs.mpr (.inr (eq_neg_of_add_eq_zero_left hu))
  rcases abs_eq_abs.mp hh with h | h
  · right
    apply (mul_eq_zero.mp (show c * two a b p (-q) v = 0 by rw [two_apply]; linarith)).resolve_left hc.ne'
  · left
    apply (mul_eq_zero.mp (show c * two a b p q v = 0 by rw [two_apply]; linarith)).resolve_left hc.ne'

theorem no_short (hn : 2 ≤ n) (hm : m = 2*n-2) (h : WPR F)
    {a b : Fin n} (hab : a ≠ b) {S : Finset (Fin m)} (hc : S.card ≤ n-2)
    {p q : ℝ} (hp : p ≠ 0 ∨ q ≠ 0) (hS : Covered F S (two a b p q)) : False := by
  have hs := spark hn hm h
  generalize he : S.card = k
  induction k using Nat.strong_induction_on generalizing S q with
  | h k ih =>
    obtain ⟨U, hU, _, hu⟩ := exists_subsuperset_card_eq (subset_univ S) hc
      (by rw [card_univ, Fintype.card_fin]; omega)
    let B := Uᶜ
    have hb : B.card = n := by
      unfold B
      rw [card_compl, Fintype.card_fin]
      omega
    have ex (i : Fin m) := interpolate hs hb (fun j => if j = i then (1:ℝ) else 0)
    choose v hv using ex
    let T := B.filter (fun i => two a b p q (v i) ≠ 0)
    let R := B.filter (fun i => two a b p (-q) (v i) ≠ 0)
    have ht := dual_cover hs hb v hv (two a b p q)
    have ht' : n < S.card + T.card := separate hs (by omega) (two_ne hab hp) hS ht
      (disjoint_left.mpr fun i hi hj => mem_compl.mp (mem_filter.mp hj).1 (hU hi))
    have hr : R ⊆ B \ T := by
      intro i hi
      obtain ⟨hiB, hiR⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨hiB, ?_⟩
      intro hiT
      have hvn : v i ≠ 0 := by
        intro hz
        have ee := hv i i hiB
        simp [hz] at ee
      obtain ⟨u, hur, hkill⟩ := normal F (insert i U) (by
        rw [card_insert_of_not_mem (mem_compl.mp hiB)]
        omega)
      obtain ⟨c, hc', hnormal⟩ := match_normal h hur hvn (fun j => by
        by_cases hj : j ∈ insert i U
        · exact .inl (hkill j hj)
        · simp only [mem_insert, not_or] at hj
          exact .inr (by simpa [hj.1] using hv i j (mem_compl.mpr hj.2)))
      have hz := hS u (fun j hj => hkill j (mem_insert_of_mem (hU hj)))
      exact hiR ((alternate hc' hnormal hz).resolve_left (mem_filter.mp hiT).2)
    have hs' := card_le_card hr
    have htB : T ⊆ B := filter_subset _ _
    have htB' := card_sdiff_add_card_eq_card htB
    have hl : R.card < k := by omega
    exact ih R.card hl (S := R) (by omega) (q := -q) (by simpa using hp)
      (dual_cover hs hb v hv (two a b p (-q))) rfl

end
end Weak
