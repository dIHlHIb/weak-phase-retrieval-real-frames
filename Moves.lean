import Planes
/-! Intersections of two constraints on kernels. -/
namespace Weak
open Finset
noncomputable section
abbrev Set6 := Finset (Fin 6)
abbrev Four := Rows 4 6
abbrev Signs := Fin 4 → Bool
variable {F : Four}

def flip (d : Signs) (x : V 4) : V 4 := fun i => if d i then -x i else x i

@[simp] theorem flip_flip (d : Signs) (x : V 4) : flip d (flip d x) = x := by
  funext i
  unfold flip
  split <;> simp

theorem flip_add (d : Signs) (x y : V 4) :
    flip d (x + y) = flip d x + flip d y := by
  funext i
  simp only [flip, Pi.add_apply]
  split <;> ring

theorem flip_smul (d : Signs) (c : ℝ) (x : V 4) :
    flip d (c • x) = c • flip d x := by
  funext i
  simp only [flip, Pi.smul_apply, smul_eq_mul]
  split <;> ring

def Moves (F : Four) (d : Signs) (A B : Set6) : Prop :=
  ∀ x, Kill F A x → Kill F B (flip d x)

def Fits (F : Four) (d : Signs) (A : Set6) : Prop :=
  ∃ u, u ≠ 0 ∧ Kill F A u ∧ Kill F Aᶜ (flip d u)

variable {d : Signs} {A B C P Q : Set6}

theorem compl3 (ha : A.card = 3) : Aᶜ.card = 3 := by
  rw [card_compl, Fintype.card_fin, ha]

theorem flip_nz (d : Signs) {u : V 4} (hu : u ≠ 0) : flip d u ≠ 0 := by
  intro hz
  apply hu
  rw [← flip_flip d u, hz]
  funext i
  simp [flip]

theorem Fits.rev (h : Fits F d A) : Fits F d Aᶜ := by
  obtain ⟨u, hu, ha, hb⟩ := h
  exact ⟨_, flip_nz d hu, hb, by simpa⟩

theorem outside (hs : Spark F) (ha : A.card = 3)
    {u : V 4} (hu : u ≠ 0) (hz : Kill F A u) {i} (hi : i ∉ A) : F i u ≠ 0 := by
  intro he
  exact hu (hs (insert i A) (by rw [card_insert_of_not_mem hi, ha]) u
    (by simpa [Kill, he] using hz))

theorem normal_line (hs : Spark F) (ha : A.card = 3)
    {u : V 4} (hu : u ≠ 0) (hz : Kill F A u) {x} (hx : Kill F A x) :
    ∃ c : ℝ, x = c • u := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < Aᶜ.card by rw [compl3 ha]; decide)
  have hi' := mem_compl.mp hi
  have hn := outside hs ha hu hz hi'
  refine ⟨F i x / F i u, sub_eq_zero.mp ?_⟩
  apply hs (insert i A) (by rw [card_insert_of_not_mem hi', ha])
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · simp [div_mul_cancel₀ _ hn]
  · simp [hx _ hj, hz _ hj]

theorem Fits.moves (h : Fits F d A) (hs : Spark F) (ha : A.card = 3) :
    Moves F d A Aᶜ := by
  obtain ⟨u, hu, ha', hb⟩ := h
  intro x hx
  obtain ⟨c, rfl⟩ := normal_line hs ha hu ha' hx
  intro j hj
  simp [flip_smul, hb j hj]

theorem Moves.meet (hp : Moves F d A P) (hq : Moves F d B Q) (hs : Spark F)
    (hc : (A ∪ B).card ≤ 4) : Moves F d (A ∩ B) (P ∩ Q) := by
  intro x hx
  obtain ⟨z, hz⟩ := interpolate_le hs (by decide) hc (fun i => if i ∈ A then 0 else F i x)
  have h1 : Kill F A z := fun i hi => by simpa [hi] using hz i (mem_union_left _ hi)
  have h2 : Kill F B (x - z) := by
    intro i hi
    rw [map_sub, hz i (mem_union_right _ hi)]
    split
    next h => simp [hx i (mem_inter.mpr ⟨h,hi⟩)]
    next => simp
  intro j hj
  rw [← sub_add_cancel x z, flip_add, map_add, hq _ h2 j (mem_inter.mp hj).2,
    hp _ h1 j (mem_inter.mp hj).1, zero_add]

def Adj (A B : Set6) := (A ∩ B).card = 2

theorem orient (ha : A.card = 3) (hb : B.card = 3) (hne : A ≠ B) (hnc : A ≠ Bᶜ) :
    Adj A B ∨ Adj A Bᶜ := by
  have eq : A ∩ Bᶜ = A \ B := by ext; simp
  have h1 : (A ∩ B).card < 3 := by
    by_contra! he
    exact hne ((eq_of_subset_of_card_le inter_subset_left (ha.le.trans he)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hb.le.trans he)))
  have h2 : (A ∩ Bᶜ).card < 3 := by
    by_contra! he
    exact hnc ((eq_of_subset_of_card_le inter_subset_left (ha.le.trans he)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right ((compl3 hb).le.trans he)))
  have hd := card_sdiff_add_card_inter A B
  unfold Adj
  rw [eq] at h2 ⊢
  omega

theorem adj_data (ha : A.card = 3) (hb : B.card = 3) (hab : Adj A B) :
    (A ∪ B).card = 4 ∧ (Aᶜ ∩ Bᶜ).card = 2 := by
  have hu := card_union_add_card_inter A B
  unfold Adj at hab
  rw [← compl_union, card_compl, Fintype.card_fin]
  omega

theorem move_adj (hs : Spark F) (ha : A.card = 3) (hb : B.card = 3)
    (fa : Fits F d A) (fb : Fits F d B) (hab : Adj A B) :
    Moves F d (A ∩ B) (Aᶜ ∩ Bᶜ) :=
  (fa.moves hs ha).meet (fb.moves hs hb) hs (adj_data ha hb hab).1.le

theorem single_bound (hs : Spark F) (ha : A.card = 3) (hb : B.card = 3)
    (fa : Fits F d A) (fb : Fits F d B) (hab : Adj A B)
    (i : Fin 4) (hd : ∀ x : V 4, x i = 0 → flip d x = x ∨ flip d x = -x) : False := by
  obtain ⟨x, hx, hxA, hz⟩ := small_kernel F (A ∩ B) (univ.erase i)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, show (A ∩ B).card = 2 from hab]; decide)
  have hk := move_adj hs ha hb fa fb hab _ hxA
  have hk' : Kill F (Aᶜ ∩ Bᶜ) x := by
    intro j hj
    rcases hd x (hz i (not_mem_erase _ _)) with he | he <;> simpa [he] using hk j hj
  have hdj : Disjoint (A ∩ B) (Aᶜ ∩ Bᶜ) :=
    disjoint_left.mpr fun _ h k => mem_compl.mp (mem_inter.mp k).1 (mem_inter.mp h).1
  apply hx
  apply hs ((A ∩ B) ∪ (Aᶜ ∩ Bᶜ)) (by
    rw [card_union_of_disjoint hdj, (adj_data ha hb hab).2, show (A ∩ B).card = 2 from hab])
  intro j hj
  exact (mem_union.mp hj).elim (hxA j) (hk' j)
end
end Weak
