import Moves
namespace Weak
open Finset
noncomputable section

variable {F : Four} {d : Signs} {A B C P Q R T : Set6}

def Balanced (d : Signs) := ∃ a b, a ≠ b ∧ ∀ i, d i = true ↔ i = a ∨ i = b

def unit4 (a : Fin 4) : V 4 := fun i => if i = a then 1 else 0

theorem no_single_row (h : WPR F) (hd : Balanced d)
    (hp : P.card = 1) (hq : Q.Nonempty) (dis : Disjoint P Q)
    (ht : Moves F d P Q) : False := by
  obtain ⟨i, rfl⟩ := card_eq_one.mp hp
  obtain ⟨j, hj⟩ := hq
  have hji : j ≠ i := fun e => disjoint_left.mp dis (mem_singleton.mpr e) hj
  obtain ⟨a,b,hab,hmask⟩ := hd
  have exp (x : V 4) :
      x - flip d x = (2*x a) • unit4 a + (2*x b) • unit4 b := by
    funext k
    by_cases hka : k = a
    · subst k
      simp [flip, unit4, hmask, hab]; ring
    by_cases hkb : k = b
    · subst k
      simp [flip, unit4, hmask, hab.symm]; ring
    simp [flip, unit4, hmask, hka, hkb]
  let p := 2 * F j (unit4 a)
  let q := 2 * F j (unit4 b)
  have eq (x : V 4) : two a b p q x = F j x - F j (flip d x) := by
    rw [← map_sub, exp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, two_apply, p, q]
    ring
  have hc : Covered F {i,j} (two a b p q) := by
    intro x hx
    have hx' : Kill F {i} x := by simpa [Kill] using hx i (by simp)
    rw [eq, hx j (by simp), ht _ hx' j hj, sub_zero]
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    obtain ⟨x, hx⟩ := interpolate_le (spark (by decide) rfl h) (by decide)
      (S := {i,j}) (by simp [hji.symm]) (fun k => if k = i then 0 else 1)
    have hx' : Kill F {i} x := by simpa [Kill] using hx i (by simp)
    have he := eq x
    rw [hx j (by simp), if_neg hji, ht _ hx' j hj] at he
    by_contra! hz
    simp [hz.1, hz.2] at he
  exact no_short (by decide) rfl h hab (by simp [hji.symm]) hpq hc

theorem diff_pairs (ha : A.card = 3) (hp : P.card = 2) (hr : R.card = 2)
    (hs : P ⊆ A) (ht : R ⊆ A) :
    (P ∩ R).Nonempty ∧ (P ≠ R → (P ∩ R).card = 1) := by
  have hc := card_union_add_card_inter P R
  have he := card_le_card (union_subset hs ht)
  have he' := card_le_card (show P ∩ R ⊆ P from inter_subset_left)
  refine ⟨card_pos.mp (by omega), fun hpr => ?_⟩
  have hn : (P ∩ R).card ≠ 2 := fun eq => hpr
    ((eq_of_subset_of_card_le inter_subset_left (hp.le.trans eq.ge)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hr.le.trans eq.ge)))
  omega

theorem meet_bound (h : WPR F) (hd : Balanced d) (ha : A.card = 3)
    (hb : B.card = 3) (hc : C.card = 3)
    (fa : Fits F d A) (fb : Fits F d B) (fc : Fits F d C)
    (hab : Adj A B) (hac : Adj A C) (hne : A ∩ B ≠ A ∩ C) : False := by
  have hs := spark (by decide) rfl h
  have hp := (diff_pairs ha hab hac inter_subset_left inter_subset_left).2 hne
  have hq := (diff_pairs (compl3 ha) (adj_data ha hb hab).2 (adj_data ha hc hac).2
    inter_subset_left inter_subset_left).1
  have he := (move_adj hs ha hb fa fb hab).meet (move_adj hs ha hc fa fc hac) hs
    ((card_le_card (show (A ∩ B) ∪ (A ∩ C) ⊆ A from
      union_subset inter_subset_left inter_subset_left)).trans (by omega))
  exact no_single_row h hd hp hq (disjoint_left.mpr fun _ h1 h2 =>
    mem_compl.mp (mem_inter.mp (mem_inter.mp h2).1).1 (mem_inter.mp (mem_inter.mp h1).1).1) he

theorem triple_bound (h : WPR F) (hd : Balanced d) (ha : A.card = 3)
    (hb : B.card = 3) (hc : C.card = 3)
    (fa : Fits F d A) (fb : Fits F d B) (fc : Fits F d C)
    (hab : Adj A B) (hac : Adj A C) (hne : B ≠ C) : False := by
  by_cases e : A ∩ B = A ∩ C
  · apply meet_bound h hd (compl3 ha) (compl3 hb) (compl3 hc) fa.rev fb.rev fc.rev
      (adj_data ha hb hab).2 (adj_data ha hc hac).2
    intro e'
    apply hne
    ext i
    have he : i ∈ A ∩ B ↔ i ∈ A ∩ C := by rw [e]
    have he' : i ∈ Aᶜ ∩ Bᶜ ↔ i ∈ Aᶜ ∩ Cᶜ := by rw [e']
    by_cases hi : i ∈ A
    · simpa [hi] using he
    · apply not_iff_not.mp; simpa [hi] using he'
  exact meet_bound h hd ha hb hc fa fb fc hab hac e

/-- One representative per complementary pair. -/
def parts : Finset Set6 := (univ.powersetCard 3).filter (fun A => (0 : Fin 6) ∈ A)

theorem part (ha : A ∈ parts) : A.card = 3 ∧ (0 : Fin 6) ∈ A :=
  ⟨(mem_powersetCard.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2⟩

theorem part_ne (ha : A ∈ parts) (hb : B ∈ parts) : A ≠ Bᶜ := by
  intro e
  exact mem_compl.mp (show (0 : Fin 6) ∈ Bᶜ from e ▸ (part ha).2) (part hb).2

theorem pair_max (h : WPR F) (hd : Balanced d)
    (fam : Finset Set6) (hf : ∀ A ∈ fam, A ∈ parts ∧ Fits F d A) :
    fam.card ≤ 2 := by
  by_contra! hl
  obtain ⟨A, a, B, b, C, c, h1, h2, h3⟩ := two_lt_card.mp hl
  obtain ⟨ma, fa⟩ := hf A a
  obtain ⟨mb, fb⟩ := hf B b
  obtain ⟨mc, fc⟩ := hf C c
  have ha := (part ma).1
  have hb := (part mb).1
  have hc := (part mc).1
  rcases orient ha hb h1 (part_ne ma mb) with hab | hab <;>
    rcases orient ha hc h2 (part_ne ma mc) with hac | hac
  · exact triple_bound h hd ha hb hc fa fb fc hab hac h3
  · exact triple_bound h hd ha hb (compl3 hc) fa fb fc.rev hab hac (part_ne mb mc)
  · exact triple_bound h hd ha (compl3 hb) hc fa fb.rev fc hab hac (part_ne mc mb).symm
  · exact triple_bound h hd ha (compl3 hb) (compl3 hc) fa fb.rev fc.rev hab hac
      (fun he => h3 (by simpa using congrArg (fun s : Set6 => sᶜ) he))

theorem one_max (h : WPR F) (i : Fin 4)
    (hd : ∀ x : V 4, x i = 0 → flip d x = x ∨ flip d x = -x)
    (fam : Finset Set6) (hf : ∀ A ∈ fam, A ∈ parts ∧ Fits F d A) :
    fam.card ≤ 1 := by
  by_contra! hl
  obtain ⟨A, a, B, b, h1⟩ := one_lt_card.mp hl
  obtain ⟨ma, fa⟩ := hf A a
  obtain ⟨mb, fb⟩ := hf B b
  have ha := (part ma).1
  have hb := (part mb).1
  have hs := spark (by decide) rfl h
  rcases orient ha hb h1 (part_ne ma mb) with hab | hab
  · exact single_bound hs ha hb fa fb hab i hd
  · exact single_bound hs ha (compl3 hb) fa fb.rev hab i hd
end
end Weak
