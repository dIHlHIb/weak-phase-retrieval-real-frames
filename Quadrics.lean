import Signs

/-! Symmetric forms on the dual. Four scalar tests suffice on the space of
quadrics through six full-spark rows. -/
namespace Weak
open Finset
noncomputable section
variable {F : Four}

abbrev Quad := Form 4 → V 4
def Sym (q : Quad) := ∀ L M : Form 4, L (q M) = M (q L)
def Through (F : Four) (q : Quad) := ∀ i, F i (q (F i)) = 0

def tests : Fin 4 → Fin 6 × Fin 6 := ![(1,0), (2,0), (3,0), (2,1)]

theorem four_tests (hs : Spark F) {q : Quad} (hq : Sym q) (ht : Through F q)
    (he : ∀ k, F (tests k).1 (q (F (tests k).2)) = 0) (L : Form 4) : q L = 0 := by
  have h10 : F 1 (q (F 0)) = 0 := he 0
  have h20 : F 2 (q (F 0)) = 0 := he 1
  have h30 : F 3 (q (F 0)) = 0 := he 2
  have h21 : F 2 (q (F 1)) = 0 := he 3
  have h0 : q (F 0) = 0 := by
    apply hs {0,1,2,3} (by decide)
    simp [Kill, ht 0, h10, h20, h30]
  let A : Set6 := {0,1,2}
  have ha : A.card = 3 := by decide
  obtain ⟨t,tn,tA⟩ := normal F A (by omega)
  have prop (i) (hi : i ∈ A) : ∃ c : ℝ, q (F i) = c • t := by
    apply normal_line hs ha tn tA
    simp [A] at hi
    rcases hi with rfl | rfl | rfl
    · simp [h0, Kill]
    · simp [Kill, A, hq (F 0) (F 1), h0, ht 1, h21]
    · simp [Kill, A, hq (F 0) (F 2), h0, ht 2, hq (F 1) (F 2), h21]
  have iso (G : Form 4) (hg : G t = 0) : G (q G) = 0 := by
    have hk : Kill F A (q G) := by
      intro i hi
      obtain ⟨c,hc⟩ := prop i hi
      simp [hq (F i) G, hc, hg]
    obtain ⟨c,hc⟩ := normal_line hs ha tn tA hk
    simp [hc,hg]
  have t3 := outside hs ha tn tA (i := 3) (by decide)
  have vanish (j) (hj : j ∉ A) : F j (q (F 3)) = 0 := by
    let G := F 3 t • F j - F j t • F 3
    have g := iso G (by simp [G, mul_comm])
    change F 3 t * F j (q G) - F j t * F 3 (q G) = 0 at g
    rw [hq (F j) G, hq (F 3) G] at g
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ht j, ht 3, hq (F 3) (F j)] at g
    have e : F 3 t * F j t * F j (q (F 3)) = 0 := by linarith
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero t3 (outside hs ha tn tA hj))
  have h3 : q (F 3) = 0 := by
    apply hs {0,3,4,5} (by decide)
    simp [Kill, ht 3, hq (F 0) (F 3), h0,
      vanish 4 (by decide), vanish 5 (by decide)]
  have hA (i) (hi : i ∈ A) : q (F i) = 0 := by
    obtain ⟨c,hc⟩ := prop i hi
    have e : F 3 (q (F i)) = 0 := by simp [hq (F 3) (F i), h3]
    rw [hc, map_smul, smul_eq_mul] at e
    simp [hc, (mul_eq_zero.mp e).resolve_right t3]
  apply hs (insert 3 A) (by decide)
  intro i hi
  rw [hq]
  rcases mem_insert.mp hi with rfl | hi
  · simp [h3]
  · simp [hA i hi]

def combo (q : Fin 5 → Quad) (c : V 5) (L : Form 4) : V 4 := ∑ i, c i • q i L

theorem combo_eval (q : Fin 5 → Quad) (c : V 5) (L M : Form 4) :
    M (combo q c L) = ∑ i, c i * M (q i L) := by simp [combo, map_sum]

theorem dependence (hs : Spark F) (q : Fin 5 → Quad) (hq : ∀ i, Sym (q i))
    (ht : ∀ i, Through F (q i)) : ∃ c : V 5, c ≠ 0 ∧
    ∀ L M : Form 4, ∑ i, c i * M (q i L) = 0 := by
  let H : Rows 5 4 := fun k => row (fun i => F (tests k).1 (q i (F (tests k).2)))
  obtain ⟨c,hc,hk⟩ := normal H univ (by decide)
  have sy : Sym (combo q c) := by
    intro L M
    rw [combo_eval, combo_eval]
    exact sum_congr rfl fun i _ => by rw [hq i]
  have th : Through F (combo q c) := by
    intro i
    rw [combo_eval]
    exact sum_eq_zero fun j _ => by rw [ht j i, mul_zero]
  have he : ∀ k, F (tests k).1 (combo q c (F (tests k).2)) = 0 := by
    intro k
    rw [combo_eval]
    simpa [H, row, mul_comm] using hk k (mem_univ k)
  refine ⟨c,hc,fun L M => ?_⟩
  rw [← combo_eval, four_tests hs sy th he, map_zero]

def prodQ (u v : V 4) : Quad := fun L => L u • v + L v • u
theorem prod_sym (u v : V 4) : Sym (prodQ u v) := by
  intro L M
  simp only [prodQ, map_add, map_smul, smul_eq_mul]
  ring

theorem prod_through {u v : V 4} {A : Set6} (hA : Kill F A u) (hB : Kill F Aᶜ v) :
    Through F (prodQ u v) := by
  intro i
  by_cases hi : i ∈ A
  · simp [prodQ, hA _ hi]
  · simp [prodQ, hB _ (mem_compl.mpr hi)]

/-- Two different partitions are separated by a pair of measurement rows. -/
theorem separate_product {A B : Set6} (hs : Spark F) (ma : A ∈ parts)
    (mb : B ∈ parts) (hne : A ≠ B) {u v w z : V 4}
    (ha : Kill F A u)
    (hw : w ≠ 0) (hz : z ≠ 0) (hb : Kill F B w) (hb' : Kill F Bᶜ z) :
    ∃ L M : Form 4, M (prodQ u v L) = 0 ∧ M (prodQ w z L) ≠ 0 := by
  have h : ¬ A ⊆ B := fun he => hne (eq_of_subset_of_card_le he (by
    rw [(part ma).1,(part mb).1]))
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  have ha0 := (part ma).2
  have hb0 := (part mb).2
  have bw := outside hs (part mb).1 hw hb hj'
  have bz := outside hs (compl3 (part mb).1) hz hb' (not_not.mpr hb0 ∘ mem_compl.mp)
  exact ⟨F 0, F j, by simp [prodQ, ha 0 ha0, ha j hj],
    by simp [prodQ, hb _ hb0, bw, bz]⟩
end
end Weak
