import Four
/-! A quadratic obstruction for any number of rows in dimension four. -/
namespace Weak
namespace Rank
open Finset
noncomputable section
variable {m r : ℕ} {F : Rows 4 m}

def valQ (q : Fin r → Quad) (c : V r) (L M : Form 4) : ℝ :=
  ∑ i, c i * M (q i L)

def Free (q : Fin r → Quad) : Prop :=
  ∀ c : V r, (∀ L M, valQ q c L M = 0) → c = 0

def mix (q : Fin r → Quad) (c : V r) (L : Form 4) := ∑ i, c i • q i L

theorem val_mix (q : Fin r → Quad) (c : V r) (L M : Form 4) :
    M (mix q c L) = valQ q c L M := by simp [mix, map_sum, valQ]

theorem symm_val {q : Fin r → Quad} (hs : ∀ i, Sym (q i)) (c : V r) (L M : Form 4) :
    valQ q c L M = valQ q c M L := by
  exact sum_congr rfl fun i _ => by rw [hs i]

def positions : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]

theorem ten_entries {q : Fin r → Quad} (hs : ∀ i, Sym (q i)) (hq : Free q) :
    r ≤ 10 := by
  by_contra! hr
  let G : Rows r 10 := fun k => row (fun i =>
    coord (positions k).2 (q i (coord (positions k).1)))
  obtain ⟨c,hc,hg⟩ := normal G univ (by simpa)
  have h (k : Fin 10) :
      valQ q c (coord (positions k).1) (coord (positions k).2) = 0 := by
    simpa [G,row,valQ,mul_comm] using hg k (mem_univ k)
  have entries (i j : Fin 4) : valQ q c (coord i) (coord j) = 0 := by
    have cover : ∀ a b : Fin 4, ∃ k, positions k = (a,b) ∨ positions k = (b,a) := by decide
    obtain ⟨k,hk⟩ := cover i j
    have e := h k
    rcases hk with he | he
    · rw [he] at e; exact e
    · rw [he] at e; rw [symm_val hs]; exact e
  have hz (i : Fin 4) : mix q c (coord i) = 0 := by
    funext j
    exact (val_mix q c (coord i) (coord j)).trans (entries i j)
  apply hc
  apply hq
  intro L M
  have hL : mix q c L = 0 := by
    funext j
    change coord j (mix q c L) = 0
    rw [val_mix, symm_val hs, ← val_mix, hz, map_zero]
  rw [← val_mix, hL, map_zero]

def extend (b : Quad) (q : Fin r → Quad) : Fin (r+1) → Quad :=
  Fin.cons (α := fun _ => Quad) b q

theorem step (b : Quad) (q : Fin r → Quad) (c : V (r+1)) (L M : Form 4) :
    valQ (extend b q) c L M = c 0 * M (b L) + valQ q (Fin.tail c) L M := by
  simp only [valQ, Fin.sum_univ_succ, extend, Fin.cons_zero, Fin.cons_succ]
  rfl

def collision (x y : V 4) : Quad := fun L => L x • x - L y • y

theorem col_sym (x y : V 4) : Sym (collision x y) := by
  intro L M
  simp [collision,mul_comm]

theorem col_zero (x y : V 4) (L : Form 4) :
    L (collision x y L) = 0 ↔ |L x| = |L y| := by
  rw [← sq_eq_sq_iff_abs_eq_abs]
  simp [collision, sub_eq_zero, sq]

/-- Grow a linearly independent family by a quadratic separating a new
row, until the chosen rows themselves could have WPR. -/
theorem grow (hF : WPR F) {q : Fin r → Quad} (hs : ∀ i, Sym (q i))
    (hq : Free q) (hv : ∀ i j, F j (q i (F j)) = 0)
    (k : ℕ) (hk : k ≤ 7) :
    ∃ (B : Rows 4 k) (p : Fin (r+k) → Quad),
      (∀ i, Sym (p i)) ∧ Free p ∧
      ∀ c, (∀ i, valQ p c (B i) (B i) = 0) →
        ∀ j, valQ p c (F j) (F j) = 0 := by
  induction k with
  | zero =>
    refine ⟨0,q,hs,hq,fun c _ j => ?_⟩
    exact sum_eq_zero fun i _ => by rw [hv,mul_zero]
  | succ k ih =>
    obtain ⟨B,p,sy,fr,old⟩ := ih (by omega)
    have no : ¬ WPR B := fun h => (by have := four_lower h; omega)
    unfold WPR at no
    push_neg at no
    obtain ⟨x,y,he,hn⟩ := no
    let b := collision x y
    have vanish (i) : B i (b (B i)) = 0 := (col_zero _ _ _).mpr (he i)
    obtain ⟨j,hj⟩ : ∃ j, F j (b (F j)) ≠ 0 := by
      by_contra! hz
      exact hn (hF x y (fun j => (col_zero _ _ _).mp (hz j)))
    let D : Rows 4 (k+1) := Fin.cons (α := fun _ => Form 4) (F j) B
    have transfer (c : V (r+k+1)) (hc : ∀ i, valQ (extend b p) c (D i) (D i) = 0) :
        c 0 = 0 ∧ ∀ l, valQ (extend b p) c (F l) (F l) = 0 := by
      have ht : ∀ l, valQ p (Fin.tail c) (F l) (F l) = 0 := by
        apply old
        intro i
        simpa [D,step,vanish] using hc i.succ
      have hz : c 0 = 0 := by simpa [D,step,ht,hj] using hc 0
      exact ⟨hz,fun l => by rw [step,hz,zero_mul,zero_add,ht]⟩
    refine ⟨D,extend b p,?_,?_,fun c hc => (transfer c hc).2⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact col_sym _ _
      | succ i => simpa [extend] using sy i
    · intro c hc
      have hz := (transfer c (fun i => hc (D i) (D i))).1
      have ht : Fin.tail c = 0 := by
        apply fr
        intro L M
        simpa [step,hz] using hc L M
      funext i
      exact Fin.cases (motive := fun j => c j = 0) hz (fun j => congrFun ht j) i

theorem at_most_three (hF : WPR F) {q : Fin r → Quad} (hs : ∀ i, Sym (q i))
    (hq : Free q) (hv : ∀ i j, F j (q i (F j)) = 0) : r ≤ 3 := by
  obtain ⟨_,_,sy,fr,_⟩ := grow hF hs hq hv 7 le_rfl
  have := ten_entries sy fr
  omega

theorem bad_pair (F : Rows 4 m) {q : Fin r → Quad} (hr : 4 ≤ r)
    (hs : ∀ i, Sym (q i)) (hq : Free q) (hv : ∀ i j, F j (q i (F j)) = 0) :
    ∃ x y, (∀ i, |F i x| = |F i y|) ∧ ¬ Agree x y := by
  have hn : ¬ WPR F := fun h => (by have := at_most_three h hs hq hv; omega)
  unfold WPR at hn
  push_neg at hn
  exact hn
end
end Rank
end Weak
