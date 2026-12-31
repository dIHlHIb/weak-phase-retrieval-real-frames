import Quadrics
namespace Weak
open Finset
noncomputable section
open scoped Classical
variable {F : Four} {k : Fin 8}

structure Factor (F : Four) (k : Fin 8) where
  A : Set6
  mem : A ∈ parts
  u : V 4
  nz : u ≠ 0
  van : Kill F A u
  other : Kill F Aᶜ (flip (mask k) u)

def Factor.q (p : Factor F k) := prodQ p.u (flip (mask k) p.u)

theorem Factor.sym (p : Factor F k) : Sym p.q := prod_sym _ _
theorem Factor.through (p : Factor F k) : Through F p.q := prod_through p.van p.other

theorem Factor.edge (p : Factor F k) (h : WPR F) (i j : Fin 4) :
    coord j (p.q (coord i)) = 0 ↔ mask k i ≠ mask k j := by
  have hi := no_zero h p.mem p.nz p.van p.other i
  have hj := no_zero h p.mem p.nz p.van p.other j
  change p.u i * flip (mask k) p.u j + flip (mask k) p.u i * p.u j = 0 ↔ _
  unfold flip
  cases ei : mask k i <;> cases ej : mask k j <;>
    simp [neg_mul, mul_neg, ← two_mul, ← neg_add, hi, hj]

theorem pick (h : WPR F) (k : Fin 8) (hk : 0 < cap k) : Nonempty (Factor F k) := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (fitsAt F k).card by rw [(saturate h).1]; exact hk)
  obtain ⟨ma,u,hu,h1,h2⟩ := mem_filter.mp ha
  exact ⟨⟨A,ma,u,hu,h1,h2⟩⟩

theorem pick_pair (h : WPR F) : ∃ a b : Factor F 1, a.A ≠ b.A := by
  obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp
    (show 1 < (fitsAt F 1).card by rw [(saturate h).1]; decide)
  obtain ⟨ma,u,hu,h1,h2⟩ := mem_filter.mp ha
  obtain ⟨mb,v,hv,h3,h4⟩ := mem_filter.mp hb
  exact ⟨⟨A,ma,u,hu,h1,h2⟩,⟨B,mb,v,hv,h3,h4⟩,hne⟩

/-- The second matching has edges 02,13. The triangle misses 02 but hits 13.
    Edge 01 then singles out the third matching. -/
theorem independent (h : WPR F) (a b : Factor F 1) (hne : a.A ≠ b.A)
    (r : Factor F 2) (s : Factor F 3) (t : Factor F 4) (c : V 5)
    (e : ∀ L M : Form 4, c 0 * M (a.q L) + (c 1 * M (b.q L) +
      (c 2 * M (r.q L) + (c 3 * M (s.q L) + c 4 * M (t.q L)))) = 0) : c = 0 := by
  have e2 := e (coord 0) (coord 2)
  rw [(a.edge h 0 2).mpr (by decide), (b.edge h 0 2).mpr (by decide),
    (s.edge h 0 2).mpr (by decide), (t.edge h 0 2).mpr (by decide)] at e2
  have nr : coord 2 (r.q (coord 0)) ≠ 0 := fun z => (r.edge h 0 2).mp z rfl
  have c2 : c 2 = 0 := by simpa [nr] using e2
  have e4 := e (coord 1) (coord 3)
  rw [(a.edge h 1 3).mpr (by decide), (b.edge h 1 3).mpr (by decide),
    (s.edge h 1 3).mpr (by decide)] at e4
  have nt : coord 3 (t.q (coord 1)) ≠ 0 := fun z => (t.edge h 1 3).mp z rfl
  have c4 : c 4 = 0 := by simpa [c2,nt] using e4
  have e3 := e (coord 0) (coord 1)
  rw [(a.edge h 0 1).mpr (by decide), (b.edge h 0 1).mpr (by decide)] at e3
  have ns : coord 1 (s.q (coord 0)) ≠ 0 := fun z => (s.edge h 0 1).mp z rfl
  have c3 : c 3 = 0 := by simpa [c2,c4,ns] using e3
  obtain ⟨L,M,ha,hb⟩ := separate_product (spark (by decide) rfl h) a.mem b.mem hne
    (v := flip (mask 1) a.u) a.van b.nz (flip_nz _ b.nz) b.van b.other
  change M (a.q L) = 0 at ha
  change M (b.q L) ≠ 0 at hb
  have c1 : c 1 = 0 := by simpa [ha,hb,c2,c3,c4] using e L M
  have na : coord 3 (a.q (coord 0)) ≠ 0 := fun z => (a.edge h 0 3).mp z rfl
  have c0 : c 0 = 0 := by simpa [c1,c2,c3,c4,na] using e (coord 0) (coord 3)
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4

theorem no_six (F : Four) : ¬ WPR F := by
  intro h
  obtain ⟨a,b,hne⟩ := pick_pair h
  obtain ⟨r⟩ := pick h 2 (by decide)
  obtain ⟨s⟩ := pick h 3 (by decide)
  obtain ⟨t⟩ := pick h 4 (by decide)
  let q : Fin 5 → Quad := ![a.q,b.q,r.q,s.q,t.q]
  have eqs (i : Fin 5) : Sym (q i) ∧ Through F (q i) := by
    fin_cases i
    · exact ⟨a.sym,a.through⟩
    · exact ⟨b.sym,b.through⟩
    · exact ⟨r.sym,r.through⟩
    · exact ⟨s.sym,s.through⟩
    · exact ⟨t.sym,t.through⟩
  obtain ⟨c,hc,e⟩ := dependence (spark (by decide) rfl h) q
    (fun i => (eqs i).1) (fun i => (eqs i).2)
  apply hc
  apply independent h a b hne r s t c
  intro L M
  have ee := e L M
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at ee
  exact ee

theorem four_lower {m : ℕ} {G : Rows 4 m} (h : WPR G) : 7 ≤ m := by
  have hm := few (by decide) h
  by_contra! hlt
  have eq : m = 6 := by omega
  subst m
  exact no_six G h
end
end Weak
