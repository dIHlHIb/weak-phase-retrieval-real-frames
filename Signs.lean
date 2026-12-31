import Capacity
import Mathlib.Algebra.BigOperators.Fin
namespace Weak
open Finset
noncomputable section
open scoped Classical
variable {F : Four} {A : Set6}

/-- Codes 1,2,3 are the matchings, code 4 singles out coordinate 0. -/
def mask : Fin 8 → Signs :=
  ![![false,false,false,false], ![false,true,true,false],
    ![false,true,false,true], ![false,false,true,true],
    ![false,true,true,true], ![false,true,false,false],
    ![false,false,true,false], ![false,false,false,true]]

def cap : Fin 8 → ℕ := ![0,2,2,2,1,1,1,1]

theorem encode (d : Signs) : ∃ k, (∀ i, mask k i = d i) ∨ (∀ i, mask k i ≠ d i) := by
  have aux : ∀ a b c e : Bool, ∃ k, (∀ i, mask k i = ![a,b,c,e] i) ∨
      (∀ i, mask k i ≠ ![a,b,c,e] i) := by decide
  have eq : ![d 0,d 1,d 2,d 3] = d := by funext i; fin_cases i <;> rfl
  simpa only [eq] using aux (d 0) (d 1) (d 2) (d 3)

theorem encode_fit {d : Signs} (hf : Fits F d A) :
    ∃ k, Fits F (mask k) A ∧ ((∀ i, mask k i = d i) ∨ (∀ i, mask k i ≠ d i)) := by
  obtain ⟨k,hk⟩ := encode d
  refine ⟨k, ?_, hk⟩
  rcases hk with he | he
  · rwa [show mask k = d from funext he]
  obtain ⟨u,hu,ha,hb⟩ := hf
  refine ⟨u,hu,ha,?_⟩
  have eq : flip (mask k) u = -flip d u := by
    funext i
    have hi := he i
    simp only [flip, Pi.neg_apply]
    cases e : mask k i <;> cases f : d i <;> simp_all only [not_true_eq_false,
      Bool.false_eq_true, if_false, if_true, neg_neg] <;> contradiction
  intro j hj
  simp [eq, hb j hj]

theorem exists_fit (h : WPR F) (ha : A ∈ parts) : ∃ k, Fits F (mask k) A := by
  have h3 := (part ha).1
  obtain ⟨u,hu,hA⟩ := normal F A (by omega)
  obtain ⟨v,hv,hB⟩ := normal F Aᶜ (by rw [compl3 h3]; decide)
  obtain ⟨c,_,he⟩ := match_normal h hu hv (fun i =>
    if hi : i ∈ A then .inl (hA i hi) else .inr (hB i (mem_compl.mpr hi)))
  let d : Signs := fun i => decide (u i ≠ (c • v) i)
  have eq : flip d u = c • v := by
    funext i
    rcases abs_eq_abs.mp (he i) with hi | hi
    · simp [flip, d, hi]
    · simp only [flip, d, decide_eq_true_eq]
      split
      · simp [hi]
      · next hn => exact not_ne_iff.mp hn
  have hf : Fits F d A := ⟨u,hu,hA,fun i hi => by rw [eq]; simp [hB i hi]⟩
  obtain ⟨k,hk,_⟩ := encode_fit hf
  exact ⟨k,hk⟩

def fitsAt (F : Four) (k : Fin 8) := parts.filter (Fits F (mask k))
def options (F : Four) (A : Set6) := univ.filter (fun k => Fits F (mask k) A)

theorem upper (h : WPR F) (k : Fin 8) : (fitsAt F k).card ≤ cap k := by
  have hf (j : Fin 8) : ∀ A ∈ fitsAt F j, A ∈ parts ∧ Fits F (mask j) A :=
    fun _ ha => mem_filter.mp ha
  fin_cases k
  · apply le_of_eq
    change (fitsAt F 0).card = 0
    rw [card_eq_zero]
    apply eq_empty_of_forall_not_mem
    intro A ha
    obtain ⟨u,hu,h1,h2⟩ := (hf _ A ha).2
    have eq : flip (mask 0) u = u := by funext i; fin_cases i <;> rfl
    rw [eq] at h2
    apply hu
    apply spark (by decide) rfl h univ (by decide)
    intro j _
    exact if hj : j ∈ A then h1 j hj else h2 j (mem_compl.mpr hj)
  · exact pair_max h (d := mask 1) ⟨1,2,by decide,by decide⟩ _ (hf _)
  · exact pair_max h (d := mask 2) ⟨1,3,by decide,by decide⟩ _ (hf _)
  · exact pair_max h (d := mask 3) ⟨2,3,by decide,by decide⟩ _ (hf _)
  · apply one_max h 0 (d := mask 4) _ _ (hf _)
    intro x hx
    right
    funext i
    fin_cases i <;> first | rfl | change x 0 = -x 0; simp [hx]
  · apply one_max h 1 (d := mask 5) _ _ (hf _)
    intro x hx
    left
    funext i
    fin_cases i <;> first | rfl | change -x 1 = x 1; simp [hx]
  · apply one_max h 2 (d := mask 6) _ _ (hf _)
    intro x hx
    left
    funext i
    fin_cases i <;> first | rfl | change -x 2 = x 2; simp [hx]
  · apply one_max h 3 (d := mask 7) _ _ (hf _)
    intro x hx
    left
    funext i
    fin_cases i <;> first | rfl | change -x 3 = x 3; simp [hx]

set_option maxRecDepth 5000 in
theorem ten : parts.card = 10 := by decide

theorem saturate (h : WPR F) :
    (∀ k, (fitsAt F k).card = cap k) ∧ (∀ A ∈ parts, (options F A).card = 1) := by
  have lo (A) (ha : A ∈ parts) : 1 ≤ (options F A).card := by
    obtain ⟨k,hk⟩ := exists_fit h ha
    exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have count : ∑ k, (fitsAt F k).card = ∑ A ∈ parts, (options F A).card := by
    simp only [fitsAt, options, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have tot : ∑ k, cap k = 10 := by decide
  have base : ∑ _A ∈ parts, (1:ℕ) = 10 := by simp [ten]
  have h1 := sum_le_sum (s := univ) (fun k _ => upper h k)
  have h2 := sum_le_sum lo
  refine ⟨fun k => (sum_eq_sum_iff_of_le (s := univ) (fun j _ => upper h j)).mp
    (by omega) k (mem_univ _), fun A ha => ?_⟩
  exact ((sum_eq_sum_iff_of_le lo).mp (by omega) A ha).symm

theorem no_zero (h : WPR F) (ha : A ∈ parts) {k : Fin 8} {u : V 4}
    (hu : u ≠ 0) (hA : Kill F A u) (hB : Kill F Aᶜ (flip (mask k) u)) (i : Fin 4) :
    u i ≠ 0 := by
  intro hz
  let d : Signs := fun j => if j = i then !(mask k j) else mask k j
  have eq : flip d u = flip (mask k) u := by
    funext j
    by_cases hj : j = i
    · subst j; simp [flip,hz]
    simp [flip, d, hj]
  obtain ⟨l,hl,he⟩ := encode_fit (F := F) (A := A) (d := d) ⟨u,hu,hA,by rwa [eq]⟩
  have heq : l = k := card_le_one.mp ((saturate h).2 A ha).le l
    (mem_filter.mpr ⟨mem_univ _, hl⟩) k (mem_filter.mpr ⟨mem_univ _, ⟨u,hu,hA,hB⟩⟩)
  subst l
  rcases he with he | he
  · have hi := he i
    simp [d] at hi
  · obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ≠ i := by fin_cases i <;> decide
    exact he j (by simp [d,hj])
end
end Weak
