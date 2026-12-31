import Reduction
/-! Scalar steps in the higher-dimensional proof. The geometric hypotheses
and the six-vertex enumeration are external to these identities. -/
namespace Weak
namespace Blocks

def det3 (a b c d e f x y z : ℝ) := (b*f-c*e)*x+(c*d-a*f)*y+(a*e-b*d)*z

theorem cross_det (i j y z w v a b c ρ : ℝ) (hr : y = ρ*z) (hi : i^2 = 1)
    (hj : j^2 = 1) :
    det3 0 (i*y) (1+i*w) (j*z) 0 (-1+j*v) a b c =
      -i*j*z*((y*c-w*b-ρ*v*a)-i*b+j*ρ*a) := by
  rw [hr]
  unfold det3
  have h1 := congrArg (fun t => t * j * z * b) hi
  have h2 := congrArg (fun t => t * i * z * ρ * a) hj
  dsimp only at h1 h2
  linarith

def EdgeEq (h d e g b a : ℝ) : Prop :=
  ∀ i j : ℝ, (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
    (h + i*d - j*e)^2 = (g + i*b - j*a)^2

/-- Compare all four cross edges, including zero entries. -/
theorem compare_four {h d e g b a : ℝ} (he : EdgeEq h d e g b a)
    (hx : d^2 = a^2) (hy : e^2 = b^2) :
    h^2 = g^2 ∧ h*d = g*b ∧ h*e = g*a ∧ d*e = b*a := by
  have h1 := he 1 1 (.inl rfl) (.inl rfl)
  have h2 := he 1 (-1) (.inl rfl) (.inr rfl)
  have h3 := he (-1) 1 (.inr rfl) (.inl rfl)
  have h4 := he (-1) (-1) (.inr rfl) (.inr rfl)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem dichotomy {h d e g b a : ℝ} (he : EdgeEq h d e g b a)
    (hx : d^2 = a^2) (hy : e^2 = b^2) : h = 0 ∨ |d| = |e| := by
  obtain ⟨hg,hd,_⟩ := compare_four he hx hy
  by_cases hz : h = 0
  · exact .inl hz
  right
  apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [← mul_pow, hd, mul_pow, ← hg, hy]

/-- The coefficient at the first pair when the adjacent block reads
    the same two coordinate ratios in reciprocal order. -/
theorem reciprocal (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) :
    -(1/p+1/q)/(1/p-1/q) = (p+q)/(p-q) := by
  have h : 1/p-1/q ≠ 0 := sub_ne_zero.mpr (by simpa)
  apply (div_eq_div_iff h (sub_ne_zero.mpr hne)).mpr
  have ep : 1/p*p=1 := div_mul_cancel₀ _ hp
  have eq : 1/q*q=1 := div_mul_cancel₀ _ hq
  linarith

/-- The four sign directions separate the four coefficients in (6). -/
theorem directions (a b c d : ℝ)
    (h : ∀ i j : ℝ, (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
      a + b*i + c*j + d*i*j = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h1 := h 1 1 (.inl rfl) (.inl rfl)
  have h2 := h 1 (-1) (.inl rfl) (.inr rfl)
  have h3 := h (-1) 1 (.inr rfl) (.inl rfl)
  have h4 := h (-1) (-1) (.inr rfl) (.inr rfl)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem transpose (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : 1-a ≠ 0) (hb' : 1-b ≠ 0)
    (h : a*(1-b)*c = (1-a)*b*(1-c))
    (k : a*(1-a)*(c-b) = (1-b)*b*(1-c-a)) : a = b := by
  have hc : (a+b-2*a*b)*c = b*(1-a) := by linarith
  have h1 := congrArg (fun t => (a+b-2*a*b)*t) k
  have h2 := congrArg (fun t => (a*(1-a)+b*(1-b))*t) hc
  dsimp only at h1 h2
  have hh : a*b*(1-a)*(1-b)*(a-b)=0 := by linarith only [h1,h2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'))

end Blocks
end Weak
