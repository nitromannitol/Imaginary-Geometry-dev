import IGBlueprint.Lib.N63_6FinSlt

/-!
# Node 65.1: the windows which avoid a ray

`koe s ρ z = 4ρz/(1+sz)²` for `s = ±1`: the chart of the unit disk onto the plane without the ray `{x | ρ ≤ s x}`. The windows `Vw s ρ n` are the
images of the disks of radius `1 - 1/(n+2)`; they exhaust the plane without the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The chart of the plane without a ray. -/
def koe (s ρ : ℝ) (z : ℂ) : ℂ := 4*ρ*z/(1+s*z)^2

/-- The ray which is avoided. -/
def badRay (s ρ : ℝ) : Set ℂ := {z | z.im = 0 ∧ ρ ≤ s*z.re}

section Koe

variable {s ρ : ℝ} (hs : s*s = 1) (hρ : 0 < ρ)
include hs

theorem koe_den {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1 + (s:ℂ)*z ≠ 0 := fun h => by
  have h1 : (s:ℂ)*z = -1 := by linear_combination h
  have h2 : ‖(s:ℂ)*z‖ = 1 := by rw [h1]; simp
  have h3 : |s| = 1 := by
    rcases mul_self_eq_one_iff.1 hs with e | e <;> rw [e] <;> simp
  rw [norm_mul, norm_real, Real.norm_eq_abs, h3, one_mul] at h2
  rw [mem_ball_zero_iff, h2] at hz
  exact lt_irrefl _ hz

theorem hsC : (s:ℂ)*s = 1 := by exact_mod_cast hs

theorem koe_diff : DifferentiableOn ℂ (koe s ρ) (ball 0 1) := fun z hz => by
  unfold koe
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((differentiableAt_id.const_mul _).div ((differentiableAt_const _).add (differentiableAt_id.const_mul _) |>.pow 2) (pow_ne_zero _ (koe_den hs hz)))

include hρ in
theorem koe_inj : InjOn (koe s ρ) (ball 0 1) := by
  intro z hz w hw h
  unfold koe at h
  have a1 := koe_den hs hz
  have a2 := koe_den hs hw
  have h4 : (4*ρ : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4*ρ:ℝ) ≠ 0)
  rw [div_eq_div_iff (pow_ne_zero _ a1) (pow_ne_zero _ a2)] at h
  have h1 : (z - w)*(1 - z*w) = 0 := by
    have h2 : z*(1+s*w)^2 = w*(1+s*z)^2 := mul_left_cancel₀ h4 (by linear_combination h)
    linear_combination h2 - (z*w^2 - w*z^2)*(hsC hs)
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · exfalso
    rw [mem_ball_zero_iff] at hz hw
    have h3 : ‖z*w‖ = 1 := by rw [show z*w = 1 by linear_combination -h2]; simp
    rw [norm_mul] at h3
    nlinarith [norm_nonneg z, norm_nonneg w]

omit hs in
theorem koe_conj (z : ℂ) : koe s ρ (conj z) = conj (koe s ρ z) := by
  have h4 : (starRingEnd ℂ) (4:ℂ) = 4 := by exact_mod_cast conj_ofReal 4
  unfold koe
  simp only [map_div₀, map_mul, map_pow, map_add, map_one, conj_ofReal, h4]

omit hs in
theorem koe_real (x : ℝ) : (koe s ρ x).im = 0 := by
  have : koe s ρ x = ((4*ρ*x/(1+s*x)^2 : ℝ) : ℂ) := by unfold koe; push_cast; ring
  rw [this, ofReal_im]

include hρ in
theorem koe_up {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 < z.im) : 0 < (koe s ρ z).im := by
  have a1 := koe_den hs hz
  have hz0 : z ≠ 0 := fun e => by rw [e] at h; simp at h
  have e1 : koe s ρ z = ((4*ρ/normSq (1+s*z)^2 : ℝ) : ℂ) * (z*(1+s*star z)^2) := by
    have h2 : (normSq (1+s*z) : ℂ) = (1+s*z)*(1+s*star z) := by
      rw [← Complex.mul_conj]; simp
    have h3 : (1+(s:ℂ)*star z) ≠ 0 := fun e => a1 (by
      have := congrArg (starRingEnd ℂ) e
      simpa using this)
    unfold koe
    push_cast
    rw [h2]
    field_simp
  have e2 : (z*(1+s*star z)^2).im = z.im*(1 - normSq z) := by
    have h3 := hs
    rw [normSq_apply]
    simp only [pow_two, mul_im, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im, star_def, conj_re, conj_im, zero_add, add_zero]
    linear_combination (z.im*(-(z.re*z.re) - z.im*z.im))*h3
  rw [e1, im_ofReal_mul]
  · rw [e2]
    have h4 : normSq z < 1 := by
      rw [mem_ball_zero_iff] at hz
      rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    have h5 : 0 < normSq (1+s*z) := normSq_pos.2 a1
    have : 0 < 1 - normSq z := by linarith
    positivity

include hρ in
theorem koe_surj_aux {ζ z z' : ℂ} (h0 : ζ ≠ 0) (hb : ζ ∉ badRay s ρ) (h1 : z*z' = 1) (h2 : z + z' = 4*ρ/ζ - 2*s) (hle : ‖z‖ ≤ 1) :
    z ∈ ball (0:ℂ) 1 ∧ koe s ρ z = ζ := by
  have hρ' : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h3 : ‖z‖ < 1 := by
    refine lt_of_le_of_ne hle fun he => hb ?_
    have h4 : z' = conj z := by
      have h5 : z * conj z = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, he]; simp
      exact mul_left_cancel₀ hz0 (h1.trans h5.symm)
    have h5 : ((2*z.re + 2*s : ℝ) : ℂ) = 4*ρ/ζ := by
      rw [h4, Complex.add_conj] at h2
      push_cast at h2 ⊢
      linear_combination h2
    have h6 : (2*z.re + 2*s : ℝ) ≠ 0 := fun e => by
      rw [e, ofReal_zero] at h5
      exact div_ne_zero (mul_ne_zero (by norm_num) hρ') h0 h5.symm
    have h7 : ζ = ((4*ρ/(2*z.re + 2*s) : ℝ) : ℂ) := by
      have h6' : ((2*z.re + 2*s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h6
      rw [ofReal_div, eq_div_iff h6', h5, mul_div_cancel₀ _ h0]; push_cast; ring
    have h8 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hle
    have h9 := abs_le.1 h8
    refine ⟨by rw [h7, ofReal_im], ?_⟩
    rw [h7, ofReal_re]
    rcases mul_self_eq_one_iff.1 hs with e | e
    · subst e
      have h10 : 0 < 2*z.re + 2*1 := lt_of_le_of_ne (by linarith) (Ne.symm h6)
      rw [one_mul, le_div_iff₀ h10]; nlinarith
    · subst e
      have h10 : 0 < -(2*z.re + 2*(-1)) := lt_of_le_of_ne (by linarith) fun h => h6 (by linarith)
      rw [neg_one_mul, ← div_neg, le_div_iff₀ h10]; nlinarith
  have h4 : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 h3
  refine ⟨h4, ?_⟩
  have h5 : (1+s*z)^2 = z*(4*ρ/ζ) := by linear_combination z*h2 - h1 + z^2*(hsC hs)
  unfold koe
  rw [h5]
  field_simp

include hρ in
theorem koe_surj {ζ : ℂ} (hb : ζ ∉ badRay s ρ) : ∃ z ∈ ball (0:ℂ) 1, koe s ρ z = ζ := by
  by_cases h0 : ζ = 0
  · exact ⟨0, mem_ball_self one_pos, by rw [h0]; simp [koe]⟩
  set m : ℂ := 4*ρ/ζ - 2*s
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (m^2 - 4) (n := 2) two_pos
  have h1 : (m+r)/2*((m-r)/2) = 1 := by linear_combination -hr/4
  have h2 : (m+r)/2 + (m-r)/2 = m := by ring
  rcases le_total ‖(m+r)/2‖ 1 with h | h
  · exact ⟨_, koe_surj_aux hs hρ h0 hb h1 h2 h⟩
  · refine ⟨_, koe_surj_aux hs hρ h0 hb (by rw [mul_comm]; exact h1) (by rw [add_comm]; exact h2) ?_⟩
    have h3 : ‖(m+r)/2‖*‖(m-r)/2‖ = 1 := by rw [← norm_mul, h1]; simp
    nlinarith [norm_nonneg ((m-r)/2)]

include hρ in
theorem koe_off {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : koe s ρ z ∉ badRay s ρ := by
  rintro ⟨h1, h2⟩
  have h3 : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h4 := koe_up hs hρ (z := conj z) (by rw [mem_ball_zero_iff] at hz ⊢; rwa [RCLike.norm_conj]) (by rw [conj_im]; linarith)
      rw [koe_conj, conj_im, h1] at h4; simp at h4
    · exact h
    · exact absurd h1 (koe_up hs hρ hz h).ne'
  have h4 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h3, ofReal_im])
  have h5 : koe s ρ z = ((4*ρ*z.re/(1+s*z.re)^2 : ℝ) : ℂ) := by rw [h4]; unfold koe; push_cast; simp
  rw [h5, ofReal_re] at h2
  have h6 : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  have h7 := abs_lt.1 h6
  have h8 : 0 < 1 + s*z.re := by
    rcases mul_self_eq_one_iff.1 hs with e | e <;> rw [e] <;> linarith
  have h9 : s*(4*ρ*z.re/(1+s*z.re)^2) = (4*ρ*(s*z.re))/(1+s*z.re)^2 := by ring
  rw [h9, le_div_iff₀ (by positivity)] at h2
  have h10 : 0 < (1 - s*z.re)^2 := by
    have : 0 < 1 - s*z.re := by rcases mul_self_eq_one_iff.1 hs with e | e <;> rw [e] <;> linarith
    positivity
  nlinarith

end Koe

/-! ### The windows -/

/-- The radii. -/
def rn (n : ℕ) : ℝ := 1 - 1/((n:ℝ)+2)

theorem rn_mem (n : ℕ) : rn n ∈ Ioo (0:ℝ) 1 := by
  have h1 : (0:ℝ) < (n:ℝ)+2 := by positivity
  have h2 : 1/((n:ℝ)+2) < 1 := by rw [div_lt_one h1]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h3 : 0 < 1/((n:ℝ)+2) := by positivity
  unfold rn; exact ⟨by linarith, by linarith⟩

theorem rn_mono : Monotone rn := fun n m h => by
  unfold rn
  have : 1/((m:ℝ)+2) ≤ 1/((n:ℝ)+2) := one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast h) 2)
  linarith

/-- The chart of the window `n`. -/
def Lw (σ : Side) (ρ : ℝ) (n : ℕ) (z : ℂ) : ℂ := koe σ.sign ρ (rn n*z)

/-- The window `n`. -/
def Vw (σ : Side) (ρ : ℝ) (n : ℕ) : Set ℂ := koe σ.sign ρ '' ball 0 (rn n)

theorem sgn_sq (σ : Side) : σ.sign*σ.sign = 1 := by cases σ <;> norm_num [Side.sign]

section Win

variable {ρ : ℝ} (hρ : 0 < ρ) (σ : Side)

theorem rn_ball (n : ℕ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : (rn n:ℂ)*z ∈ ball (0:ℂ) (rn n) := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (rn_mem n).1]
  nlinarith [(rn_mem n).1]

theorem rn_sub (n : ℕ) : ball (0:ℂ) (rn n) ⊆ ball 0 1 := ball_subset_ball (rn_mem n).2.le

include hρ

theorem Lw_sym (n : ℕ) : ∃ θ, N63_6Fin.Sym (Lw σ ρ n) θ := by
  have h0 := rn_mem n
  refine N63_6Fin.to_sym ⟨one_pos, ?_, ?_, fun x _ => ?_, fun z hz h => ?_, by simp [Lw, koe]⟩
  · exact (koe_diff (sgn_sq σ)).comp (differentiableOn_id.const_mul _) fun z hz => rn_sub n (rn_ball n hz)
  · intro z hz w hw h
    exact mul_left_cancel₀ (by exact_mod_cast h0.1.ne') (koe_inj (sgn_sq σ) hρ (rn_sub n (rn_ball n hz)) (rn_sub n (rn_ball n hw)) h)
  · have := koe_real (s := σ.sign) (ρ := ρ) (rn n*x)
    push_cast at this; exact this
  · refine koe_up (sgn_sq σ) hρ (rn_sub n (rn_ball n hz)) ?_
    rw [im_ofReal_mul]; exact mul_pos h0.1 h

omit hρ in
theorem Lw_image (n : ℕ) : Lw σ ρ n '' ball 0 1 = Vw σ ρ n := by
  have h0 := rn_mem n
  ext ζ
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, rn_ball n hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z/rn n, ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos h0.1, div_lt_one h0.1]; exact hz
    · unfold Lw; congr 1
      have : (rn n:ℂ) ≠ 0 := by exact_mod_cast h0.1.ne'
      field_simp

theorem Vw_open (n : ℕ) : IsOpen (Vw σ ρ n) :=
  QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball ((koe_diff (sgn_sq σ)).mono (rn_sub n)) ((koe_inj (sgn_sq σ) hρ).mono (rn_sub n))

/-- The closure of a window is compact and avoids the ray. -/
theorem Vw_closure (n : ℕ) : IsCompact (closure (Vw σ ρ n)) ∧ ∀ z ∈ closure (Vw σ ρ n), z ∉ badRay σ.sign ρ := by
  have h1 : IsCompact (koe σ.sign ρ '' closedBall 0 (rn n)) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((koe_diff (sgn_sq σ)).continuousOn.mono (closedBall_subset_ball (rn_mem n).2))
  have h2 : closure (Vw σ ρ n) ⊆ koe σ.sign ρ '' closedBall 0 (rn n) := closure_minimal (image_mono ball_subset_closedBall) h1.isClosed
  refine ⟨h1.of_isClosed_subset isClosed_closure h2, fun z hz => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h2 hz
  exact koe_off (sgn_sq σ) hρ (closedBall_subset_ball (rn_mem n).2 hu)

/-- **The windows exhaust the plane without the ray.** -/
theorem Vw_covers {S : Set ℂ} (hS : IsCompact S) (h : ∀ z ∈ S, z ∉ badRay σ.sign ρ) : ∃ n, S ⊆ Vw σ ρ n := by
  refine hS.elim_directed_cover (Vw σ ρ) (Vw_open hρ σ) (fun z hz => ?_) (Monotone.directed_le fun n m hnm => image_mono (ball_subset_ball (rn_mono hnm)))
  obtain ⟨u, hu, rfl⟩ := koe_surj (sgn_sq σ) hρ (h z hz)
  rw [mem_ball_zero_iff] at hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
  refine mem_iUnion.2 ⟨n, u, mem_ball_zero_iff.2 ?_, rfl⟩
  have : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  unfold rn; linarith

omit hρ in
/-- The windows are symmetric. -/
theorem Vw_conj {n : ℕ} {z : ℂ} (hz : z ∈ Vw σ ρ n) : conj z ∈ Vw σ ρ n := by
  obtain ⟨u, hu, rfl⟩ := hz
  refine ⟨conj u, ?_, koe_conj u⟩
  rw [mem_ball_zero_iff] at hu ⊢; rwa [RCLike.norm_conj]

omit hρ in
theorem Vw_zero (n : ℕ) : (0:ℂ) ∈ Vw σ ρ n := ⟨0, mem_ball_self (rn_mem n).1, by simp [koe]⟩

end Win

end IGBlueprint.Lib.N65_1Fin
