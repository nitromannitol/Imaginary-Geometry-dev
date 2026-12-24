import IGBlueprint.Lib.N14_1FinTrcFwdEmb

/-!
# The gate lemma: the shifted embedding

`shS T` is the shift `Sh T` on the sphere. If `m` is an embedding with the cut `[-1, 1]`, then `m ∘ shS T` is one, too; its cut is the image of the
half circle `‖w‖ = e ^ T`. `m ∘ shS T ∘ exchange` is the chart of the common part of the partition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

variable {T : ℝ}

/-- The shift on the sphere. -/
def shS (T : ℝ) : SphereMap := fun p => p.elim pole fun z => pt (Sh T z)

@[simp] theorem shS_pole (T : ℝ) : shS T pole = pole := rfl
@[simp] theorem shS_pt (T : ℝ) (z : ℂ) : shS T (pt z) = pt (Sh T z) := rfl

theorem shS_cont (hT : 0 ≤ T) : ContinuousOn (shS T) (closure half) := by
  intro p hp
  induction p using OnePoint.rec with
  | infty =>
    intro O hO
    obtain ⟨V, hVO, hV, hx⟩ := mem_nhds_iff.1 hO
    have hK := ((OnePoint.isOpen_def.1 hV).1 hx).isBounded
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    have h1 : IsOpen (pt '' closedBall (0:ℂ) (2 * R + 1))ᶜ :=
      (OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 _⟩).isOpen_compl
    show ∀ᶠ q in 𝓝[closure half] pole, shS T q ∈ O
    filter_upwards [nhdsWithin_le_nhds (h1.mem_nhds fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw), self_mem_nhdsWithin] with q hq hqc
    refine hVO ?_
    induction q using OnePoint.rec with
    | infty => exact hx
    | coe z =>
      have h2 : 2 * R + 1 < ‖z‖ := not_le.1 fun h3 => hq ⟨z, mem_closedBall_zero_iff.2 h3, rfl⟩
      have h3 := Sh_big hT (N6_3Fin.closure_half_coe hqc)
      by_contra hn
      have h4 := mem_closedBall_zero_iff.1 (hR (show Sh T z ∈ (pt ⁻¹' V)ᶜ from hn))
      linarith
  | coe z =>
    have hz := N6_3Fin.closure_half_coe hp
    have h1 : ContinuousWithinAt (fun w => pt (Sh T w)) {w : ℂ | 0 ≤ w.im} z :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (Sh_cont hT z hz)
    have h2 : 𝓝[closure half] (pt z) ≤ map pt (𝓝[{w : ℂ | 0 ≤ w.im}] z) := by
      rw [show map pt (𝓝[{w : ℂ | 0 ≤ w.im}] z) = 𝓝[pt '' {w : ℂ | 0 ≤ w.im}] (pt z) from
        OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _]
      refine nhdsWithin_le_iff.2 ?_
      filter_upwards [nhdsWithin_le_nhds (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨z, rfl⟩), self_mem_nhdsWithin] with q hq hqc
      obtain ⟨w, rfl⟩ := hq
      exact ⟨w, N6_3Fin.closure_half_coe hqc, rfl⟩
    exact Tendsto.mono_left (tendsto_map'_iff.2 (show Tendsto (shS T ∘ pt) _ _ from h1)) h2

theorem shS_cht (hT : 0 < T) : Cht (shS T) where
  cont := shS_cont hT.le
  inj := by
    intro p hp q hq e
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe z =>
      induction q using OnePoint.rec with
      | infty => exact absurd e (OnePoint.coe_ne_infty _)
      | coe w => exact congrArg pt (Sh_inj hT.le (N6_3Fin.closure_half_coe hp) (N6_3Fin.closure_half_coe hq) (OnePoint.coe_injective e))
  up := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ((Sh_pos hT (le_of_lt hz)).1 hz).1, rfl⟩
  diff := fun z hz => ((Sh_diff hT.le hz).differentiableWithinAt : DifferentiableWithinAt ℂ (Sh T) H z)

/-! ### Real points in the coordinates `w` -/

/-- A point of the exterior with a real value of size at least `1` is real. -/
theorem R_real {x : ℝ} (hx : 1 ≤ |x|) : (R x).im = 0 := by
  have hm := R_mem (z := (x : ℂ)) (by simp)
  have hJ := J_R (x : ℂ)
  have h1 : ¬ 0 < (J (R x)).im := by rw [hJ]; simp
  rw [J_pos hm] at h1
  by_contra h2
  have h3 : 0 < (R (x : ℂ)).im := lt_of_le_of_ne hm.2 (Ne.symm h2)
  have h4 : ‖R (x : ℂ)‖ = 1 := le_antisymm (not_lt.1 fun h => h1 ⟨h, h3⟩) hm.1
  have h5 : (J (R x)).re = (R (x : ℂ)).re := by
    unfold J
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq, h4]
    ring
  rw [hJ, Complex.ofReal_re] at h5
  have h6 := Complex.sq_norm (R (x : ℂ))
  rw [Complex.normSq_apply, h4, ← h5] at h6
  have h7 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  nlinarith

/-- Real points `w` have real values, of size at least `1`. -/
theorem J_real {y : ℝ} (hy : 1 ≤ |y|) : ∃ x : ℝ, 1 ≤ |x| ∧ J (y : ℂ) = x := by
  have h0 : y ≠ 0 := by rintro rfl; norm_num at hy
  refine ⟨(y + y⁻¹) / 2, ?_, by unfold J; push_cast; ring⟩
  have h2 : |(y + y⁻¹) / 2| = (|y| + |y|⁻¹) / 2 := by
    rcases h0.lt_or_gt with h | h
    · rw [abs_of_neg h, abs_of_neg (by have := inv_lt_zero.2 h; linarith), inv_neg]; ring
    · rw [abs_of_pos h, abs_of_pos (by have := inv_pos.2 h; linarith)]
  rw [h2]
  have h3 : 0 < |y| := by linarith
  have h4 : |y| * |y|⁻¹ = 1 := mul_inv_cancel₀ h3.ne'
  nlinarith [sq_nonneg (|y| - 1), inv_pos.2 h3]

/-- In the open cut the points `w` have a positive height. -/
theorem R_cut {x : ℝ} (hx : |x| < 1) : 0 < (R x).im := by
  have hm := R_mem (z := (x : ℂ)) (by simp)
  refine lt_of_le_of_ne hm.2 fun e => ?_
  have h1 : (R (x : ℂ)) = ((R (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [← e])
  have h2 : 1 ≤ |(R (x : ℂ)).re| := by
    have := hm.1; rwa [h1, Complex.norm_real, Real.norm_eq_abs] at this
  obtain ⟨y, hy, hy'⟩ := J_real h2
  rw [← h1, J_R] at hy'
  rw [Complex.ofReal_injective hy'] at hx
  linarith

theorem Sh_cut (hT : 0 < T) {x : ℝ} (hx : |x| < 1) : 0 < (Sh T x).im := by
  have hm := R_mem (z := (x : ℂ)) (by simp)
  have hg := grow hT.le hm
  refine (J_pos hg.1).2 ⟨?_, ?_⟩
  · rw [hg.2]; nlinarith [hm.1, Real.one_lt_exp_iff.2 hT]
  · rw [Complex.im_ofReal_mul]; exact mul_pos (Real.exp_pos _) (R_cut hx)

theorem Sh_bank (hT : 0 ≤ T) {x : ℝ} (hx : 1 ≤ |x|) : ∃ y : ℝ, 1 ≤ |y| ∧ Sh T x = y := by
  have hm := R_mem (z := (x : ℂ)) (by simp)
  have h1 : (R (x : ℂ)) = ((R (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [R_real hx])
  have h2 : 1 ≤ |(R (x : ℂ)).re| := by
    have := hm.1; rwa [h1, Complex.norm_real, Real.norm_eq_abs] at this
  have h3 : (Real.exp T : ℂ) * R x = ((Real.exp T * (R (x : ℂ)).re : ℝ) : ℂ) := by rw [Complex.ofReal_mul, ← h1]
  unfold Sh
  rw [h3]
  refine J_real ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [Real.one_le_exp hT]

/-- **The shifted embedding.** -/
theorem Cap.shift {m : SphereMap} (h : Cap m) (hT : 0 < T) : Cap (m ∘ shS T) where
  cht := h.cht.comp (shS_cht hT)
  cut x hx := h.cht.up ⟨_, Sh_cut hT hx, rfl⟩
  bank x hx := by
    obtain ⟨y, hy, e⟩ := Sh_bank hT.le hx
    show m (pt (Sh T x)) ∉ half
    rw [e]; exact h.bank y hy
  top := h.top

/-- The image of the shift. -/
theorem shS_image (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ shS T '' closure half ↔ Real.exp T ≤ ‖R z‖ := by
  rw [← Sh_image hT hz]
  constructor
  · rintro ⟨p, hp, e⟩
    induction p using OnePoint.rec with
    | infty => exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe w => exact ⟨w, N6_3Fin.closure_half_coe hp, OnePoint.coe_injective e⟩
  · rintro ⟨w, hw, e⟩
    exact ⟨pt w, closed_pt hw, congrArg pt e⟩

/-- On the unit circle `J` is the real part. -/
theorem J_unit {w : ℂ} (h : ‖w‖ = 1) : J w = (w.re : ℂ) := by
  have h1 : w⁻¹ = (starRingEnd ℂ) w := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp
  unfold J
  rw [h1, Complex.add_conj]; push_cast; ring

theorem R_unit {x : ℝ} (hx : |x| ≤ 1) : ‖R x‖ = 1 := by
  have hm := R_mem (z := (x : ℂ)) (by simp)
  rcases hx.lt_or_eq with h | h
  · refine le_antisymm (not_lt.1 fun h1 => ?_) hm.1
    have := (J_pos hm).2 ⟨h1, R_cut h⟩
    rw [J_R] at this; simp at this
  · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · have h1 : R (J 1) = 1 := R_J ⟨by simp, by simp⟩
      rw [show J 1 = 1 by unfold J; norm_num] at h1
      simp [h1]
    · have h1 : R (J (-1)) = -1 := R_J ⟨by simp, by simp⟩
      rw [show J (-1) = -1 by unfold J; norm_num] at h1
      simp [h1]

/-- The image of the cut of the shift. -/
theorem shS_ct (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ shS T '' Ct ↔ ‖R z‖ = Real.exp T := by
  have hE := Real.exp_pos T
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    have e' : Sh T x = z := OnePoint.coe_injective e
    rw [← e', R_Sh hT (by simp), (grow hT (R_mem (by simp))).2, R_unit (abs_le.2 hx), mul_one]
  · intro h
    have hm := R_mem hz
    set w : ℂ := ((Real.exp T)⁻¹ : ℝ) * R z with hw
    have h1 : ‖w‖ = 1 := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hE).le, h, inv_mul_cancel₀ hE.ne']
    have h2 : w ∈ Ex := ⟨h1.ge, by rw [hw, Complex.im_ofReal_mul]; exact mul_nonneg (inv_pos.2 hE).le hm.2⟩
    refine ⟨_, ⟨w.re, abs_le.1 (h1 ▸ Complex.abs_re_le_norm w), rfl⟩, congrArg pt ?_⟩
    show J (Real.exp T * R (w.re : ℂ)) = z
    rw [← J_unit h1, R_J h2, hw, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hE.ne', Complex.ofReal_one, one_mul, J_R]

/-- The points of the gate are near the cut. -/
theorem J_near {w : ℂ} (h : w ∈ Ex) : ∃ q : ℝ, |q| ≤ 1 ∧ ‖J w - q‖ ≤ ‖w‖ - 1 := by
  have h0 : 0 < ‖w‖ := by linarith [h.1]
  set s : ℝ := ‖w‖ with hs
  set o : ℂ := ((s⁻¹ : ℝ) : ℂ) * w with ho
  clear_value o
  have h1 : ‖o‖ = 1 := by rw [ho, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h0).le, inv_mul_cancel₀ h0.ne']
  have h2 : w = (s : ℂ) * o := by rw [ho, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_mul]
  refine ⟨o.re, h1 ▸ Complex.abs_re_le_norm o, ?_⟩
  rw [← J_unit h1]
  have h3 : J w - J o = (((s - 1 : ℝ) : ℂ) * o + ((s⁻¹ - 1 : ℝ) : ℂ) * o⁻¹) / 2 := by
    unfold J; rw [h2, mul_inv]; push_cast; ring
  have h4 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.1
  have h5 : 0 < s⁻¹ := inv_pos.2 h0
  have h6 : s * s⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  rw [h3, norm_div, Complex.norm_two]
  have h7 := norm_add_le (((s - 1 : ℝ) : ℂ) * o) (((s⁻¹ - 1 : ℝ) : ℂ) * o⁻¹)
  rw [norm_mul, norm_mul, norm_inv, h1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [h.1]),
    Real.norm_of_nonpos (by linarith)] at h7
  have h8 : 1 - s⁻¹ ≤ s - 1 := by nlinarith [sq_nonneg (s - 1), h.1]
  simp only [inv_one, mul_one] at h7
  linarith

end IGBlueprint.Lib.N14_1FinTrcFwd
