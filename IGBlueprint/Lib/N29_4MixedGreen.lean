import IGBlueprint.Lib.N29_4UniformDiagonal

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A remote Green kernel is controlled by the ratio of the nearer
point's norm to the remote point's norm. -/
theorem greenH_remote_bound {z y : ℂ} (hz : z ≠ 0) (h : 2*‖y‖ ≤ ‖z‖) :
    |QuantumZipper.greenH z y| ≤ 4*‖y‖/‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hlog (v : ℂ) (hv : ‖v‖ = ‖y‖) :
      |Real.log ‖1+(-v/z)‖| ≤ 2*‖y‖/‖z‖ := by
    have hδ : ‖-v/z‖ ≤ 1/2 := by
      rw [norm_div,norm_neg,hv,div_le_iff₀ hn]
      linarith
    have h1 := norm_log_one_add_half_le_self hδ
    have h2 := abs_re_le_norm (log (1+(-v/z)))
    rw [log_re] at h2
    refine h2.trans (h1.trans ?_)
    rw [norm_div,norm_neg,hv]
    have h3 : 0 ≤ ‖y‖/‖z‖ := by positivity
    rw [show 2*‖y‖/‖z‖ = 2*(‖y‖/‖z‖) by ring]; linarith
  have hne (v : ℂ) (hv : ‖v‖ = ‖y‖) : 1+(-v/z) ≠ 0 := by
    intro he
    have he' : -v/z = -1 := by linear_combination he
    have hδ : ‖-v/z‖ ≤ 1/2 := by
      rw [norm_div,norm_neg,hv,div_le_iff₀ hn]; linarith
    rw [he',norm_neg,norm_one] at hδ
    norm_num at hδ
  have hsplit (v : ℂ) (hv : ‖v‖ = ‖y‖) :
      Real.log ‖z-v‖ = Real.log ‖z‖+Real.log ‖1+(-v/z)‖ := by
    rw [show z-v = z*(1+(-v/z)) by field_simp; ring,norm_mul,Real.log_mul (norm_ne_zero_iff.2 hz)
      (norm_ne_zero_iff.2 (hne v hv))]
  unfold QuantumZipper.greenH
  rw [hsplit _ (norm_conj _),hsplit _ rfl,show Real.log ‖z‖+Real.log ‖1+(-conj y/z)‖-
    (Real.log ‖z‖+Real.log ‖1+(-y/z)‖) = Real.log ‖1+(-conj y/z)‖ + -Real.log ‖1+(-y/z)‖ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (hlog _ (norm_conj _)) (hlog _ rfl)).trans_eq (by ring)

/-- The mixed Green decrement has a uniform first-sine bound when the
nearer point is fixed high above the common hull. -/
theorem uniform_green_mixed {a : HalfPath} (ha : a.valid) (t : ℝ≥0)
    {R r s : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (hs : 8*R+2 < s) (hr : 8*R+4*s+2 < r) :
    |r*actualGreenDiff a t (r*I) (s*I)| ≤ 16*(s+R) := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  let z := (r : ℂ)*I
  let y := (s : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hyN : ‖y‖ = s := by simp [y,abs_of_pos hs0]
  have hzH : z ∈ H := by change 0 < z.im; simpa [z,mul_im] using hr0
  have hyH : y ∈ H := by change 0 < y.im; simpa [y,mul_im] using hs0
  have hz' : z ∈ a.exterior t := highBump_survives ha hR hK (show 8*R+2 < r by linarith) le_rfl (mem_closedBall_self zero_le_one)
  have hy' : y ∈ a.exterior t := highBump_survives ha hR hK hs le_rfl (mem_closedBall_self zero_le_one)
  have hg := actual_mapOut ha t
  have hK0 := prefix_hull ha t
  have hgz := hg.norm_sub_le_of_four_mul_le hK0 (x := 0) hR (by simpa using hK) hzH
    (by simpa [hzN] using (show 4*R ≤ r by linarith))
  have hgy := hg.norm_sub_le_of_four_mul_le hK0 (x := 0) hR (by simpa using hK) hyH
    (by simpa [hyN] using (show 4*R ≤ s by linarith))
  have h1 : r/2 ≤ ‖a.g t z‖ := by
    have h := norm_sub_norm_le z (a.g t z)
    rw [hzN,norm_sub_rev] at h
    linarith
  have h2 : ‖a.g t y‖ ≤ s+R := by
    have h := norm_sub_norm_le (a.g t y) y
    rw [hyN] at h
    linarith
  have hne : z ≠ y := by intro h; have hh := congrArg norm h; rw [hzN,hyN] at hh; linarith
  have hb := greenH_remote_bound (y := y) (norm_pos_iff.1 (by rw [hzN]; exact hr0))
    (by rw [hzN,hyN]; linarith)
  have hb' := greenH_remote_bound (z := a.g t z) (y := a.g t y)
    (norm_pos_iff.1 (by linarith)) (by linarith)
  change |r*actualGreenDiff a t z y| ≤ _
  rw [actualGreenDiff_eq ha t hz' hy' hne,abs_mul,abs_of_pos hr0,sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr0.le).trans ?_
  rw [abs_neg]
  have h3 : |QuantumZipper.greenH z y| ≤ 4*s/r := by simpa [hzN,hyN] using hb
  have h4 : |QuantumZipper.greenH (a.g t z) (a.g t y)| ≤ 8*(s+R)/r := by
    refine hb'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans ?_)
    rw [show 4*‖a.g t y‖/(r/2) = 8*‖a.g t y‖/r by ring]
    exact div_le_div_of_nonneg_right (by linarith) hr0.le
  calc
    r*(|QuantumZipper.greenH z y|+|QuantumZipper.greenH (a.g t z) (a.g t y)|) ≤
      r*(4*s/r+8*(s+R)/r) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hr0.le
    _ = 4*s+8*(s+R) := by field_simp
    _ ≤ 16*(s+R) := by linarith

/-- The actual regular mixed Green read converges to the lost imaginary
height of the nearer surviving point. -/
theorem actual_green_mixed_limit {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {s : ℝ}
    (hs : (s : ℂ)*I ∈ a.exterior t) :
    Tendsto (fun r : ℝ => r*actualGreenDiff a t (r*I) (s*I)) atTop
      (𝓝 (2*(((s : ℂ)*I).im-(a.g t (s*I)).im))) := by
  have h := actual_green_first ha t ((s : ℂ)*I)
  obtain ⟨R,hR,hK⟩ := bounded_prefix_radius ha t
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max (8*R+2) s)] with r hr
  have hz := highBump_survives ha hR hK (show 8*R+2 < r from (le_max_left _ _).trans_lt hr)
    (t := t) le_rfl (mem_closedBall_self zero_le_one)
  have hne : (r : ℂ)*I ≠ (s : ℂ)*I := by
    intro he
    have hh := congrArg im he
    simp [mul_im] at hh
    linarith [le_max_right (8*R+2) s]
  rw [actualGreenDiff_eq ha t hz hs hne]

end IGBlueprint.Lib.N29_4
