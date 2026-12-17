import IGBlueprint.Lib.N30_1MobiusCollar

/-! Small Möbius collars both stay within a prescribed neighborhood and cover a relative
neighborhood along their boundary circle. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1CollarSizing

open N30_1MobiusCollar

/-- Shrinking the Möbius parameter shrinks the entire closed half-disk image. -/
theorem dist_collarMap_le {a p : ℂ} {c : ℝ} (hc : |c| ≤ 1 / 2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : dist (collarMap a p c z) p ≤ 4 * ‖p - a‖ * |c| := by
  let u := I * (c : ℂ) * z
  have hu : ‖u‖ ≤ |c| := by
    dsimp [u]
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) (mem_closedBall_zero_iff.mp hz)
  have hlow : (1 / 2 : ℝ) ≤ ‖1 - u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at h
    linarith
  have hden : 0 < ‖1 - u‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hlow
  have hEq : collarMap a p c z - p = (p - a) * (2 * u / (1 - u)) := by
    change a + (p - a) * ((1 + u) / (1 - u)) - p = _
    field_simp [norm_pos_iff.mp hden]
    ring
  rw [dist_eq_norm, hEq, norm_mul, norm_div, norm_mul, Complex.norm_two]
  have hRat : 2 * ‖u‖ / ‖1 - u‖ ≤ 4 * |c| := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlow (abs_nonneg c)]
  exact (mul_le_mul_of_nonneg_left hRat (norm_nonneg (p - a))).trans (by ring_nf; rfl)

private def collarParam (a p : ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  (w - p) / (I * (c : ℂ) * (w + p - 2 * a))

private theorem continuousAt_collarParam {a p : ℂ} {c : ℝ} (hc0 : c ≠ 0) (hp : p ≠ a) :
    ContinuousAt (collarParam a p c) p := by
  have hne : p + p - 2 * a ≠ 0 := by
    rw [show p + p - 2 * a = 2 * (p - a) by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
  exact (continuous_id.sub continuous_const).continuousAt.div
    (continuous_const.mul ((continuous_id.add continuous_const).sub continuous_const)).continuousAt
    (mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hc0)) hne)

private theorem collarMap_collarParam {a p w : ℂ} {c : ℝ} (hc0 : c ≠ 0) (hp : p ≠ a)
    (hw : w + p - 2 * a ≠ 0) : collarMap a p c (collarParam a p c w) = w := by
  have hIc : I * (c : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hc0)
  have hpc : p - a ≠ 0 := sub_ne_zero.mpr hp
  have hEq : I * (c : ℂ) * collarParam a p c w = (w - p) / (w + p - 2 * a) := by
    unfold collarParam
    field_simp [hIc, hw, I_ne_zero, ofReal_ne_zero.mpr hc0]
  rw [collarMap, hEq]
  have hb : 1 - (w - p) / (w + p - 2 * a) = (2 * (p - a)) / (w + p - 2 * a) := by
    field_simp [hw]
    ring
  have ha : 1 + (w - p) / (w + p - 2 * a) = (2 * (w - a)) / (w + p - 2 * a) := by
    field_simp [hw]
    ring
  rw [ha, hb, div_div_div_cancel_right₀ hw]
  field_simp [hpc]
  ring

/-- The diameter of the model half-disk maps onto a neighborhood of `p` relative to its
circle. This supplies the relatively open sets used in the finite collar cover. -/
theorem exists_ball_inter_sphere_subset_image_diameter {a p : ℂ} {c : ℝ}
    (hc : |c| < 1) (hc0 : c ≠ 0) (hp : p ≠ a) :
    ∃ δ > 0, ball p δ ∩ sphere a ‖p - a‖ ⊆ collarMap a p c '' arc N30_1Arc.u₀ := by
  have h0 : collarParam a p c p = 0 := by simp [collarParam]
  have hb : ∀ᶠ w in 𝓝 p, collarParam a p c w ∈ ball (0 : ℂ) 1 := by
    apply (continuousAt_collarParam hc0 hp).preimage_mem_nhds
    rw [h0]
    exact ball_mem_nhds _ one_pos
  have hne : p + p - 2 * a ≠ 0 := by
    rw [show p + p - 2 * a = 2 * (p - a) by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
  have hc' : Continuous (fun w : ℂ => w + p - 2 * a) := (continuous_id.add continuous_const).sub
    continuous_const
  have hden : ∀ᶠ w in 𝓝 p, w + p - 2 * a ≠ 0 :=
    hc'.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨δ, hδ, hgood⟩ := Metric.mem_nhds_iff.mp (hb.and hden)
  refine ⟨δ, hδ, ?_⟩
  rintro w ⟨hw, hs⟩
  obtain ⟨hz, hw0⟩ := hgood hw
  set z := collarParam a p c w
  have hzw : collarMap a p c z = w := collarMap_collarParam hc0 hp hw0
  have hnorm : ‖collarMap a p c z - a‖ = ‖p - a‖ := by
    rw [hzw, ← dist_eq_norm]
    exact mem_sphere.mp hs
  have him : z.im = 0 := (mul_eq_zero.mp
    ((side_collarMap hc hp (ball_subset_closedBall hz)).2.1.mp hnorm)).resolve_left hc0
  refine ⟨z, ?_, hzw⟩
  let t := (z.re + 1) / 2
  have hzr : |z.re| ≤ ‖z‖ := abs_re_le_norm z
  have hzn := mem_ball_zero_iff.mp hz
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · dsimp [t]; linarith [(abs_le.mp hzr).1]
  · dsimp [t]; linarith [(abs_le.mp hzr).2]
  · apply Complex.ext
    · simp [N30_1Arc.u₀, t]; ring
    · simp [N30_1Arc.u₀, him]

end IGBlueprint.Lib.N30_1CollarSizing
