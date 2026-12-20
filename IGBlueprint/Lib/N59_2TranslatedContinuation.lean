import IGBlueprint.Lib.N59_2CommonCorridor

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A finite compact continuation in the closed half-plane can be
translated a small positive height into a prescribed open common
neighborhood, keeping its initial point in a smaller open collar.
Translation preserves its original injective parametrization. -/
theorem translate_continuation_into_half {w : ℝ→ℂ} {s t : ℝ}
    (hwc : ContinuousOn w (Icc s t)) (hst : s≤t)
    (hH : MapsTo w (Icc s t) Hbar)
    {O Q : Set ℂ} (hO : IsOpen O) (hQ : IsOpen Q)
    (hOmap : MapsTo w (Icc s t) O) (hQ0 : w s∈Q) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ MapsTo (fun a => w a+(δ:ℂ)*I) (Icc s t) (O∩H) ∧
      w s+(δ:ℂ)*I∈Q := by
  let C := w '' Icc s t
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn hwc
  obtain ⟨d,hd,hdO⟩ := hC.exists_cthickening_subset_open hO (image_subset_iff.2 hOmap)
  obtain ⟨r,hr,hrQ⟩ := Metric.mem_nhds_iff.1 (hQ.mem_nhds hQ0)
  let δ := min (min d r) 1/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδd : δ≤d := by dsimp [δ]; linarith [min_le_left (min d r) 1,min_le_left d r]
  have hδr : δ<r := by dsimp [δ]; linarith [min_le_left (min d r) 1,min_le_right d r]
  have hδ1 : δ≤1 := by dsimp [δ]; linarith [min_le_right (min d r) 1]
  have hdist (a : ℝ) : dist (w a+(δ:ℂ)*I) (w a)=δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  refine ⟨δ,hδ,hδ1,?_,hrQ (by rw [mem_ball,hdist]; exact hδr)⟩
  intro a ha
  refine ⟨hdO (Metric.mem_cthickening_of_dist_le _ (w a) d C (mem_image_of_mem _ ha) ?_),?_⟩
  · rw [hdist]
    exact hδd
  · change 0<(w a+(δ:ℂ)*I).im
    simpa only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
      using add_pos_of_nonneg_of_pos (hH ha) hδ

/-- A short positive translation stays far out when its original
endpoint has a unit margin beyond the required ball. -/
theorem translated_far_endpoint {z : ℂ} {R δ : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1)
    (hfar : R+1<‖z‖) : R<‖z+(δ:ℂ)*I‖ := by
  have hh := norm_sub_norm_le z (z+(δ:ℂ)*I)
  rw [show z-(z+(δ:ℂ)*I)= -((δ:ℂ)*I) by ring,norm_neg,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg hδ] at hh
  linarith

end IGBlueprint.Lib.N59_2
