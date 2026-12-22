import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem side_component {a : Passage} {s : ℝ} {K V : Set ℂ} {F : Flattening}
    (h : F.straight a s) (ho : IsOpen V) (hs : a.pos s ∈ V)
    (hk : IsClosed K) (hr : ∀ z ∈ V, z ∈ K ↔ (F.F z).im = 0)
    {D : Set ℂ} (hd : V ⊆ closure D) :
    ∃ b ∈ D, b ∈ V ∩ Kᶜ ∧ a.pos s ∈ closure (connectedComponentIn (V ∩ Kᶜ) b) ∧
      ∀ z ∈ connectedComponentIn (V ∩ Kᶜ) b, 0 < (F.F z).im := by
  have h0 : F.F (a.pos s) = 0 := h.2.1
  have hFV : IsOpen (F.F '' V) := F.F.isOpenMap V ho
  have h0V : (0 : ℂ) ∈ F.F '' V := ⟨a.pos s, hs, h0⟩
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hFV 0 h0V
  set Hd : Set ℂ := ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im} with hHd
  set W : Set ℂ := F.F ⁻¹' Hd with hW
  have hWo : IsOpen W :=
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).preimage F.F.continuous
  have hWV : W ⊆ V := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hball hw.1
    exact F.F.injective hvw ▸ hv
  have hWK : W ⊆ V ∩ Kᶜ := by
    intro w hw
    refine ⟨hWV hw, fun hwK => ?_⟩
    exact absurd ((hr w (hWV hw)).1 hwK) (ne_of_gt hw.2)
  have hWimg : W = F.F.symm '' Hd := by
    rw [hW]
    exact (F.F.image_symm_eq_preimage Hd).symm
  have hconv : Convex ℝ Hd := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hWp : IsPreconnected W := by
    rw [hWimg]
    exact hconv.isPreconnected.image _ F.F.symm.continuous.continuousOn
  have h0cl : (0 : ℂ) ∈ closure Hd := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t : ℝ := min ε r / 2 with ht
    have ht0 : 0 < t := by have := lt_min hε hr0; positivity
    have htm : t < min ε r := half_lt_self (lt_min hε hr0)
    have hnorm : ‖(t : ℂ) * Complex.I‖ = t := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    refine ⟨(t : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, hnorm]
      exact htm.trans_le (min_le_right _ _)
    · simpa using ht0
    · rw [dist_zero_left, hnorm]
      exact htm.trans_le (min_le_left _ _)
  have hcl : a.pos s ∈ closure W := by
    have h1 : F.F.symm 0 ∈ closure (F.F.symm '' Hd) :=
      image_closure_subset_closure_image F.F.symm.continuous (mem_image_of_mem _ h0cl)
    rw [← hWimg] at h1
    have h2 : F.F.symm 0 = a.pos s := by rw [← h0, F.F.symm_apply_apply]
    rwa [h2] at h1
  have hWne : W.Nonempty := closure_nonempty_iff.1 ⟨_, hcl⟩
  obtain ⟨w, hw⟩ := hWne
  obtain ⟨b, hbW, hbD⟩ := mem_closure_iff.1 (hd (hWV hw)) W hWo hw
  have hWC : W ⊆ connectedComponentIn (V ∩ Kᶜ) b :=
    hWp.subset_connectedComponentIn hbW hWK
  refine ⟨b, hbD, hWK hbW, closure_mono hWC hcl, fun z hz => ?_⟩
  by_contra hneg
  rw [not_lt] at hneg
  have hcont : ContinuousOn (fun u => (F.F u).im) (connectedComponentIn (V ∩ Kᶜ) b) :=
    (Complex.continuous_im.comp F.F.continuous).continuousOn
  have hmem : (0 : ℝ) ∈ Icc (F.F z).im (F.F b).im := ⟨hneg, le_of_lt hbW.2⟩
  obtain ⟨u, huC, hu0⟩ := isPreconnected_connectedComponentIn.intermediate_value hz
    (mem_connectedComponentIn (hWK hbW)) hcont hmem
  have huV := connectedComponentIn_subset _ _ huC
  exact huV.2 ((hr u huV.1).2 hu0)

end IGBlueprint.Lib.N27_3

