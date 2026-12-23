import IGBlueprint.Lib.N49_2FinPro

/-!
# Node 49.2, step `SmallStep`: the cuts at small times

`flow_near`: in a short time the flow moves a point which is not near the driver only a little. `inv_near`: so the inverse map at a small time
takes the points near the driver to points near the start. `smallStep`: the domains exhaust the half-plane and the marked points tend to 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_1Fin (Ur Cu cis_add cis_ne cis_mul_neg)

variable {W : Angle} {T : ℝ≥0} {z w₀ : ℂ} {y : ℝ → ℂ} {δ : ℝ}

theorem speed_le {c : ℝ} (hz : ‖z‖ ≤ 1) (hd : δ/4 ≤ ‖z - cis c‖) (hδ : 0 < δ) : ‖z * radQ (z * cis (-c))‖ ≤ 8/δ := by
  have h1 : ‖1 - z * cis (-c)‖ = ‖z - cis c‖ := by
    have : 1 - z * cis (-c) = -(cis (-c)) * (z - cis c) := by
      have := cis_mul_neg c
      linear_combination -this
    rw [this, norm_mul, norm_neg, norm_cis, one_mul]
  have h2 : ‖1 + z * cis (-c)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_cis, mul_one]; linarith
  unfold radQ
  rw [norm_mul, norm_div, h1]
  have h0 : 0 < ‖z - cis c‖ := by linarith [show 0 < δ/4 by positivity]
  calc ‖z‖ * (‖1 + z * cis (-c)‖ / ‖z - cis c‖) ≤ 1 * (2 / (δ/4)) := by gcongr
    _ = 8/δ := by field_simp; norm_num

/-- **A short flow.** -/
theorem flow_near (h : DiskSol W T z y) (hδ : 0 < δ) (hW : ∀ s ≤ T, ‖cis (W s) - w₀‖ ≤ δ/4) (hz : δ ≤ ‖z - w₀‖) (hT : (T:ℝ) < δ^2/16) :
    ∀ s ∈ Icc 0 (T:ℝ), ‖y s - z‖ < δ/2 := by
  obtain ⟨h0, hD, hder⟩ := h
  have hcy : ContinuousOn y (Icc 0 (T:ℝ)) := fun s hs => (hder s hs).continuousWithinAt
  by_contra hn
  push Not at hn
  obtain ⟨s₁, hs₁, h1⟩ := hn
  have hcS : IsCompact (Icc 0 (T:ℝ) ∩ (fun s => ‖y s - z‖) ⁻¹' Ici (δ/2)) :=
    isCompact_Icc.of_isClosed_subset ((hcy.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s₀, ⟨hs₀, h2⟩, hmin⟩ := hcS.exists_isLeast ⟨s₁, hs₁, h1⟩
  have h2 : δ/2 ≤ ‖y s₀ - z‖ := h2
  have hlt : ∀ s ∈ Ico 0 s₀, ‖y s - z‖ < δ/2 := fun s hs => by
    by_contra h'
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hs₀.2⟩, not_lt.1 h'⟩) (not_le.2 hs.2)
  have hsub : Icc 0 s₀ ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc_right hs₀.2
  have hb : ∀ s ∈ Ico 0 s₀, ‖y s * radQ (y s * cis (-W s.toNNReal))‖ ≤ 8/δ := fun s hs => by
    have hsT : s ∈ Icc 0 (T:ℝ) := hsub ⟨hs.1, hs.2.le⟩
    refine speed_le (mem_ball_zero_iff.1 (hD hsT)).le ?_ hδ
    have a1 := hW s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hsT.2)
    have a2 := hlt s hs
    have a3 : ‖z - w₀‖ ≤ ‖y s - z‖ + ‖y s - cis (W s.toNNReal)‖ + ‖cis (W s.toNNReal) - w₀‖ := by
      rw [show z - w₀ = -(y s - z) + (y s - cis (W s.toNNReal)) + (cis (W s.toNNReal) - w₀) by ring]
      refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
      rw [norm_neg]
    linarith
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (f := y) (a := 0) (b := s₀) (C := 8/δ)
    (fun s hs => (hder s (hsub hs)).mono hsub) hb s₀ ⟨hs₀.1, le_rfl⟩
  rw [h0, sub_zero] at h3
  have h4 : 8/δ * s₀ < δ/2 := by
    have : 8/δ * s₀ ≤ 8/δ * T := by gcongr; exact hs₀.2
    refine this.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ]
    nlinarith
  linarith

/-- **The inverse map at a small time**: points near the driver go to points near the start. -/
theorem inv_near (hW : Continuous W) (hg : ∀ t, diskGenerated W t) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℝ≥0), ∀ ζ ∈ closure D, ‖ζ - cis (W 0)‖ < δ/4 → ‖radialInv W t ζ - cis (W 0)‖ ≤ δ := by
  have hc : Continuous fun t => cis (W t) := by
    have : Continuous fun x : ℝ => cis x := by unfold cis; fun_prop
    exact this.comp hW
  have h2 : {t | ‖cis (W t) - cis (W 0)‖ < δ/4} ∈ 𝓝 (0:ℝ≥0) := by
    have := hc.continuousAt (x := 0) (Metric.ball_mem_nhds _ (show 0 < δ/4 by positivity))
    simpa only [mem_map, mem_preimage, Metric.mem_ball, dist_eq_norm, preimage] using this
  obtain ⟨t₀, ht₀, h3⟩ := (NNReal.nhds_zero_basis.mem_iff).1 h2
  have h4 : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t:ℝ) < δ^2/16 := by
    have : ContinuousAt (fun t : ℝ≥0 => (t:ℝ)) 0 := NNReal.continuous_coe.continuousAt
    exact this.eventually (Iio_mem_nhds (show ((0:ℝ≥0):ℝ) < δ^2/16 by simp only [NNReal.coe_zero]; positivity))
  filter_upwards [Iio_mem_nhds ht₀, h4] with t ht ht'
  have key : ∀ ζ ∈ D, ‖ζ - cis (W 0)‖ < δ/4 → ‖radialInv W t ζ - cis (W 0)‖ ≤ δ := fun ζ hζ hn => by
    by_contra h'
    obtain ⟨⟨y, hy⟩, he⟩ : radialInv W t ζ ∈ radialDomain W t ∧ radialMap W t (radialInv W t ζ) = ζ :=
      ⟨N20_2.radialInv_mem (hg t) hζ, N20_2.radialMap_radialInv (hg t) hζ⟩
    have h5 := flow_near hy hδ (fun s hs => (h3 (hs.trans_lt ht)).le) (not_le.1 h').le ht' t ⟨t.2, le_rfl⟩
    rw [← radialMap_eq hy, he] at h5
    have h6 := norm_sub_le_norm_sub_add_norm_sub (radialInv W t ζ) ζ (cis (W 0))
    rw [norm_sub_rev (radialInv W t ζ) ζ] at h6
    have h7 := not_le.1 h'
    linarith
  intro ζ hζ hn
  have h5 : ζ ∈ closure (D ∩ Metric.ball (cis (W 0)) (δ/4)) :=
    mem_closure_iff_nhds.2 fun O hO => by
      obtain ⟨p, hp, hp'⟩ := mem_closure_iff_nhds.1 hζ _ (inter_mem hO (Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hn)))
      exact ⟨p, hp.1, hp', hp.2⟩
  have h6 := (((hg t).1 ζ hζ).mono (inter_subset_left.trans subset_closure)).mem_closure_image h5
  have h7 : closure (radialInv W t '' (D ∩ Metric.ball (cis (W 0)) (δ/4))) ⊆ Metric.closedBall (cis (W 0)) δ := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact mem_closedBall_iff_norm.2 (key p hp (mem_ball_iff_norm.1 hp'))
  exact mem_closedBall_iff_norm.1 (h7 h6)

variable {s : Side} {q : ℂ} {r : Radial}

theorem dth_start (hq : q ∈ H) : diskToHalf q (pt (cis (2 * q.arg))) = pt 0 := by
  rw [← N47_2Fin.roundIn_zero hq]
  exact (N47_2Fin.dth_roundIn hq N17_2Chart.pt_zero_mem).2

/-- The points which tend to the start. -/
theorem tend_start (h : FineR s q r) (hq : q ∈ H) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop (𝓝 0)) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ closure D)
    (hl : Tendsto ζ atTop (𝓝 (cis (r.W 0)))) : Tendsto (fun n => diskToHalf q (pt (r.inv (T n) (ζ n)))) atTop (𝓝 (pt 0)) := by
  have h1 : Tendsto (fun n => r.inv (T n) (ζ n)) atTop (𝓝 (cis (r.W 0))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hT.eventually (inv_near h.cW h.gen (half_pos hε)), Metric.tendsto_nhds.1 hl (ε/2/4) (by positivity)] with n h2 h3
    have := h2 _ (hζ n) (by rwa [dist_eq_norm] at h3)
    rw [dist_eq_norm]
    exact this.trans_lt (half_lt_self hε)
  have h2 := (((N59_2Fin.continuous_diskToHalf q hq).comp OnePoint.continuous_coe).tendsto (cis (r.W 0))).comp h1
  have e : diskToHalf q (pt (cis (r.W 0))) = pt 0 := by rw [h.start]; exact dth_start hq
  rw [← e]; exact h2

/-- **The step `SmallStep`.** -/
theorem smallStep : SmallStep := by
  intro s q r hq h T hT
  have hw := h.whole
  have ht0 : r.tip 0 = cis (r.W 0) := N20_2.radialTip_time_zero (h.gen 0)
  have hc : Continuous fun z : ℂ => diskToHalf q (pt z) := (N59_2Fin.continuous_diskToHalf q hq).comp OnePoint.continuous_coe
  constructor
  · intro O hO
    have e : diskToHalf q (pt (r.tip 0)) = pt 0 := by rw [ht0, h.start]; exact dth_start hq
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (x := r.tip 0) (show O ∈ 𝓝 (diskToHalf q (pt (r.tip 0))) by rw [e]; exact hO))
    have hδ : 0 < min (ε/4) (1/2) := by positivity
    filter_upwards [hT.eventually (dom_small hw hδ ((min_le_right _ _).trans_lt (by norm_num)))] with n hn
    rintro y ⟨hy, hyU⟩
    obtain ⟨z, hz, rfl⟩ := (N49_1Fin.toHalf_D hq).symm.subset hy
    refine h1 (mem_ball_iff_norm.2 ?_)
    by_contra h2
    refine hyU ⟨pt z, ⟨z, hn z hz ?_, rfl⟩, rfl⟩
    have := min_le_left (ε/4) (1/2)
    linarith [not_lt.1 h2]
  · intro hs
    have C : ∀ n, Cu (⟨q, r, ix s, T n⟩ : OneCut) := fun n => h.cu hq (hs n)
    have hcis : Continuous fun x : ℝ => cis x := by unfold cis; fun_prop
    have hV : cis (r.V (ix s) 0) = cis (r.W 0) := by
      have : r.V (ix s) 0 = r.W 0 + s.select (2*π) 0 := by
        rw [h.mark, h.start, show cotInt (gq (ix s) r) 0 = 0 from intervalIntegral.integral_same]; ring
      rw [this, cis_add]
      cases s
      · show _ * cis (2*π) = _; rw [N49_1Fin.cis_two_pi, mul_one]
      · show _ * cis 0 = _; rw [show cis 0 = 1 by unfold cis; simp, mul_one]
    constructor
    · have e : ∀ n, (⟨q, r, ix s, T n⟩ : OneCut).f (pt 0) = diskToHalf q (pt (r.inv (T n) (cis (r.W (T n))))) := fun n => by
        show diskToHalf q (atInfinity (r.inv (T n)) ((⟨q, r, ix s, T n⟩ : OneCut).F (pt 0))) = _
        rw [(C n).F_zero]; rfl
      simp only [e]
      exact tend_start h hq hT (fun n => RadSew.mem_closure_D_cis _) (((hcis.comp h.cW).tendsto 0).comp hT)
    · have e : ∀ n, (⟨q, r, ix s, T n⟩ : OneCut).f pole = diskToHalf q (pt (r.inv (T n) (cis (r.V (ix s) (T n))))) := fun n => by
        show diskToHalf q (atInfinity (r.inv (T n)) ((⟨q, r, ix s, T n⟩ : OneCut).F pole)) = _
        rw [(C n).F_pole]; rfl
      simp only [e]
      refine tend_start h hq hT (fun n => RadSew.mem_closure_D_cis _) ?_
      rw [← hV]
      exact ((hcis.comp (h.cV _)).tendsto 0).comp hT

end IGBlueprint.Lib.N49_2Fin
