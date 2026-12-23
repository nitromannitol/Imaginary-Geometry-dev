import IGBlueprint.Lib.N11_3FinOrd
import IGBlueprint.Lib.N11_1RepConvWord

/-! # Node 11.3: matching banks near the gates give close initial laws in the gates

`cls_van`: the means of the two words are close in the gates, by `N11_1FinRail.mn_close`. The common part is the component
of the band which contains the gate. Its accesses match by the definition of `agrees` and are ordered by `order`. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Metric Function
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc
open IGBlueprint.Lib.N11_1FinDec (Van)

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_1RepNear

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ}

theorem real_cl (x : ℝ) : realPt x ∈ closure half \ half := by
  constructor
  · have h1 : (x : ℂ) ∈ closure H := by
      have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]; simp
    exact image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ h1)
  · rintro ⟨w, hw, e⟩
    have e' := pt_inj (show pt w = pt _ from e)
    have h3 : (0 : ℝ) < w.im := hw
    rw [e'] at h3
    simp at h3

/-- The open band around the gate in the common domain. -/
def Vb (P P' : Partition n) (i : Fin n) (R : ℝ) : Set ℂ :=
  {z ∈ Dc P P' | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}

theorem Vb_open (h : Pr P P' N B δ) (i : Fin n) : IsOpen (Vb P P' i R) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => inter_mem (h.duo.op.mem_nhds hz.1) ?_
  have h0 : z ≠ 0 := fun e => by
    have h1 : (0 : ℝ) < z.im := dm_H h.v.1 hz.1.1
    rw [e] at h1; exact lt_irrefl _ h1
  have hc : ContinuousAt (fun w : ℂ => |Real.log ‖w‖ - Real.log ‖gf P i rCenter‖|) z :=
    (((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
  exact hc.eventually (gt_mem_nhds hz.2)

/-- In the band the two domains are equal. -/
theorem band_dm (h : Pr P P' N B δ) (ha : P.d.region ∩ P.nearby R = P'.d.region ∩ P.nearby R) (i : Fin n) {z : ℂ}
    (hz : z ≠ 0) (hl : |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R) : z ∈ dm P.d ↔ z ∈ dm P'.d := by
  have h1 := interior_subset (band_int h.v i hz hl)
  have key : ∀ {d d' : ChordData}, d.good → d'.good → d.region ∩ P.nearby R = d'.region ∩ P.nearby R → z ∈ dm d →
      z ∈ dm d' := fun {d d'} hd hd' e hz => by
    have h2 : pt z ∈ d'.region := (e.subset ⟨pt_dm hd ▸ mem_image_of_mem _ hz, h1⟩).1
    rw [← pt_dm hd'] at h2
    obtain ⟨w, hw, e⟩ := h2
    rwa [← pt_inj e]
  exact ⟨key h.v.1 h.v'.1 ha, key h.v'.1 h.v.1 ha.symm⟩

theorem small_near (x : ℝ) {S : Set Sph} {f : SphereMap} (hf : ContinuousWithinAt f (closure half) (realPt x))
    (hS : S ∈ 𝓝 (f (realPt x))) : ∃ r > 0, ∀ z ∈ ball (x : ℂ) r ∩ H, f (pt z) ∈ S := by
  have h1 : Tendsto (fun z => f (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (f (realPt x))) :=
    hf.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (mem_image_of_mem _ hz)⟩)
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually hS)
  exact ⟨r, hr, h2⟩

/-- **An access of the band.** -/
theorem acc_band (h : Pr P P' N B δ) (ha : P.d.agrees P'.d (P.nearby R)) (i : Fin n) (hR : 0 < R) {p : ℂ} (hp0 : p ≠ 0)
    (hpR : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R) (𝒰 : Ultrafilter ℂ)
    (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[connectedComponentIn (Vb P P' i R) (gf P i rCenter)] p) {x y : ℝ}
    (hx : Tendsto (nc P.d) 𝒰 (𝓝 (x : ℂ))) (hy : Tendsto (nc P'.d) 𝒰 (𝓝 (y : ℂ))) :
    P.d.sameReading P'.d (realPt x) (realPt y) ∧
      ∃ γ, Acc (Dc P P') (nc P.d) (nc P'.d) (gf P i rCenter) γ x y := by
  set O := connectedComponentIn (Vb P P' i R) (gf P i rCenter) with hO
  have hOV : O ⊆ Vb P P' i R := connectedComponentIn_subset _ _
  have hmO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ O := h𝒰 self_mem_nhdsWithin
  have hcp : Tendsto (fun z : ℂ => z) 𝒰 (𝓝 p) := h𝒰.trans nhdsWithin_le_nhds
  have hc := f_cont h.v (realPt x) (real_cl x).1
  -- the image of the access
  have hlift : ∀ {t : ℝ} {M : ℂ → ℂ}, Tendsto M 𝒰 (𝓝 (t : ℂ)) → (∀ᶠ z in (𝒰 : Filter ℂ), M z ∈ H) →
      Tendsto (fun z => pt (M z)) 𝒰 (𝓝[half] (realPt t)) := fun hM hm =>
    tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.tendsto.comp hM, by
      filter_upwards [hm] with z hz using mem_image_of_mem _ hz⟩
  have hm1 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P.d z ∈ H := by
    filter_upwards [hmO] with z hz using nc_mem (hOV hz).1.1
  have hm2 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P'.d z ∈ H := by
    filter_upwards [hmO] with z hz using nc_mem (hOV hz).1.2
  have hfp : P.d.f (realPt x) = pt p := by
    have h1 := hc.tendsto.comp ((hlift hx hm1).mono_right (nhdsWithin_mono _ subset_closure))
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp hcp))
    filter_upwards [hmO] with z hz
    show pt z = P.d.f (pt (nc P.d z))
    rw [(fc_pt h.v.1 (nc_mem (hOV hz).1.1)).1, fc_nc (hOV hz).1.1]
  have hpZ := band_int h.v i hp0 hpR
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := ha.2.1 (realPt x) (real_cl x) (by rw [hfp]; exact interior_subset hpZ)
  have hinv : ∀ z ∈ Dc P P', InverseOn P'.d.f half (P.d.f (pt (nc P.d z))) = pt (nc P'.d z) := fun z hz => by
    have e1 : P.d.f (pt (nc P.d z)) = P'.d.f (pt (nc P'.d z)) := by
      rw [(fc_pt h.v.1 (nc_mem hz.1)).1, fc_nc hz.1, (fc_pt h.v'.1 (nc_mem hz.2)).1, fc_nc hz.2]
    have hm : pt (nc P'.d z) ∈ half := mem_image_of_mem _ (nc_mem hz.2)
    rw [e1]
    obtain ⟨b1, b2⟩ := f_nc h.v' (mem_image_of_mem P'.d.f hm)
    exact h.v'.1.2.1.1.2.2.1.injOn b1 hm b2
  have hvy : v = realPt y := by
    have h1 := hv3.comp (hlift hx hm1)
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((hlift hy hm2).mono_right nhdsWithin_le_nhds))
    filter_upwards [hmO] with z hz using (hinv z (hOV hz).1).symm
  refine ⟨hvy ▸ hv2, ?_⟩
  -- a half ball at the access
  have hUo : IsOpen (pt '' {z : ℂ | z ≠ 0 ∧ |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}) := by
    refine pt_open.isOpenMap _ (isOpen_iff_mem_nhds.2 fun z hz => inter_mem (isOpen_ne.mem_nhds hz.1) ?_)
    have hc : ContinuousAt (fun w : ℂ => |Real.log ‖w‖ - Real.log ‖gf P i rCenter‖|) z :=
      (((Real.continuousAt_log (norm_ne_zero_iff.2 hz.1)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
    exact hc.eventually (gt_mem_nhds hz.2)
  obtain ⟨r, hr, hball⟩ := small_near x hc (hUo.mem_nhds (by rw [hfp]; exact ⟨p, ⟨hp0, hpR⟩, rfl⟩))
  have hbV : ∀ z ∈ ball (x : ℂ) r ∩ H, fc P.d z ∈ Vb P P' i R := fun z hz => by
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := hball z hz
    rw [(fc_pt h.v.1 hz.2).1] at h3
    rw [pt_inj h3] at h1 h2
    have h4 : fc P.d z ∈ dm P.d := mem_image_of_mem _ hz.2
    exact ⟨⟨h4, (band_dm h ha.1 i h1 h2).1 h4⟩, h2⟩
  have hpc : IsPreconnected (fc P.d '' (ball (x : ℂ) r ∩ H)) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      ((fc_diff h.v.1).continuousOn.mono inter_subset_right)
  have hbO : fc P.d '' (ball (x : ℂ) r ∩ H) ⊆ O := by
    obtain ⟨z, hz1, hz2, hz3⟩ := (hmO.and (hm1.and (hx.eventually (ball_mem_nhds _ hr)))).exists
    have e : O = connectedComponentIn (Vb P P' i R) z := connectedComponentIn_eq hz1
    rw [e]
    exact hpc.subset_connectedComponentIn ⟨nc P.d z, ⟨hz3, hz2⟩, fc_nc (hOV hz1).1.1⟩ (by
      rintro _ ⟨w, hw, rfl⟩; exact hbV w hw)
  -- the path
  have hin : ∀ t ∈ Ico (0 : ℝ) 1, (x + r / 2 * (1 - t) * Complex.I : ℂ) ∈ ball (x : ℂ) r ∩ H := fun t ht => by
    have h1 := ht.1; have h2 := ht.2
    constructor
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one]
      have : (r / 2 * (1 - t) : ℂ) = ((r / 2 * (1 - t) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by apply mul_nonneg <;> linarith)]
      nlinarith
    · show 0 < (x + r / 2 * (1 - t) * Complex.I : ℂ).im
      have : (x + r / 2 * (1 - t) * Complex.I : ℂ).im = r / 2 * (1 - t) := by simp
      rw [this]
      apply mul_pos <;> linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    exact ⟨le_of_lt ht', ht⟩
  have hlx : Tendsto (fun t : ℝ => (x + r / 2 * (1 - t) * Complex.I : ℂ)) (𝓝[<] 1) (𝓝 (x : ℂ)) := by
    have : ContinuousAt (fun t : ℝ => (x + r / 2 * (1 - t) * Complex.I : ℂ)) 1 := by fun_prop
    have h := this.tendsto
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmem : ∀ t ∈ Ico (0 : ℝ) 1, fc P.d (x + r / 2 * (1 - t) * Complex.I) ∈ O := fun t ht =>
    hbO (mem_image_of_mem _ (hin t ht))
  have hw : gf P i rCenter ∈ Vb P P' i R := ⟨h.gf_dc i center_box, by rw [sub_self, abs_zero]; exact hR⟩
  refine acc_pre (joined h.duo.op isPreconnected_connectedComponentIn (hOV.trans fun z hz => hz.1)
    (mem_connectedComponentIn hw) (hmem 0 ⟨le_rfl, zero_lt_one⟩)) (γ := fun t => fc P.d (x + r / 2 * (1 - t) * Complex.I))
    ⟨?_, rfl, fun t ht => (hOV (hmem t ht)).1, ?_, ?_⟩
  · exact (fc_diff h.v.1).continuousOn.comp (f := fun t : ℝ => (x + r / 2 * (1 - t) * Complex.I : ℂ)) (by fun_prop)
      fun t ht => (hin t ht).2
  · refine hlx.congr' ?_
    filter_upwards [hev] with t ht using (nc_fc h.v.1 (hin t ht).2).symm
  · have h1 : Tendsto (fun t : ℝ => pt (x + r / 2 * (1 - t) * Complex.I)) (𝓝[<] 1) (𝓝[half] (realPt x)) :=
      tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.tendsto.comp hlx, by
        filter_upwards [hev] with t ht using mem_image_of_mem _ (hin t ht).2⟩
    have h2 := hv3.comp h1
    rw [hvy] at h2
    have h3 : ContinuousAt value (realPt y) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
    refine (h3.tendsto.comp h2).congr' ?_
    filter_upwards [hev] with t ht
    have h4 := hinv _ (hOV (hmem t ht)).1
    rw [nc_fc h.v.1 (hin t ht).2] at h4
    show value (InverseOn P'.d.f half (P.d.f (pt _))) = _
    rw [h4]; rfl

end IGBlueprint.Lib.N11_3Fin
