import IGBlueprint.Lib.N16_1FinGeo
import IGBlueprint.Lib.N9_3FinOrient

/-!
# Node 16.1: the future chart in the pocket of the left boundary
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

variable {A X : Curve} {G p ψ : SphereMap} {D U : Region} {x ℓ : ℝ}

theorem norm_large {t : ℝ} (h : pt (t : ℂ) ∉ pt '' Metric.closedBall (0 : ℂ) 1) : 1 < |t| := by
  by_contra hc
  exact h ⟨_, by simpa using not_lt.1 hc, rfl⟩

/-- A chart which fixes `0` and `∞` and keeps the negative axis attains `-1` there. -/
theorem exists_mark (hc : ContinuousOn G (closure half)) (h0 : G (pt 0) = pt 0) (h1 : G pole = pole)
    (hn : ∀ t < 0, ∃ s < 0, G (realPt t) = realPt s) : ∃ t < 0, G (realPt t) = realPt (-1) := by
  choose! φ hφ hG using hn
  have hcr : Continuous realPt := N61_1.continuous_realPt
  have hGr : Continuous fun t : ℝ => G (realPt t) :=
    hc.comp_continuous hcr fun t => N9_8.realPt_mem_closure_half t
  have hco : ContinuousOn φ (Iio 0) := by
    have h2 : ContinuousOn (fun t => realPt (φ t)) (Iio 0) :=
      hGr.continuousOn.congr fun t ht => (hG t ht).symm
    have h3 : ContinuousOn (fun t => ((φ t : ℝ) : ℂ)) (Iio 0) :=
      OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 h2
    exact (Complex.continuous_re.comp_continuousOn h3).congr fun t _ => (Complex.ofReal_re _).symm
  obtain ⟨t1, ht1, h11⟩ : ∃ t < 0, -1 < φ t := by
    have hV : IsOpen (pt '' Metric.ball (0 : ℂ) 1) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hm : ∀ᶠ t in 𝓝[<] (0 : ℝ), G (realPt t) ∈ pt '' Metric.ball (0 : ℂ) 1 :=
      (hGr.continuousAt.mono_left nhdsWithin_le_nhds).eventually_mem (hV.mem_nhds (by
        show G (realPt 0) ∈ _
        rw [N7_3Fin.realPt_zero, h0]; exact ⟨0, by simp, rfl⟩))
    obtain ⟨t, ht, ht'⟩ := (hm.and self_mem_nhdsWithin).exists
    refine ⟨t, ht', ?_⟩
    obtain ⟨z, hz, he⟩ := ht
    rw [hG t ht'] at he
    have : z = ((φ t : ℝ) : ℂ) := OnePoint.coe_injective he
    rw [this, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [(abs_lt.1 hz).1]
  obtain ⟨t2, ht2, h22⟩ : ∃ t < 0, φ t < -1 := by
    have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) 1) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hl : Tendsto (fun t : ℝ => realPt t) atBot (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨N9_3Fin.tendsto_pt_pole.comp ?_,
        Eventually.of_forall N9_8.realPt_mem_closure_half⟩
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact (tendsto_abs_atBot_atTop).congr fun t => by simp
    have hm : ∀ᶠ t in atBot, G (realPt t) ∈ (pt '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
      have h3 : Tendsto (fun t : ℝ => G (realPt t)) atBot (𝓝 (G pole)) :=
        (hc pole N17_2Chart.pole_mem).tendsto.comp hl
      refine h3.eventually_mem (hK.isOpen_compl.mem_nhds ?_)
      rw [h1]
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    obtain ⟨t, ht, ht'⟩ := (hm.and (eventually_lt_atBot 0)).exists
    refine ⟨t, ht', ?_⟩
    rw [hG t ht'] at ht
    have h4 := norm_large ht
    rw [abs_of_neg (hφ t ht')] at h4
    linarith
  obtain ⟨t, ht, he⟩ := isPreconnected_Iio.intermediate_value ht2 ht1 hco ⟨h22.le, h11.le⟩
  exact ⟨t, ht, by rw [hG t ht, he]⟩

/-- **The future domain lies left of the flow line, up to its boundary.** -/
theorem mid_mem (hB : Banks X x ψ U ℓ) (hx : 0 < x) (hA : N15_5Fin.Open .left A)
    (hin : A.trace ⊆ turn x '' X.trace)
    (hoff : ∀ z ∈ leftSideOf A.finiteTrace, pt z ∉ turn x '' X.trace) {v : ℝ} (hv : v ∈ Ioo 0 ℓ) :
    turn x (ψ (realPt v)) ∈ A.trace := by
  have hT := mob_turn x
  by_contra hq
  have hpA : pole ∈ A.trace := hA.2.1.2.1 ▸ N9_8.run_mem_trace A 1
  by_cases hz0 : ψ (realPt v) = pt 0
  · rw [hz0, turn_zero] at hq
    exact hq hpA
  -- the domains
  have hUr := hB.chart.1.1.2.1
  have hψ : ∀ s, ψ (realPt s) ∈ closure U := fun s => by
    have h := hB.chart.1.2.image_closure (mem_image_of_mem ψ (N9_8.realPt_mem_closure_half s))
    rwa [hB.chart.1.1.2.2.1.image_eq] at h
  have hUs : U ⊆ half \ X.trace := by
    obtain ⟨z, -, rfl⟩ := hB.comp
    exact connectedComponentIn_subset _ _
  set q := turn x (ψ (realPt v)) with hqd
  obtain ⟨w, hw⟩ : ∃ w : ℂ, q = pt w := by
    rcases OnePoint.ne_infty_iff_exists.1 (show q ≠ pole from fun h => hq (h ▸ hpA)) with ⟨w, hw⟩
    exact ⟨w, hw.symm⟩
  have hfin : IsClosed A.finiteTrace := (N9_8.isClosed_trace A).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isOpen_compl w (show pt w ∉ A.trace from hw ▸ hq)
  set D := turn x '' U with hDd
  have hDH : D ⊆ half := by
    rintro _ ⟨u, hu, rfl⟩; exact hT.half.mapsTo (hUs hu).1
  have hDX : Disjoint D (turn x '' X.trace) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
    exact (hUs hu).2 (hT.bij.1 he ▸ hu')
  have hDo : IsOpen D := hT.homeo.isOpenMap _ hUr.1
  have hDc : IsPreconnected D := hUr.2.isPreconnected.image _ hT.cont.continuousOn
  set D0 := pt ⁻¹' D
  have hrange : D ⊆ range pt := fun d hd => ⟨value d, pt_value_half (hDH hd)⟩
  have hD0c : IsPreconnected D0 :=
    hDc.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe hrange
  have hclos : ∀ z : ℂ, pt z ∈ closure D → z ∈ closure D0 := fun z hz => by
    exact (OnePoint.isOpenMap_coe.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe D).subset hz
  have hqcl : q ∈ closure D := by
    have h := hT.cont.continuousOn.image_closure (s := U) (mem_image_of_mem (turn x) (hψ v))
    exact h
  have hwD : w ∈ closure D0 := hclos w (hw ▸ hqcl)
  set B := Metric.ball w ε ∩ H
  obtain ⟨z1, hz1B, hz1D⟩ : ∃ z ∈ Metric.ball w ε, z ∈ D0 :=
    (mem_closure_iff.1 hwD) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hD0H : D0 ⊆ H := fun z hz => N6_6.mem_of_pt_mem_half (hDH hz)
  have hBc : IsPreconnected B :=
    ((convex_ball w ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hE : IsPreconnected (B ∪ D0) := hBc.union z1 ⟨hz1B, hD0H hz1D⟩ hz1D hD0c
  have hEsub : B ∪ D0 ⊆ H \ A.finiteTrace := by
    rintro z (hz | hz)
    · exact ⟨hz.2, hball hz.1⟩
    · exact ⟨hD0H hz, fun h => Set.disjoint_left.1 hDX hz (hin h)⟩
  -- a negative point in the closure
  obtain ⟨y, hy, hψy⟩ := hB.left (-1) (by norm_num)
  obtain ⟨s, hs, hTy⟩ := turn_neg hx (Or.inl hy)
  have hsD : ((s : ℝ) : ℂ) ∈ closure D0 := by
    refine hclos _ ?_
    have h := hT.cont.continuousOn.image_closure (s := U) (mem_image_of_mem (turn x) (hψ (-1)))
    rw [hψy, hTy] at h
    exact h
  have hsA : ((s : ℝ) : ℂ) ∉ A.finiteTrace := fun h =>
    Set.disjoint_left.1 hA.2.2 (show s ∈ A.realTrace from h) (left_ray.2 hs)
  have hleft : ∀ z ∈ B ∪ D0, z ∈ leftSideOf A.finiteTrace := fun z hz =>
    ⟨hEsub hz, s, hs, hsA, closure_mono ((subset_union_right (s := B)).trans
      (hE.subset_connectedComponentIn hz hEsub)) hsD⟩
  -- pull back
  set N := turn x ⁻¹' (pt '' Metric.ball w ε) with hNd
  have hNo : IsOpen N := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).preimage hT.cont
  refine hB.mid v hv hz0 N hNo ⟨w, Metric.mem_ball_self hε, hw.symm⟩ ?_
  obtain ⟨z0, -, hU0⟩ := hB.comp
  set E := hT.homeo ⁻¹' (pt '' (B ∪ D0)) with hEd
  have hEc : IsPreconnected E := by
    rw [hEd, ← hT.homeo.image_symm]
    exact (hE.image _ OnePoint.continuous_coe.continuousOn).image _ hT.homeo.symm.continuous.continuousOn
  have hEX : E ⊆ half \ X.trace := by
    rintro u ⟨z, hz, he⟩
    have he' : pt z = turn x u := he
    refine ⟨?_, fun h => hoff z (hleft z hz) (he' ▸ mem_image_of_mem _ h)⟩
    obtain ⟨u', hu', hu''⟩ := hT.half.surjOn (he' ▸ N6_6.pt_mem_half (hEsub hz).1 : turn x u ∈ half)
    exact hT.bij.1 hu'' ▸ hu'
  obtain ⟨u1, hu1, hu1'⟩ : ∃ u ∈ U, turn x u = pt z1 := id hz1D
  have hu1E : u1 ∈ E := ⟨z1, Or.inr hz1D, hu1'.symm⟩
  have hEU : E ⊆ U := by
    have h3 := hEc.subset_connectedComponentIn hu1E hEX
    have h4 : connectedComponentIn (half \ X.trace) u1 = U := by
      rw [hU0] at hu1 ⊢
      exact (connectedComponentIn_eq hu1).symm
    rwa [h4] at h3
  rintro u ⟨⟨z, hz, he⟩, hu⟩
  refine hEU ⟨z, Or.inl ⟨hz, ?_⟩, he⟩
  exact N6_6.mem_of_pt_mem_half (he ▸ hT.half.mapsTo hu)

/-- **The future chart is the left pocket chart of the flow line.** -/
theorem banks_match (hB : Banks X x ψ U ℓ) (hx : 0 < x) (hℓ : 0 < ℓ) (hA : N15_5Fin.Open .left A)
    (hin : A.trace ⊆ turn x '' X.trace)
    (hoff : ∀ z ∈ leftSideOf A.finiteTrace, pt z ∉ turn x '' X.trace) (hp : N3_2.Fit A .left p) :
    ∃ u > 0, EqOn (fun z => turn x (ψ (mob ℓ⁻¹ (dilation u z)))) p (closure half) := by
  have hT := mob_turn x
  have hUs : U ⊆ half \ X.trace := by
    obtain ⟨z, -, rfl⟩ := hB.comp
    exact connectedComponentIn_subset _ _
  have hℓi : ℓ⁻¹ ≠ 0 := inv_ne_zero hℓ.ne'
  have hpA : pole ∈ A.trace := hA.2.1.2.1 ▸ N9_8.run_mem_trace A 1
  have h0A : pt 0 ∈ A.trace := hA.2.1.1 ▸ N9_8.run_mem_trace A 0
  -- values on the negative axis
  have hneg : ∀ t < 0, ∃ s < 0, turn x (ψ (mob ℓ⁻¹ (realPt t))) = realPt s := by
    intro t ht
    have key : 1 + ℓ⁻¹ * t = (ℓ + t) / ℓ := by field_simp
    rcases lt_trichotomy (ℓ + t) 0 with h | h | h
    · have hne : 1 + ℓ⁻¹ * t ≠ 0 := by rw [key]; exact (div_neg_of_neg_of_pos h hℓ).ne
      rw [mob_real hne, key]
      obtain ⟨y, hy, he⟩ := hB.right (t / ((ℓ + t) / ℓ)) (by
        rw [div_div_eq_mul_div, gt_iff_lt, lt_div_iff_of_neg h]
        nlinarith)
      rw [he]
      exact turn_neg hx (Or.inr hy)
    · rw [mob_blow ht.ne (by rw [key, h, zero_div]), hB.chart.2.2, turn_pole]
      exact ⟨_, neg_neg_of_pos (inv_pos.2 hx), rfl⟩
    · have hne : 1 + ℓ⁻¹ * t ≠ 0 := by rw [key]; exact (div_pos h hℓ).ne'
      rw [mob_real hne, key]
      obtain ⟨y, hy, he⟩ := hB.left (t / ((ℓ + t) / ℓ)) (div_neg_of_neg_of_pos ht (div_pos h hℓ))
      rw [he]
      exact turn_neg hx (Or.inl hy)
  set G₁ : SphereMap := turn x ∘ (ψ ∘ mob ℓ⁻¹) with hG₁
  have hE₁ : Extended G₁ half (turn x '' U) :=
    hT.post (hUs.trans sdiff_subset) ((mob_mob ℓ⁻¹).pre hB.chart.1)
  have h0 : G₁ (pt 0) = pt 0 := by
    show turn x (ψ (mob ℓ⁻¹ (pt 0))) = _
    rw [mob_zero, hB.chart.2.1, turn_mark hx]
  have h1 : G₁ pole = pole := by
    show turn x (ψ (mob ℓ⁻¹ pole)) = _
    rw [mob_pole hℓi, inv_inv, hB.zero, turn_zero]
  obtain ⟨t0, ht0, hmark⟩ := exists_mark hE₁.2 h0 h1 hneg
  have hu : 0 < -t0 := by linarith
  refine ⟨-t0, hu, ?_⟩
  have hdr : ∀ t : ℝ, dilation (-t0) (realPt t) = realPt (-t0 * t) := fun t => by
    show pt (((-t0 : ℝ) : ℂ) * (t : ℂ)) = pt ((-t0 * t : ℝ) : ℂ)
    push_cast; rfl
  refine chart_match (G := G₁ ∘ dilation (-t0)) (D := turn x '' U) hp ((mob_dilation hu).pre hE₁) ?_
    (fun t ht => ?_) (fun t ht => ?_) ?_ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨hT.half.mapsTo (hUs hu).1, fun h => ?_⟩
    obtain ⟨u', hu', he⟩ := hin h
    exact (hUs hu).2 (hT.bij.1 he ▸ hu')
  · have ht' : -t0 * t < 0 := by nlinarith
    obtain ⟨s, hs, he⟩ := hneg _ ht'
    have he' : (G₁ ∘ dilation (-t0)) (realPt t) = realPt s := by
      rw [Function.comp_apply, hdr]; exact he
    rw [he']
    exact ⟨neg_not_half s, fun h => Set.disjoint_left.1 hA.2.2 (show s ∈ A.realTrace from h)
      (left_ray.2 hs)⟩
  · have ht' : 0 < -t0 * t := mul_pos hu ht
    have hpos : 0 < 1 + ℓ⁻¹ * (-t0 * t) := by positivity
    show turn x (ψ (mob ℓ⁻¹ (dilation (-t0) (realPt t)))) ∈ A.trace
    rw [hdr, mob_real hpos.ne']
    refine mid_mem hB hx hA hin hoff ⟨div_pos ht' hpos, ?_⟩
    rw [div_lt_iff₀ hpos, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
    linarith
  · show G₁ (dilation (-t0) (pt 0)) ∈ A.trace
    rw [dilation_pt', mul_zero, h0]
    exact h0A
  · show G₁ (dilation (-t0) pole) ∈ A.trace
    rw [show dilation (-t0) pole = pole from rfl, h1]
    exact hpA
  · show G₁ (dilation (-t0) (realPt (-1))) = _
    rw [hdr, show -t0 * -1 = t0 by ring]
    exact hmark

end IGBlueprint.Lib.N16_1Fin
