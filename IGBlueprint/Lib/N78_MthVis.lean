import IGBlueprint.Lib.N78_MthTxt
import IGBlueprint.Lib.N39_2FinPtArc

/-!
# Node 78.1, thin seed lines: a visit near a point makes the conformal radius drop, also when the ray cuts the disc

`first_visit`: if the tip enters a connected open set around `w`, it does so at a time at which `w` is still in the domain. `visit_drop` is
`N39_2Fin.hit_drop` without the assumption that the ray stays off its past.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped NNReal

namespace IGBlueprint.Lib.N78_Mth
open IGBlueprint IGBlueprint.Lib N74_1Ray N39_2Fin N23_1Fin RadSew

variable {W : Angle}

theorem dom_sub (hA : AllGen W) (t : ℝ≥0) : radialDomain W t ⊆ D \ radialTip W '' Icc 0 t := by
  rw [dom_cc hA]; exact connectedComponentIn_subset _ _

theorem dom_anti (hA : AllGen W) {s t : ℝ≥0} (h : s ≤ t) : radialDomain W t ⊆ radialDomain W s := by
  rw [dom_cc hA, dom_cc hA]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right h)))

theorem isOpen_dom (hA : AllGen W) (t : ℝ≥0) : IsOpen (radialDomain W t) :=
  RadGen.isOpen_radialDomain (hA.cont.comp continuous_real_toNNReal).continuousOn

theorem zero_mem_dom (hA : AllGen W) (t : ℝ≥0) : (0 : ℂ) ∈ radialDomain W t := by
  have h := (hA.gen0 t).2.2.1.mapsTo.image_subset
  have h1 : (radialDomain W t).Nonempty := ⟨_, (hA.gen0 t).2.2.1.mapsTo (mem_ball_self one_pos : (0 : ℂ) ∈ D)⟩
  rw [dom_cc hA] at h1 ⊢
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 h1)

/-- The later tips stay in the closure of the domain. -/
theorem tip_later (hA : AllGen W) {s t : ℝ≥0} (h : s ≤ t) : radialTip W t ∈ closure (radialDomain W s) := by
  have h1 := radialTip_add hA.cont (s := s) (r := t - s) (hA.gen0 s).1 (hA.gen s _).1
  rw [add_tsub_cancel_of_le h] at h1
  rw [h1]
  have h2 := RadSew.tip_mem_closure (continuous_shiftW hA.cont s) (hA.gen s (t - s))
  have h3 := (hA.gen0 s).1.image_closure (mem_image_of_mem _ h2)
  rwa [(hA.gen0 s).2.2.1.image_eq] at h3

/-- **The first visit.** -/
theorem first_visit (hA : AllGen W) {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S) (hSD : S ⊆ D) {w : ℂ} (hw : w ∈ S) {v : ℝ≥0}
    (hv : radialTip W v ∈ S) : ∃ t, w ∈ radialDomain W t ∧ radialTip W t ∈ S := by
  by_cases hwv : w ∈ radialDomain W v
  · exact ⟨v, hwv, hv⟩
  by_contra hno
  push Not at hno
  let B : Set ℝ≥0 := {t | w ∉ radialDomain W t}
  have hBn : B.Nonempty := ⟨v, hwv⟩
  let σ := sInf B
  have hσv : σ ≤ v := csInf_le (OrderBot.bddBelow _) hwv
  have hlt : ∀ t < σ, w ∈ radialDomain W t := fun t ht => by
    by_contra hn
    exact absurd (csInf_le (OrderBot.bddBelow B) (show t ∈ B from hn)) (not_le.2 ht)
  have h0D : radialTip W 0 ∉ D := fun h => by
    have h1 := dom_sub hA 0
    rw [domain_zero] at h1
    exact (h1 h).2 ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
  have hoff : ∀ t < σ, radialTip W t ∉ S := fun t ht => hno t (hlt t ht)
  -- also at the time `σ`
  have hσS : radialTip W σ ∉ S := by
    rcases eq_or_ne σ 0 with h0 | h0
    · rw [h0]; exact fun h => h0D (hSD h)
    · intro h
      have hne : Filter.NeBot (nhdsWithin σ (Iio σ)) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      have h1 : ∀ᶠ t in nhdsWithin σ (Iio σ), radialTip W t ∈ S ∧ t < σ :=
        ((hA.tip0.continuousAt.eventually_mem (hSo.mem_nhds h)).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Iio σ))
      obtain ⟨t, h2, h3⟩ := h1.exists
      exact hoff t h3 h2
  have hdis : S ⊆ D \ radialTip W '' Icc 0 σ := fun z hz => ⟨hSD hz, by
    rintro ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | h
    · exact hoff t h hz
    · rw [h] at hz; exact hσS hz⟩
  by_cases hwσ : w ∈ radialDomain W σ
  · -- a path from `0` to `w` is not cut at once
    have hc : IsConnected (radialDomain W σ) := by
      have h := zero_mem_dom hA σ
      rw [dom_cc hA] at h ⊢
      exact ⟨⟨0, h⟩, isPreconnected_connectedComponentIn⟩
    have hj := ((isOpen_dom hA σ).isConnected_iff_isPathConnected.1 hc).joinedIn 0 (zero_mem_dom hA σ) w hwσ
    obtain ⟨γ, hγ⟩ := hj
    have hP : IsCompact (range γ) := isCompact_range γ.continuous
    have h1 : radialTip W σ ∈ (range γ)ᶜ := by
      rintro ⟨u, hu⟩
      exact (dom_sub hA σ (hγ u)).2 ⟨σ, ⟨zero_le, le_rfl⟩, hu.symm⟩
    obtain ⟨η, hη, hη2⟩ := Metric.mem_nhds_iff.1 (hA.tip0.continuousAt.preimage_mem_nhds (hP.isClosed.isOpen_compl.mem_nhds h1))
    have hη' : 0 < (η / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
    obtain ⟨t, htB, ht⟩ := exists_lt_of_csInf_lt hBn (show σ < σ + (η / 2).toNNReal from lt_add_of_pos_right _ hη')
    have hσt : σ ≤ t := csInf_le (OrderBot.bddBelow _) htB
    refine htB ?_
    rw [dom_cc hA]
    refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_ ⟨1, γ.target⟩
    rintro _ ⟨u, rfl⟩
    refine ⟨(dom_sub hA σ (hγ u)).1, ?_⟩
    rintro ⟨r, hr, hru⟩
    rcases le_total r σ with h2 | h2
    · exact (dom_sub hA σ (hγ u)).2 ⟨r, ⟨zero_le, h2⟩, hru⟩
    · refine hη2 (show r ∈ ball σ η from ?_) ⟨u, hru.symm⟩
      rw [mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2))]
      have h3 := NNReal.coe_lt_coe.2 (hr.2.trans_lt ht)
      rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith)] at h3
      linarith
  · -- the set lies in a pocket, but the later tips do not enter it
    obtain ⟨z, hzS, hz⟩ := mem_closure_iff.1 (tip_later hA hσv) S hSo hv
    refine hwσ ?_
    rw [dom_cc hA] at hz ⊢
    rw [connectedComponentIn_eq hz]
    exact hSc.subset_connectedComponentIn hzS hdis hw

variable {K : Set ℂ} {s : ℝ} {f : SphereMap} {y : ℂ}

/-- The drop at a time at which the tip is near `y` and the mark is still in the domain; `N39_2Fin.drop_at` for a ray which may cut the disc. -/
theorem drop_at' (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) (hyn : y ≠ 0) (hA : AllGen W) {t : ℝ≥0} {w : ℂ} (hw1 : ‖w‖ < 1)
    (hwy : recip f w = y⁻¹) (hR : 1 / (4 * ‖y‖) ≤ ‖deriv (recip f) w‖ * (1 - ‖w‖ ^ 2)) {δ : ℝ} (hδ : δ ≤ ‖y‖ / 40) {q : ℂ}
    (hq : ‖q - y‖ < δ) (hqt : f (pt (radialTip W t)) = pt q) (hwt : w ∈ radialDomain W t) :
    (1 - ‖radialMap W t w‖ ^ 2) / ‖deriv (radialMap W t) w‖ ≤ 20 * δ / ‖y‖ * (1 - ‖w‖ ^ 2) := by
  have hW := hA.cont
  have hg := hA.gen0 t
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hyn
  have hδ0 : 0 < δ := (norm_nonneg _).trans_lt hq
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  have hd : DifferentiableOn ℂ (recip f) D := differentiableOn_recip hf hK
  have hi : InjOn (recip f) D := injOn_recip hf hK
  let F := recip f
  let h := radialInv W t
  let b := radialMap W t w
  have hbij : BijOn h D (radialDomain W t) := hg.2.2.1
  have hsub : radialDomain W t ⊆ D := fun z hz => N20_2.mem_D_of_mem hz
  have hm : MapsTo h D D := fun z hz => hsub (hbij.mapsTo hz)
  have hbD : b ∈ D := radialMap_mem hwt
  have hhb : h b = w := hg.2.2.2.1.2 hwt
  have hwD : w ∈ D := mem_ball_zero_iff.2 hw1
  have hGd : DifferentiableOn ℂ (F ∘ h) D := hd.comp hg.2.1 hm
  have hGi : InjOn (F ∘ h) D := hi.comp hbij.injOn hm
  have hq1 : 39 / 40 * ‖y‖ ≤ ‖q‖ := by
    have h1 : ‖y‖ ≤ ‖q - y‖ + ‖q‖ := by
      have := norm_sub_le q (q - y)
      rw [sub_sub_cancel] at this
      linarith
    linarith
  have hqn : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have hom : q⁻¹ ∉ (F ∘ h) '' D := by
    rintro ⟨z, hz, hzq⟩
    have h1 : f (pt (h z)) = pt q := eq_pt_of_recip hqn hzq
    rw [← hqt] at h1
    have h2 : h z ∈ D \ radialTip W '' Icc 0 t := dom_sub hA t (hbij.mapsTo hz)
    rcases N28_1Fin.closure_D_cases (RadSew.tip_mem_closure hW hg) with h3 | h3
    · have h4 := hf.1.1.2.2.1.injOn (mem_image_of_mem pt h2.1) (mem_image_of_mem pt h3) h1
      exact h2.2 ⟨t, ⟨zero_le, le_rfl⟩, (OnePoint.coe_injective h4).symm⟩
    · have h5 := ArcNonconstancy.mapsTo_frontier hf.1 (show pt (radialTip W t) ∈ unitCircle from ⟨_, h3, rfl⟩)
      rw [← h1, hf.1.1.2.1.1.frontier_eq] at h5
      exact h5.2 (mem_of_mem_D hf h2.1)
  have h1 := crad_le hGd hGi (mem_ball_zero_iff.1 hbD) hom
  have h2 : HasDerivAt (F ∘ h) (deriv F w * deriv h b) b := by
    have h3 : HasDerivAt F (deriv F w) (h b) := by
      rw [hhb]; exact (hd.differentiableAt (isOpen_ball.mem_nhds hwD)).hasDerivAt
    exact h3.comp b (hg.2.1.differentiableAt (isOpen_ball.mem_nhds hbD)).hasDerivAt
  have h4 : ‖y⁻¹ - q⁻¹‖ ≤ δ / (39 / 40 * ‖y‖ ^ 2) := by
    rw [show y⁻¹ - q⁻¹ = (q - y) / (y * q) by field_simp, norm_div, norm_mul]
    refine div_le_div₀ hδ0.le hq.le (by positivity) ?_
    nlinarith
  rw [h2.deriv, Function.comp_apply, hhb, show F w = y⁻¹ from hwy, norm_mul] at h1
  have hgd := N21_1Pair.radialMap_deriv_inverse hWc hwt
  rw [hgd.deriv, norm_inv, div_inv_eq_mul]
  have hF' : 0 < ‖deriv F w‖ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hwD)
  refine le_of_mul_le_mul_left ?_ hF'
  calc ‖deriv F w‖ * ((1 - ‖b‖ ^ 2) * ‖deriv h b‖) = ‖deriv F w‖ * ‖deriv h b‖ * (1 - ‖b‖ ^ 2) := by ring
    _ ≤ 4 * (δ / (39 / 40 * ‖y‖ ^ 2)) := h1.trans (by linarith)
    _ ≤ 20 * δ / ‖y‖ * (1 / (4 * ‖y‖)) := by
      rw [← mul_div_assoc, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ0 (pow_pos hy0 2)]
    _ ≤ 20 * δ / ‖y‖ * (‖deriv F w‖ * (1 - ‖w‖ ^ 2)) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

/-- **A visit makes the conformal radius drop**, for every ray generated by a continuous tip. -/
theorem visit_drop (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) (hs : ‖y‖ = 5 * Real.exp s) (hA : AllGen W) {w : ℂ} (hw1 : ‖w‖ < 1)
    (hwy : recip f w = y⁻¹) (hR : 1 / (4 * ‖y‖) ≤ ‖deriv (recip f) w‖ * (1 - ‖w‖ ^ 2)) {δ : ℝ} (hδ : δ ≤ ‖y‖ / 40)
    {v : ℝ≥0} (hv : f (pt (radialTip W v)) ∈ pt '' ball y δ) : Drop w (20 * δ / ‖y‖) W := by
  have hy0 : 0 < ‖y‖ := by rw [hs]; positivity
  have hyn : y ≠ 0 := norm_pos_iff.1 hy0
  have hwD : w ∈ D := mem_ball_zero_iff.2 hw1
  have hd : DifferentiableOn ℂ (recip f) (ball 0 1) := differentiableOn_recip hf hK
  have hi : InjOn (recip f) (ball 0 1) := injOn_recip hf hK
  have hbn : ∀ p ∈ ball y δ, 39 / 40 * ‖y‖ < ‖p‖ := fun p hp => by
    rw [mem_ball, dist_eq_norm] at hp
    have := norm_sub_le p (p - y)
    rw [sub_sub_cancel] at this
    linarith
  have hinv : ∀ p ∈ ball y δ, p⁻¹ ∈ recip f '' ball 0 1 := fun p hp => by
    have hq := KoebeAreaBound.ball_subset_image_quarter hd hi
    have he : Real.exp (-s) = 5 / ‖y‖ := by
      rw [hs, Real.exp_neg, eq_div_iff (by positivity)]
      field_simp
    rw [recip_zero hf, recip_deriv hf, he] at hq
    refine hq ?_
    have h1 := hbn p hp
    have h2 : 0 < ‖p‖ := lt_trans (by positivity) h1
    rw [mem_ball_zero_iff, norm_inv, inv_eq_one_div, div_div, div_lt_div_iff₀ h2 (by positivity)]
    linarith
  let k := invFunOn (recip f) (ball 0 1)
  have hk : DifferentiableOn ℂ k (recip f '' ball 0 1) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hd hi fun z hz => hi.leftInvOn_invFunOn hz
  let S : Set ℂ := (fun p => k p⁻¹) '' ball y δ
  have hSeq : S = ball 0 1 ∩ recip f ⁻¹' (Inv.inv ⁻¹' ball y δ) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨invFunOn_mem (hinv p hp), ?_⟩
      show (recip f (k p⁻¹))⁻¹ ∈ ball y δ
      rw [show recip f (k p⁻¹) = p⁻¹ from invFunOn_eq (hinv p hp), inv_inv]
      exact hp
    · rintro ⟨hz, hz2⟩
      refine ⟨_, hz2, ?_⟩
      show k (recip f z)⁻¹⁻¹ = z
      rw [inv_inv]
      exact hi.leftInvOn_invFunOn hz
  have hO : IsOpen (Inv.inv ⁻¹' ball y δ : Set ℂ) := by
    refine isOpen_iff_mem_nhds.2 fun u hu => ?_
    have h1 := hbn _ hu
    have h2 : u ≠ 0 := by
      rintro rfl
      rw [inv_zero, norm_zero] at h1
      nlinarith
    exact (continuousAt_inv₀ h2).preimage_mem_nhds (isOpen_ball.mem_nhds hu)
  have hSo : IsOpen S := by
    rw [hSeq]; exact hd.continuousOn.isOpen_inter_preimage isOpen_ball hO
  have hSc : IsPreconnected S := by
    refine (convex_ball y δ).isPreconnected.image _ (hk.continuousOn.comp (continuousOn_inv₀.mono fun p hp => ?_) fun p hp => hinv p hp)
    exact norm_pos_iff.1 (lt_trans (by positivity) (hbn p hp))
  have hSD : S ⊆ D := by rw [hSeq]; exact inter_subset_left
  have hδ0 : 0 < δ := by
    obtain ⟨q, hq, -⟩ := hv
    exact dist_nonneg.trans_lt hq
  have hwS : w ∈ S := by
    rw [hSeq]
    refine ⟨hwD, ?_⟩
    show (recip f w)⁻¹ ∈ ball y δ
    rw [hwy, inv_inv]
    exact mem_ball_self hδ0
  -- the tip is in `S`
  have hvS : radialTip W v ∈ S := by
    obtain ⟨q, hq, hqv⟩ := hv
    have hqn : q ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) (hbn q hq))
    have hz : k q⁻¹ ∈ D := invFunOn_mem (hinv q hq)
    have h1 : f (pt (k q⁻¹)) = pt q := eq_pt_of_recip hqn (invFunOn_eq (hinv q hq))
    rw [hqv] at h1
    refine ⟨q, hq, ?_⟩
    rcases N28_1Fin.closure_D_cases (RadSew.tip_mem_closure hA.cont (hA.gen0 v)) with h3 | h3
    · exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt h3) h1)
    · exfalso
      have h5 := ArcNonconstancy.mapsTo_frontier hf.1 (show pt (radialTip W v) ∈ unitCircle from ⟨_, h3, rfl⟩)
      rw [← h1, hf.1.1.2.1.1.frontier_eq] at h5
      exact h5.2 (mem_of_mem_D hf hz)
  obtain ⟨t, h1, h2⟩ := first_visit hA hSo hSc hSD hwS hvS
  obtain ⟨p, hp, hpt⟩ := h2
  have hpn : p ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) (hbn p hp))
  have h3 : f (pt (radialTip W t)) = pt p := by
    rw [← hpt]
    exact eq_pt_of_recip hpn (invFunOn_eq (hinv p hp))
  rw [mem_ball, dist_eq_norm] at hp
  exact ⟨t, h1, drop_at' hf hK hyn hA hw1 hwy hR hδ hp h3 h1⟩

end IGBlueprint.Lib.N78_Mth
