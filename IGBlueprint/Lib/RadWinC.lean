import IGBlueprint.Lib.RadWinB

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.SW

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

/-! # Radial generation on a Schramm–Wilson window: tip and domain

* `radialTip_eq`: the radial tip at `t ≤ T` is the inverse chart of the chordal trace at `u t`;
* `radialDomain_eq_component`: the radial domain is the component of `D` minus the tip image
  containing `0`;
* `diskGenerated_of_window`: hence `diskGenerated W t` for every `t ≤ T`, and the tip is
  continuous on the window (`continuousOn_radialTip`). -/

/-- Components and a homeomorphism of the disk onto the half-plane given by mutually inverse maps
continuous on the closures. -/
theorem component_image {f g : ℂ → ℂ} {S : Set ℂ} {a : ℂ} (ha : a ∈ S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g (f '' S)) (hgf : ∀ z ∈ S, g (f z) = z) :
    connectedComponentIn S a = g '' connectedComponentIn (f '' S) (f a) := by
  have h1 := hf.image_connectedComponentIn_subset ha
  have hfa : f a ∈ f '' S := mem_image_of_mem f ha
  have h2 := hg.image_connectedComponentIn_subset hfa
  have hgS : g '' (f '' S) = S := by
    rw [image_image]
    exact (image_congr hgf).trans (image_id' S)
  rw [hgS, hgf a ha] at h2
  refine Subset.antisymm ?_ h2
  intro z hz
  have hzS : z ∈ S := connectedComponentIn_subset _ _ hz
  exact ⟨f z, h1 (mem_image_of_mem f hz), hgf z hzS⟩

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
  (hc0 : chordDriver A C θ W u T 0 = 0) {η : ℝ → ℂ}
  (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
  (hηc : ContinuousOn η (Icc 0 (u T)))
include hw hc0 hη hηc

/-- The tip of the chordal inverse maps up to the chordal horizon. -/
theorem tendsto_chord_tip {s : ℝ} (hs : s ∈ Icc 0 (u T)) :
    Tendsto (fwdMapInv (chordDriver A C θ W u T) s) (𝓝[QuantumZipper.H] 0) (𝓝 (η s)) := by
  have hc := hw.continuous_chordDriver
  rcases hs.1.eq_or_lt with h0 | hpos
  · subst h0
    rw [hη.1]
    have h1 : Tendsto (fun w : ℂ => w) (𝓝[QuantumZipper.H] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw'
    exact (InteractingSLE.fwdMapInv_zero_time hc hc0 hw').symm
  · rcases hs.2.lt_or_eq with hlt | heq
    · exact hη.tendsto_fwdMapInv_tip hc hc0 hs.1 hlt
    · rw [heq]
      exact InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hη hc hc0
        (heq ▸ hpos) hηc

theorem trace_mem_Hbar {s : ℝ} (hs : s ∈ Icc 0 (u T)) : η s ∈ Hbar := by
  have h := hw.tendsto_chord_tip hc0 hη hηc hs
  have hne : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, InteractingSLE.closure_H]
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp
  have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] (0 : ℂ),
      fwdMapInv (chordDriver A C θ W u T) s w ∈ QuantumZipper.H :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun w hw' =>
      QuantumZipper.RS.fwdMapInv_mem_H hw.continuous_chordDriver hc0 hs.1 hw'
  have := mem_closure_of_tendsto h hev
  rwa [InteractingSLE.closure_H] at this

/-- **The radial tip is the inverse chart of the chordal trace.** -/
theorem radialTip_eq {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    radialTip W t = mobInv (A 0) (C 0) (cis (θ 0)) (η (u t)) := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  set v := cis (W t)
  have hv : v ∈ closure D := mem_closure_D_of_norm (norm_cis _)
  have hcont := hw.continuousOn_radialInv_closure hc0 hη hηc ht
  have hval : Tendsto (radialInv W t) (𝓝[D] v) (𝓝 (radialInv W t v)) :=
    (hcont v hv).mono subset_closure
  -- the chart at time `t` sends the driver point to `0`
  set G : ℂ → ℂ := mob (A t) (C t - wch A C θ W t) (cis (θ t))
  have hsep : Real.sin ((θ t - W (t : ℝ).toNNReal) / 2) ≠ 0 := hw.sep t htm
  have hGv : G v = 0 := by
    have hc := cay_cis hsep
    simp only [Real.toNNReal_coe] at hc
    simp only [G, mob_eq, v, hc, wch, zc, Real.toNNReal_coe]
    push_cast; ring
  have hpv : cis (θ t) - v ≠ 0 := by
    have := cis_sub_ne hsep
    simpa only [Real.toNNReal_coe] using this
  have hGc : ContinuousAt G v := continuousAt_mob _ _ hpv
  have hGH : ∀ w ∈ D, G w ∈ QuantumZipper.H := fun w hwD =>
    im_mob_pos (hw.A_pos t htm) (norm_cis _) (by simpa [D, Metric.mem_ball, dist_zero_right]
      using hwD)
  have h1 : Tendsto G (𝓝[D] v) (𝓝[QuantumZipper.H] 0) := by
    rw [← hGv]
    exact tendsto_nhdsWithin_iff.2 ⟨hGc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin hGH⟩
  have hs := hw.u_mem htm
  have hHb := hw.trace_mem_Hbar hc0 hη hηc hs
  have h2 : Tendsto (fwdMapInv (chordDriver A C θ W u T) (u t)) (𝓝[QuantumZipper.H] 0)
      (𝓝[Hbar] (η (u t))) :=
    tendsto_nhdsWithin_iff.2 ⟨hw.tendsto_chord_tip hc0 hη hηc hs,
      Filter.eventually_of_mem self_mem_nhdsWithin fun w hw' => QuantumZipper.H_subset_Hbar
        (QuantumZipper.RS.fwdMapInv_mem_H hw.continuous_chordDriver hc0 hs.1 hw')⟩
  have h3 := (hw.tendsto_mobInv0 hc0 hHb).comp (h2.comp h1)
  have heq : radialInv W t =ᶠ[𝓝[D] v] fun w =>
      mobInv (A 0) (C 0) (cis (θ 0)) (fwdMapInv (chordDriver A C θ W u T) (u t) (G w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hwD
    exact hw.radialInv_eq hc0 ht hwD
  have hne : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  exact tendsto_nhds_unique hval (h3.congr' heq.symm)

/-- The radial tip is continuous on the window. -/
theorem continuousOn_radialTip :
    ContinuousOn (radialTip W) {t : ℝ≥0 | (t : ℝ) ≤ T} := by
  have hu : ContinuousOn (fun t : ℝ≥0 => u t) {t : ℝ≥0 | (t : ℝ) ≤ T} :=
    hw.continuousOn_u.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨t.coe_nonneg, ht⟩
  have hηu : ContinuousOn (fun t : ℝ≥0 => η (u t)) {t : ℝ≥0 | (t : ℝ) ≤ T} :=
    hηc.comp hu fun t ht => hw.u_mem ⟨t.coe_nonneg, ht⟩
  have hM := (continuousOn_mobInv (hw.A0_pos hc0) (cis (θ 0)) (C := C 0)).comp hηu
    fun t ht => hw.trace_mem_Hbar hc0 hη hηc (hw.u_mem ⟨t.coe_nonneg, ht⟩)
  exact hM.congr fun t ht => hw.radialTip_eq hc0 hη hηc ht

theorem fwdHull_eq_fill (hT : 0 < T) {s : ℝ} (hs : s ∈ Icc 0 (u T)) :
    fwdHull (chordDriver A C θ W u T) s = InteractingSLE.fillH (η '' Icc 0 s) := by
  rcases hs.2.lt_or_eq with hlt | heq
  · exact hη.2.2 s hs.1 hlt
  · rw [heq]
    have hpos : 0 < u T := by
      have := hw.strictMonoOn_u (left_mem_Icc.2 hw.nonneg) (right_mem_Icc.2 hw.nonneg) hT
      rwa [hw.u_zero] at this
    exact InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη
      hw.continuous_chordDriver hc0 hpos hηc

theorem mobInv0_mem_D {w : ℂ} (hw' : w ∈ QuantumZipper.H) :
    mobInv (A 0) (C 0) (cis (θ 0)) w ∈ D := by
  have := norm_mobInv_lt (C := C 0) (hw.A0_pos hc0) (norm_cis (θ 0)) hw'
  simpa [D, Metric.mem_ball, dist_zero_right] using this

theorem mob0_mobInv0 {w : ℂ} (hw' : w ∈ Hbar) :
    mob (A 0) (C 0) (cis (θ 0)) (mobInv (A 0) (C 0) (cis (θ 0)) w) = w := by
  have hA := hw.A0_pos hc0
  refine mob_mobInv hA.ne' (cis_ne_zero _) ?_
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, im_q, Complex.I_im, Complex.zero_im] at this
  have hw'' : 0 ≤ w.im := hw'
  have : 0 ≤ w.im / A 0 := div_nonneg hw'' hA.le
  linarith

/-- **The radial domain is the component of the slit disk containing the center.** -/
theorem radialDomain_eq_component (hT : 0 < T) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  set f : ℂ → ℂ := mob (A 0) (C 0) (cis (θ 0)) with hf
  set g : ℂ → ℂ := mobInv (A 0) (C 0) (cis (θ 0)) with hg
  set K : Set ℂ := η '' Icc 0 (u t) with hKdef
  have hut := hw.u_mem htm
  have hsub : Icc 0 (u t) ⊆ Icc 0 (u T) := Icc_subset_Icc_right hut.2
  have hKH : K ⊆ Hbar := by
    rintro _ ⟨s, hs, rfl⟩; exact hw.trace_mem_Hbar hc0 hη hηc (hsub hs)
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  -- the tip image
  have hwt := hw.restrict htm
  have htip : radialTip W '' Icc 0 t = g '' K := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hs.2).trans ht
      refine ⟨η (u s), ⟨u s, ?_, rfl⟩, (hw.radialTip_eq hc0 hη hηc hsT).symm⟩
      exact clock_mem hwt.nonneg hwt.strictMonoOn_u hwt.u_zero ⟨s.coe_nonneg, hs.2⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨hs, hus⟩ := invClock_spec hwt.nonneg hwt.continuousOn_u hwt.u_zero hr
      set s := invClock u t r
      refine ⟨s.toNNReal, ⟨bot_le, ?_⟩, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
      · have hsT : ((s.toNNReal : ℝ≥0) : ℝ) ≤ T := by
          rw [Real.coe_toNNReal _ hs.1]; exact hs.2.trans ht
        rw [hw.radialTip_eq hc0 hη hηc hsT, Real.coe_toNNReal _ hs.1, hus]
  have hgf : ∀ z ∈ D, g (f z) = z := fun z hz =>
    mobInv_mob (hw.A0_pos hc0).ne' (cis_ne_zero _) (hw.mem_D_ne hz _)
  set S := D \ g '' K with hS
  have hfS : f '' S = QuantumZipper.H \ K := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzD, hzK⟩, rfl⟩
      refine ⟨hw.im_mob0_pos hzD, fun hk => hzK ⟨f z, hk, hgf z hzD⟩⟩
    · rintro ⟨hwH, hwK⟩
      refine ⟨g w, ⟨hw.mobInv0_mem_D hc0 hη hηc hwH, ?_⟩,
        hw.mob0_mobInv0 hc0 hη hηc (QuantumZipper.H_subset_Hbar hwH)⟩
      rintro ⟨k, hk, hgk⟩
      apply hwK
      have := hw.mob0_mobInv0 hc0 hη hηc (hKH hk)
      change f (g k) = k at this
      have h2 := hw.mob0_mobInv0 hc0 hη hηc (QuantumZipper.H_subset_Hbar hwH)
      change f (g w) = w at h2
      rw [hgk, h2] at this
      rw [this]; exact hk
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have h0dom : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain (hw.contW hc0 ht)
  have hfill := hw.fwdHull_eq_fill hc0 hη hηc hT hut
  have h0f : f 0 ∉ InteractingSLE.fillH K := by
    rw [← hfill]; exact (hw.mem_radialDomain_iff ht h0D).1 h0dom
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨h0D, ?_⟩
    rintro ⟨k, hk, hgk⟩
    apply h0f
    have := hw.mob0_mobInv0 hc0 hη hηc (hKH hk)
    change f (g k) = k at this
    rw [hgk] at this
    rw [this]
    have hkH : k ∈ QuantumZipper.H := by rw [← this]; exact hw.im_mob0_pos h0D
    exact ⟨hkH, Or.inl (subset_closure hk)⟩
  have hfc : ContinuousOn f S := fun z hz =>
    (continuousAt_mob _ _ (hw.mem_D_ne hz.1 _)).continuousWithinAt
  have hgc : ContinuousOn g (f '' S) := by
    rw [hfS]
    exact (continuousOn_mobInv (hw.A0_pos hc0) _).mono fun w hw' =>
      QuantumZipper.H_subset_Hbar hw'.1
  have hcomp := component_image h0S hfc hgc fun z hz => hgf z hz.1
  rw [hfS] at hcomp
  -- the chordal component is the complement of the filling
  obtain ⟨R, hR, hKR⟩ : ∃ R, 0 < R ∧ closure K ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball 0
    refine ⟨max R 1, lt_max_of_lt_right one_pos, ?_⟩
    rw [hKc.isClosed.closure_eq]
    exact hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hHf := InteractingSLE.H_diff_fillH hR hKR
  rw [hKc.isClosed.closure_eq] at hHf
  have hf0 : f 0 ∈ QuantumZipper.H \ InteractingSLE.fillH K :=
    ⟨hw.im_mob0_pos h0D, h0f⟩
  rw [hHf] at hf0
  have hcc : connectedComponentIn (QuantumZipper.H \ K) (f 0) = QuantumZipper.H \
      InteractingSLE.fillH K := by
    rw [hHf]; exact (connectedComponentIn_eq hf0).symm
  rw [hcc] at hcomp
  rw [htip, ← hS, hcomp]
  -- the radial domain is the inverse chart of the complement of the chordal hull
  ext z
  constructor
  · intro hz
    have hzD := hw.radialDomain_subset hc0 hz
    refine ⟨f z, ⟨hw.im_mob0_pos hzD, ?_⟩, hgf z hzD⟩
    rw [← hfill]; exact (hw.mem_radialDomain_iff ht hzD).1 hz
  · rintro ⟨w, ⟨hwH, hwf⟩, rfl⟩
    have hzD := hw.mobInv0_mem_D hc0 hη hηc hwH
    refine (hw.mem_radialDomain_iff ht hzD).2 ?_
    rw [hw.mob0_mobInv0 hc0 hη hηc (QuantumZipper.H_subset_Hbar hwH), hfill]
    exact hwf

/-- **`diskGenerated` on a window.** -/
theorem diskGenerated_of_window (hT : 0 < T) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    diskGenerated W t := by
  have hW := hw.contW hc0 ht
  exact ⟨hw.continuousOn_radialInv_closure hc0 hη hηc ht, radialInv_differentiableOn hW,
    RadGen.bijOn_radialInv hW, RadGen.invOn_radial hW, RadGen.deriv_radialMap_zero hW,
    hw.radialDomain_eq_component hc0 hη hηc hT ht⟩

end IsWindow

end IGBlueprint.Lib.SW
