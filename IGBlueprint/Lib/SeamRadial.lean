/-
Charts with finite shadow sums for the tip of radial `SLE_q(ρ)` after a deterministic time, away
from collisions with the force point.
-/
import IGBlueprint.Lib.SeamWindow
import IGBlueprint.Lib.N23_1CutGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath OneRad OneLaw ChartRad ChartProc ChartInst RadSew WinDet GapPath
  IGBlueprint.SeamCharts IGBlueprint.Lib.SW QuantumZipper.JS

/-- A compact set covered by the images of finitely many real intervals under charts with finite
shadow sums. -/
def ShadowCovered (K : Set ℂ) : Prop :=
  IsCompact K ∧ ∃ (N : ℕ) (R : ℝ) (F : Fin N → ℂ → ℂ), (∀ i, IsChart K R (F i)) ∧
    (∀ i, shadowSum R (F i) < ⊤) ∧ K ⊆ ⋃ i, F i '' (((↑) : ℝ → ℂ) '' Icc (-R) R)

/-- The part of `K` in every smaller disk keeps its shadow covers under every conformal map of
the unit disk. -/
def TipCovered (K : Set ℂ) : Prop :=
  ∀ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) → InjOn H (Metric.ball 0 1) →
    ∀ ρ : ℝ, ρ < 1 → ShadowCovered (H '' (K ∩ Metric.closedBall 0 ρ))

theorem holderArc_mono {A A' : Set ℂ} (h : HolderArc A) (hs : A' ⊆ A) : HolderArc A' := by
  obtain ⟨f, M, hf, hfi, hH, hcov, hdis⟩ := h
  exact ⟨f, M, hf, hfi, hH, hs.trans hcov, hdis.mono_left hs⟩

/-- One path: an arc of the radial tip of a window is the Möbius image of a Hölder arc. -/
theorem shadowCovered_radialTip {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ha : 0 < a0F p w g ω) {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hin : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hg : ∀ r ∈ Icc 0 T, g r.toNNReal ω ∈ Ioo 0 (2*π))
    (hC : CanonWHolder p (a0F p w g) w g ω) {t0 : ℝ≥0} (ht0 : 0 < t0) (ht0T : (t0 : ℝ) ≤ T) :
    TipCovered (radialTip (fun t => w t ω) '' Icc t0 T.toNNReal) := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  obtain ⟨hw, h0, hcd, -, -⟩ := canonical_window hc hε hεπ ha hT hin
  change IsWindow W T θ A C u at hw
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = chD A0 p.ε y f T at hcd
  obtain ⟨η, hη, hηc, harc⟩ := hC T hT.le hT1 hin hg
  change IsLoewnerTraceLT (chD A0 p.ε y f T) (u T) η at hη
  change ContinuousOn η (Icc 0 (u T)) at hηc
  change ∀ a : ℝ, 0 < a → HolderArc (η '' Icc a (u T)) at harc
  rw [← hcd] at hη
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have hmono : StrictMonoOn u (Ici 0) := up_strictMonoOn hf hε hεπ ha
  have hu0 : u 0 = 0 := up_zero
  have ht0' : (0 : ℝ) < t0 := by exact_mod_cast ht0
  have hut0 : 0 < u t0 := by
    have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht0'.le) ht0'
    rwa [hu0] at this
  have huc : ContinuousOn u (Icc (t0 : ℝ) T) := by
    refine ContinuousOn.mono ?_ (Icc_subset_Icc ht0'.le le_rfl)
    have := hw.continuousOn_u
    exact this
  have hTn : (T.toNNReal : ℝ) = T := Real.coe_toNNReal _ hT.le
  have himg : radialTip W '' Icc t0 T.toNNReal
      = mobInv (A 0) (C 0) (cis (θ 0)) '' (η '' Icc (u t0) (u T)) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htT : (t : ℝ) ≤ T := hTn ▸ NNReal.coe_le_coe.2 ht.2
      have h1 : (t0 : ℝ) ≤ t := NNReal.coe_le_coe.2 ht.1
      refine ⟨η (u t), mem_image_of_mem _ ⟨?_, ?_⟩, (hw.radialTip_eq h0 hη hηc htT).symm⟩
      · exact hmono.monotoneOn (mem_Ici.2 ht0'.le) (mem_Ici.2 t.coe_nonneg) h1
      · exact hmono.monotoneOn (mem_Ici.2 t.coe_nonneg) (mem_Ici.2 hT.le) htT
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc ht0T huc hv
      have hs0 : 0 ≤ s := ht0'.le.trans hs.1
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0
      refine ⟨s.toNNReal, ⟨?_, ?_⟩, ?_⟩
      · rw [← NNReal.coe_le_coe, hsc]; exact hs.1
      · rw [← NNReal.coe_le_coe, hsc, hTn]; exact hs.2
      · have := hw.radialTip_eq h0 hη hηc (t := s.toNNReal) (hsc.symm ▸ hs.2)
        rw [this, hsc, hsv]
  have hA0 : 0 < A 0 := hw.A0_pos h0
  set O : Set ℂ := {z | -(A 0) < z.im} with hO
  have hq : ∀ z ∈ O, (z - (C 0 : ℂ)) / (A 0 : ℂ) + I ≠ 0 := by
    intro z hz h
    have := congrArg Complex.im h
    rw [Complex.add_im, SW.im_q, Complex.I_im, Complex.zero_im] at this
    have h1 : z.im / A 0 = -1 := by linarith
    rw [div_eq_iff hA0.ne'] at h1
    have : -(A 0) < z.im := hz
    linarith
  have hGd : DifferentiableOn ℂ (mobInv (A 0) (C 0) (cis (θ 0))) O := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have h := hq z hz
    have hd : DifferentiableAt ℂ (fun z : ℂ => (z - (C 0 : ℂ)) / (A 0 : ℂ)) z :=
      (differentiableAt_id.sub_const _).div_const _
    exact (differentiableAt_const _).mul ((hd.sub_const _).div (hd.add_const _) h)
  have hGi : InjOn (mobInv (A 0) (C 0) (cis (θ 0))) O := by
    intro z hz z' hz' h
    have h1 := hq z hz
    have h2 := hq z' hz'
    have hp : cis (θ 0) ≠ 0 := by
      intro h0'
      have := norm_cis (θ 0)
      rw [h0', norm_zero] at this
      exact one_ne_zero this.symm
    have h3 := mul_left_cancel₀ hp h
    rw [div_eq_div_iff h1 h2] at h3
    have h4 : (z - (C 0 : ℂ)) / (A 0 : ℂ) = (z' - (C 0 : ℂ)) / (A 0 : ℂ) := by
      have h5 : (2 * I) * ((z - (C 0 : ℂ)) / (A 0 : ℂ) - (z' - (C 0 : ℂ)) / (A 0 : ℂ)) = 0 := by
        linear_combination h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
    exact sub_left_inj.1 ((div_left_inj' (ofReal_ne_zero.2 hA0.ne')).1 h4)
  have hsub : Icc (u t0) (u T) ⊆ Icc 0 (u T) := Icc_subset_Icc hut0.le le_rfl
  have hAc : IsCompact (η '' Icc (u t0) (u T)) := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  have hAO : η '' Icc (u t0) (u T) ⊆ O := by
    rintro _ ⟨v, hv, rfl⟩
    have h : 0 ≤ (η v).im := hw.trace_mem_Hbar h0 hη hηc (hsub hv)
    show -(A 0) < (η v).im
    linarith
  intro H hH hHi ρ hρ1
  set m : ℂ → ℂ := mobInv (A 0) (C 0) (cis (θ 0)) with hm
  set A' : Set ℂ := η '' Icc (u t0) (u T) ∩ m ⁻¹' Metric.closedBall 0 ρ with hA'
  have hA'c : IsCompact A' := hAc.of_isClosed_subset
    ((hGd.continuousOn.mono hAO).preimage_isClosed_of_isClosed hAc.isClosed Metric.isClosed_closedBall)
    inter_subset_left
  have hOo : IsOpen O := isOpen_lt continuous_const Complex.continuous_im
  set W' : Set ℂ := O ∩ m ⁻¹' Metric.ball 0 1 with hW'
  have hW'o : IsOpen W' := hGd.continuousOn.isOpen_inter_preimage hOo Metric.isOpen_ball
  have hcd' : DifferentiableOn ℂ (H ∘ m) W' :=
    hH.comp (hGd.mono inter_subset_left) fun z hz => hz.2
  have hci : InjOn (H ∘ m) W' :=
    hHi.comp (hGi.mono inter_subset_left) fun z hz => hz.2
  have hAW : A' ⊆ W' := fun z hz => ⟨hAO hz.1, Metric.closedBall_subset_ball hρ1 hz.2⟩
  have h := charts_of_holderArc (holderArc_mono (harc (u t0) hut0) (inter_subset_left : A' ⊆ _))
    hW'o hcd' hci hA'c hAW
  have e : H '' (radialTip W '' Icc t0 T.toNNReal ∩ Metric.closedBall 0 ρ) = (H ∘ m) '' A' := by
    rw [himg, image_comp, hA', image_inter_preimage]
  unfold ShadowCovered
  rw [e]
  exact h

/-- **The radial tip after a deterministic time has shadow covers away from collisions.** For every
cleared window after `s` on which the force point does not meet the driver, every arc of the tip
from a positive time to the end of the window is covered by charts with finite shadow sums. -/
theorem ae_cut_window_shadow {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}
    (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      AvoidsMod pole (r.V 0 s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      (∀ a ∈ Icc 0 T, r.V 0 (s+a.toNNReal) - r.W (s+a.toNNReal) ∈ Ioo 0 (2*π)) →
      ∀ t0 : ℝ≥0, 0 < t0 → (t0 : ℝ) ≤ T →
        TipCovered (radialTip (shiftW r.W s) '' Icc t0 T.toNNReal) := by
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P s with h𝓗s
  let p := prmOf pole k n
  let ws := wS q ρ μ w x B s
  let gs := gS q ρ μ w x B s
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ x B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef,measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ x B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hwm : StronglyAdapted 𝓗s ws := fun a =>
    (measurable_wS hBm hBc hρ s a).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s gs := fun a =>
    (measurable_gS hBm hBc hρ s a).stronglyMeasurable
  have hwc : ∀ ω, Continuous (ws · ω) := continuous_wS hBc hρ s
  have hε : 0 < p.ε := by simp only [p,prmOf]; positivity
  have hε4 : 4*p.ε ≤ π := by
    simp only [p,prmOf]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hεπ : p.ε < π := by linarith
  have h4 : 4*p.ε = 1 / ((n : ℝ)+1) := by dsimp [p,prmOf]; ring
  have hCanon := ae_canonW_holder (𝓗 := 𝓗s) (p := p) (μ := μ) hq hε hε4 hρ
    hwm hwc hgm (continuous_gS hBc hρ s)
    (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
    (fun ω hω => goodPath_of_goodE hq.1 hρ hBc (hGood ω hω) s)
    (fun ω hω T hT => gapOn_of_goodE hq.1 hρ hBc (hGood ω hω) s hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hCanon,hNc] with ω hCanon hω
  dsimp only
  intro hav T hT hTc hin hgap t0 ht0 ht0T
  have hy0 := y0_wS (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) s pole k n ω
  have hin' : ∀ a ∈ Icc 0 T, Yp p.ε (y0 p ws ω) (rp ws ω) a ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    intro a ha
    change Yp p.ε (y0 (prmOf pole k n) (wS q ρ μ w x B s) ω)
      (rp (wS q ρ μ w x B s) ω) a ∈ _
    rw [hy0,rp_wS,h4]
    exact hin a ha
  have hy4 : y0 p ws ω ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    have h := hin' 0 ⟨le_rfl,hT.le⟩
    rwa [ChartInst.Yp_zero hwc hε hεπ] at h
  have hyI : y0 p ws ω ∈ Ioo 0 (2*π) := ⟨by linarith [hy4.1],by linarith [hy4.2]⟩
  have hC := hCanon hω hy4 (sin_ne_of_avoids s pole k n hav)
  have ha : 0 < a0F p ws gs ω := aOf_pos hyI
  exact shadowCovered_radialTip (p := p) (w := ws) (g := gs) (ω := ω) (hwc ω) hε hεπ ha hT hTc
    hin' hgap hC ht0 ht0T

end IGBlueprint.Lib.N23_1
