import IGBlueprint.Lib.N56_6FinTrc
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N52_1FinLawDim

/-!
# Node 56.6: the lower dimension bound for the radial path and the ray (`TraceStep`)

The argument of `N28_4FinDimB` with the lower bound, from a start with an interior gap; then the measurable event `DimEv d`, which fails for
`d < 1 + q/8`, passes to the reciprocal radial path of the ray, and the reciprocal chart carries its interior trace to the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_4Fin
open OneRad OneLaw ChartRad ChartProc ChartInst RadTransfer RadSew WinDet GapPath SW
open QuantumZipper.RS (CPath)

theorem dimH_mobInv_ge {A C : ℝ} (hA : 0 < A) {p : ℂ} (hp : p ≠ 0) (S : Set ℂ) :
    dimH (S ∩ IGBlueprint.H) ≤ dimH (mobInv A C p '' (S ∩ IGBlueprint.H)) := by
  refine N52_1Fin.le_dimH_image (isOpen_lt continuous_const Complex.continuous_im : IsOpen IGBlueprint.H) (fun z hz => DifferentiableAt.differentiableWithinAt ?_) (fun z hz w hw h => ?_) inter_subset_right
  · have hz' : (z - C) / A + Complex.I ≠ 0 := q_add_I_ne hA hz
    unfold mobInv
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - C) / A) z := (differentiableAt_id.sub_const _).div_const _
    exact ((h1.sub_const Complex.I).div (h1.add_const Complex.I) hz').const_mul p
  · rw [← mob_mobInv hA.ne' hp (q_add_I_ne (C := C) hA hz), h, mob_mobInv hA.ne' hp (q_add_I_ne (C := C) hA hw)]

section Canon
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {p : Prm} {w g : ℝ≥0 → Ω → ℝ}

theorem radial_ge_of_canon {ω : Ω} {q : ℝ}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ha : 0 < a0F p w g ω) {cap : ℝ≥0} {T : ℝ} (hT : 0 < T) (hTc : T < cap)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hCanon : CanonWGe q p cap (a0F p w g) w ω) :
    ENNReal.ofReal (1+q/8) ≤ dimH (radialTip (fun t => w t ω) '' {r : ℝ≥0 | (r : ℝ) ≤ T} ∩ D) := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  obtain ⟨hwin,h0,hcd,hθ0,-⟩ := canonical_window hc hε hεπ ha hT hy
  change IsWindow W T θ A C u at hwin
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = chD A0 p.ε y f T at hcd
  obtain ⟨η,hη,hηc,hdim⟩ := hCanon T hT hTc hy
  rw [← hcd] at hη
  have hA := hwin.A_pos 0 ⟨le_rfl,hT.le⟩
  refine (hdim.trans (dimH_mobInv_ge (C := C 0) hA (cis_ne_zero (θ 0)) (η '' Icc 0 (u T)))).trans (dimH_mono ?_)
  rintro _ ⟨_,⟨⟨v,hv,rfl⟩,hH⟩,rfl⟩
  obtain ⟨r,hr,rfl⟩ := surjOn_clock hT.le hwin.continuousOn_u hwin.u_zero hv
  have hrT : ((r.toNNReal : ℝ≥0) : ℝ) ≤ T := by rw [Real.coe_toNNReal _ hr.1]; exact hr.2
  have htip : radialTip (fun t => w t ω) r.toNNReal = mobInv (A 0) (C 0) (cis (θ 0)) (η (u r)) := by
    have h := hwin.radialTip_eq h0 hη hηc hrT
    rwa [Real.coe_toNNReal _ hr.1] at h
  exact ⟨⟨r.toNNReal,hrT,htip⟩,mem_ball_zero_iff.2 (norm_mobInv_lt hA (SW.norm_cis' _) hH)⟩
end Canon

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- For a deterministic cut and pole, the bound holds in every cleared canonical window. -/
theorem ae_cut_window_ge (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      AvoidsMod pole (r.V 0 s) → r.V 0 (s + 0) - r.W (s + 0) ∈ Ioo 0 (2 * π) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      ENNReal.ofReal (1+q/8) ≤ dimH (radialTip (shiftW r.W s) '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D) := by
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
  have hCanon := ae_canonW_ge (𝓗 := 𝓗s) (p := p) (μ := μ) (cap := 1) hq hε hε4 hρ
    (by norm_num) hwm hwc hgm (continuous_gS hBc hρ s)
    (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
    (fun ω hω => goodPath_of_goodE hq.1 hρ hBc (hGood ω hω) s)
    (fun ω hω T hT => gapOn_of_goodE hq.1 hρ hBc (hGood ω hω) s hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hCanon,hNc] with ω hCanon hω
  dsimp only
  intro hav hgi T hT hTc hin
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
  exact radial_ge_of_canon (g := gs) (cap := 1) (hwc ω) hε hεπ (aOf_pos hyI) hT
    (by simpa only [NNReal.coe_one] using hTc) hin' (hCanon hω hy4 (sin_ne_of_avoids s pole k n hav) hgi)

/-- Almost surely the bound holds in every short window started at time zero. -/
theorem ae_radial_ge (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.V 0 0 - r.W 0 ∈ Ioo 0 (2 * π) → ∀ T : ℝ, 0 < T → T ≤ π/16 →
      (∀ v ∈ Icc (0 : ℝ) T, |r.W v.toNNReal - r.W 0| < π/8) →
      ENNReal.ofReal (1+q/8) ≤ dimH (radialTip r.W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D) := by
  change ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ), _
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  let _ := hP
  let X := radProc q ρ μ w x canonBM0
  have hAll := ae_all_iff.2 fun pole : ℚ => ae_all_iff.2 fun k : ℤ => ae_all_iff.2 fun n : ℕ =>
    ae_cut_window_ge (μ := μ) (w := w) hq hρ hx hB measurable_canonBM0 continuous_canonBM0
      0 (pole : ℝ) k n
  apply RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq.1 hρ hx hB hP0
  filter_upwards [hAll] with f hAll
  have hc : Continuous (X f).W := (continuous_radProc continuous_canonBM0 hρ f).1
  intro hgi T hT hTπ hcl
  obtain ⟨pole,k,n,hav,-,hin⟩ := exists_window_pole hc hT hTπ hcl ((X f).V 0 0)
  have hsh : shiftW (X f).W 0 = (X f).W := by
    funext t; change (X f).W (0+t) = _; rw [zero_add]
  have hw : wOf (X f).W 0 = fun r => (X f).W r.toNNReal := by
    funext r; change (X f).W (0+r.toNNReal) = _; rw [zero_add]
  have h := hAll pole k n hav (by rw [add_zero]; exact hgi) T hT (by linarith [Real.pi_lt_four]) (by
    intro a ha
    have h1 := hin a ha
    change Yp _ ((pole : ℝ) - wOf (X f).W 0 0 - 2*π*k) (wOf (X f).W 0) a ∈ _
    rw [hw]
    simpa only [Real.toNNReal_zero] using h1)
  change _ ≤ dimH (radialTip (shiftW (X f).W 0) '' _ ∩ D) at h
  rwa [hsh] at h

/-- From a start with an interior gap the event `DimEv d` fails. -/
theorem ae_not_dimEv (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 (2*π)) {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1 + q/8) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.W ∉ DimEv d := by
  have hx' := Ioo_subset_Icc_self hx
  have hpi := Real.pi_pos
  filter_upwards [ae_radial_ge (μ := μ) (w := w) hq hρ hx', ae_coverTip_injective (μ := μ) (w := w) hq hρ hx',
    ChartInst.ae_valid_radial (μ := μ) (w := w) hq.1 hρ hx', N38_6Fin.gap_moves (μ := μ) (w := w) hq.1 hρ hx'] with r hr hc hv hg hmem
  have htip : Continuous (radialTip r.W) := continuousOn_univ.1 (hv.2.1.mono fun t _ => show (t : ℝ≥0∞) < r.life by
    rw [hv.1]; exact ENNReal.coe_lt_top)
  have hgi : r.V 0 0 - r.W 0 ∈ Ioo 0 (2 * π) := by
    have h : r.V 0 0 - r.W 0 = x := hg.2.1
    rw [h]; exact hx
  have hW : Continuous fun v : ℝ => |r.W v.toNNReal - r.W 0| := ((hc.1.cont.comp continuous_real_toNNReal).sub continuous_const).abs
  have h0 : ∀ᶠ v in 𝓝 (0 : ℝ), |r.W v.toNNReal - r.W 0| < π/9 := hW.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨T,hT,hT'⟩ := exists_rat_btwn (show 0 < min δ (π/16) from lt_min hδ (by positivity))
  have hosc : ∀ v ∈ Icc (0:ℝ) T, |r.W v.toNNReal - r.W 0| < π/9 := fun v hv => hδ' (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; exact hv.2.trans_lt (hT'.trans_le (min_le_left _ _)))
  have hTπ : (T : ℝ) ≤ π/16 := hT'.le.trans (min_le_right _ _)
  have h1 := dim_of_mem hd0 hc.1.cont hc.1.gen0 htip hmem (by exact_mod_cast hT) hTπ fun s hs => (hosc s hs).le
  have h2 := hr hgi T hT hTπ fun v hv => (hosc v hv).trans (by linarith)
  exact absurd (h2.trans h1) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hq.1])).2 hd))

/-- An event for all starts with an interior gap holds for the reciprocal radial path of the ray. -/
theorem ae_inward_ioo (hq : 0 < q) (hρ : -2 < ρ) {S : Set Angle} (hS : MeasurableSet S)
    (hr : ∀ w x, x ∈ Ioo (0 : ℝ) (2*π) → ∀ᵐ r ∂OneRadial q ρ (-μ) w x, r.W ∈ S) :
    ∀ᵐ a ∂wpLaw q ρ μ, (a.inward 0).W ∈ S := by
  have hgapI : ∀ᵐ a ∂wpLaw q ρ μ, a.X 0 ∈ Ioo 0 (2 * π) := by
    have h1 : gapLaw q ρ μ ≪ volume.restrict (Ioo 0 (2 * π)) :=
      (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
    have h2 : ∀ᵐ y ∂gapLaw q ρ μ, y ∈ Ioo 0 (2 * π) := h1.ae_le (ae_restrict_mem measurableSet_Ioo)
    rw [← N56_1Fin.gap_law hq hρ] at h2
    exact ae_of_ae_map (measurable_snd.comp (N73_1Fin.measurable_st 0)).aemeasurable h2
  obtain ⟨-,hgen,hall⟩ := N73_1Fin.wp_law μ hq hρ
  obtain ⟨-,-,-,-,-,-,hK⟩ := hall 0
  let B : Set Radial := Radial.W ⁻¹' Sᶜ
  have hBm : MeasurableSet B := N20_1R.measurable_W hS.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : wpLaw q ρ μ {a | a.inward 0 ∈ B} = 0 := by
    have he : {a : PlaneRay | a.inward 0 ∈ B} = {a | a.record ρ 0 ∈ univ ∧ a.inward 0 ∈ B} := by ext a; simp
    rw [he]
    refine h1.trans ?_
    rw [preimage_univ,Measure.restrict_univ,lintegral_congr_ae (g := fun _ => 0) ?_,lintegral_zero]
    filter_upwards [hgapI] with a hX
    have hx : a.v 0+2*π-a.w 0 ∈ Ioo 0 (2*π) := by
      unfold PlaneRay.v
      constructor <;> linarith [hX.1,hX.2]
    have hm := N20_1R.measurable_W
    calc radial q (-μ) (CircleWord.reciprocal (a.w 0) (a.v 0) ρ) B
      _ = ((radial q (-μ) (CircleWord.reciprocal (a.w 0) (a.v 0) ρ)).map Radial.W) Sᶜ :=
        (Measure.map_apply hm hS.compl).symm
      _ = ((OneRadial q ρ (-μ) (a.w 0) (a.v 0+2*π-a.w 0)).map Radial.W) Sᶜ := by
        rw [N20_1R.REC q ρ (-μ) (a.w 0) (a.v 0) hρ (Ioo_subset_Icc_self hx)]
      _ = OneRadial q ρ (-μ) (a.w 0) (a.v 0+2*π-a.w 0) (Radial.W ⁻¹' Sᶜ) := Measure.map_apply hm hS.compl
      _ = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hr (a.w 0) _ hx] with r h1 h2
        exact h2 h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
  by_contra hn
  exact ha hn

/-- The interior trace of the reciprocal path is not larger than the ray. -/
theorem dimH_le_range {e : PlaneRay} (he : e.generated) (hne : ∀ t, e.η t ≠ 0) (A : Set ℝ≥0) :
    dimH (radialTip (e.inward 0).W '' A ∩ D) ≤ dimH (range e.η) := by
  have h1 := (N24_5Ray.atTip_of_generated he 0).1
  have hd := N24_5Ray.differentiableOn_recip h1 (N24_5Ray.zero_mem_trace e 0)
  have hi := N24_5Ray.injOn_recip h1 (N24_5Ray.zero_mem_trace e 0)
  have hrec : ∀ v, N24_5Ray.recip (e.inv 0) (radialTip (e.inward 0).W v) = (e.η v)⁻¹ := fun v => by
    have hstep : e.inv 0 (pt (radialTip (e.inward 0).W v)) = pt (e.η (0+v)) :=
      ((he (0+v)).2.2.2 0 (by linarith [v.coe_nonneg])).2.2.2 v le_rfl |>.2.1
    rw [N24_5Ray.recip_apply,hstep,zero_add]; rfl
  let V : Set ℂ := D ∩ N24_5Ray.recip (e.inv 0) ⁻¹' {0}ᶜ
  have hV : IsOpen V := hd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hsub : radialTip (e.inward 0).W '' A ∩ D ⊆ V := by
    rintro _ ⟨⟨v,-,rfl⟩,hD⟩
    exact ⟨hD,by rw [mem_preimage,hrec]; exact inv_ne_zero (hne v)⟩
  refine (N52_1Fin.le_dimH_image (φ := fun z => (N24_5Ray.recip (e.inv 0) z)⁻¹) hV ((hd.mono inter_subset_left).inv fun z hz => hz.2)
    (fun z hz w hw h => hi hz.1 hw.1 (inv_injective h)) hsub).trans (dimH_mono ?_)
  rintro _ ⟨_,⟨⟨v,-,rfl⟩,-⟩,rfl⟩
  exact ⟨v,by simp only [hrec,inv_inv]⟩

/-- **`TraceStep` holds.** -/
theorem traceStep : TraceStep := by
  intro p hp hq4
  have hq : flowing p.q := ⟨hp.1,hq4⟩
  have hP := N24_5.planeLaw_rayLaw hp
  have h1 : ∀ m : ℕ, ∀ᵐ e ∂p.rayLaw, (e.inward 0).W ∈ (DimEv (1 + p.q/8*(1-1/((m:ℝ)+1))))ᶜ := fun m => by
    have h2 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
    have h3 : 1/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    have h4 : 0 < p.q/8 := by linarith [hp.1]
    exact ae_inward_ioo hp.1 hp.2 (measurableSet_dimEv _).compl fun w x hx => ae_not_dimEv hq hp.2 hx
      (by have := mul_nonneg h4.le (sub_nonneg.2 h3); linarith) (by have := mul_pos h4 h2; linarith)
  filter_upwards [ae_all_iff.2 h1,hP.2.1,ae_nonzero_rayLaw hp] with e h1 he hne
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 + p.q/8*(1-1/((m:ℝ)+1)))) atTop (𝓝 (ENNReal.ofReal (1+p.q/8))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)).const_mul (p.q/8)).const_add (1:ℝ)
  refine le_of_tendsto' hlim fun m => ?_
  by_contra hlt
  obtain ⟨hWc,hvalid,hlife⟩ := N29_1.inward_good_at he.1 0
  refine h1 m (mem_dimEv ?_ hWc (fun v => hvalid.2 v (by rw [hlife]; exact ENNReal.coe_lt_top)) ?_ fun T hT hTπ hosc =>
    (dimH_le_range he.1 hne _).trans (not_le.1 hlt).le)
  · have h3 : 1/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    have := mul_nonneg (by linarith [hp.1] : 0 ≤ p.q/8) (sub_nonneg.2 h3)
    linarith
  · have h : {v : ℝ≥0 | (v : ℝ≥0∞) < (e.inward 0).life} = univ := by ext v; simp [hlife]
    exact continuousOn_univ.1 (h ▸ hvalid.1)

end IGBlueprint.Lib.N56_6Fin
