import IGBlueprint.Lib.N23_1LastForceRead
import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath OneRad OneLaw ChartRad ChartProc ChartInst RadSew WinDet GapPath

/-- The physical force impression at each interior horizon reads the
last circle contact, or the initial force in the absence of a hit. -/
def RadialWindowForceRead (W g : Angle) (T : ℝ) : Prop :=
  ∀ (t τ : ℝ≥0), (t : ℝ) < T → τ ≤ t → radialTip W τ ∈ circle →
    (∀ r ≤ t, radialTip W r ∈ circle → r ≤ τ) →
    radialInv W t (cis (W t+g t)) = if τ = 0 then cis (W 0+g 0) else radialTip W τ

/-- Contact geometry of the actual driver after a deterministic cut,
for every smaller cleared window in a fixed rational pole chart. -/
theorem ae_cut_window_geometry_full {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}
    (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      AvoidsMod pole (r.V 0 s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW r.W s) pole (pole-wOf r.W s 0-2*π*k) (r.V 0 s-r.W s) T ∧
      RadialWindowForceRead (shiftW r.W s) (fun t => r.V 0 (s+t)-r.W (s+t)) T ∧
      ContinuousOn (radialTip (shiftW r.W s)) {r : ℝ≥0 | (r : ℝ) ≤ T} := by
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
  have hCanon := ae_canonW_geometry (𝓗 := 𝓗s) (p := p) (μ := μ) (cap := 1) hq hε hε4 hρ
    (by norm_num) hwm hwc hgm (continuous_gS hBc hρ s)
    (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
    (fun ω hω => goodPath_of_goodE hq.1 hρ hBc (hGood ω hω) s)
    (fun ω hω T hT => gapOn_of_goodE hq.1 hρ hBc (hGood ω hω) s hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hCanon,hNc] with ω hCanon hω
  dsimp only
  intro hav T hT hTc hin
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
  have hpo := hCanon hω hy4 (sin_ne_of_avoids s pole k n hav)
  have ha : 0 < a0F p ws gs ω := aOf_pos hyI
  have hgeom := radial_geometry_of_canon (cap := 1) (hwc ω) hε hεπ ha hT
    (by simpa only [NNReal.coe_one] using hTc) hin' hpo
  change RadialWindowGeometry (shiftW (radProc q ρ μ w x B ω).W s) pole
    (y0 (prmOf pole k n) (wS q ρ μ w x B s) ω) (gS q ρ μ w x B s 0 ω) T at hgeom
  rw [hy0,gS,add_zero] at hgeom
  refine ⟨hgeom,?_,?_⟩
  · obtain ⟨η,hη,hηc,side,hside,hcontact⟩ := hpo T hT.le (by simpa only [NNReal.coe_one] using hTc) hin'
    have hgap := gapOn_of_goodE (w := w) hq.1 hρ hBc (hGood ω hω) s hT.le
    intro t τ ht hτt hcircle hlast
    have hs' : 0 < side.sign*Real.sin (bb p.ε (y0 p ws ω) (rp ws ω) (rp gs ω) 0) := by
      rw [bb,ChartInst.Yp_zero hwc hε hεπ,rp_zero]
      exact hside
    have hread := radial_signed_force_eq_last_contact (hwc ω) hε hεπ ha hT hin' hgap hs' hη hηc hcontact ht hτt hcircle hlast
    exact hread
  · obtain ⟨hw,h0,hcd,-,-⟩ := canonical_window (hwc ω) hε hεπ ha hT hin'
    obtain ⟨η,hη,hηc,-,-,-⟩ := hpo T hT.le (by simpa only [NNReal.coe_one] using hTc) hin'
    exact hw.continuousOn_radialTip h0 (hcd.symm ▸ hη) hηc

theorem ae_cut_window_geometry_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}
    (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      AvoidsMod pole (r.V 0 s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW r.W s) pole (pole-wOf r.W s 0-2*π*k) (r.V 0 s-r.W s) T ∧
      RadialWindowForceRead (shiftW r.W s) (fun t => r.V 0 (s+t)-r.W (s+t)) T := by
  filter_upwards [ae_cut_window_geometry_full (μ := μ) (w := w) hq hρ hx hB hBm hBc s pole k n] with ω h
  dsimp only at h ⊢
  intro hav T hT hTc hin
  obtain ⟨hgeo,hread,-⟩ := h hav T hT hTc hin
  exact ⟨hgeo,hread⟩

theorem ae_cut_window_geometry {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}
    (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      AvoidsMod pole (r.V 0 s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW r.W s) pole (pole-wOf r.W s 0-2*π*k) (r.V 0 s-r.W s) T := by
  filter_upwards [ae_cut_window_geometry_read (μ := μ) (w := w) hq hρ hx hB hBm hBc s pole k n] with ω h
  dsimp only at h ⊢
  intro hav T hT hTc hin
  exact (h hav T hT hTc hin).1

/-- All deterministic rational cuts and rational cleared pole windows
have the strict contact geometry, simultaneously under the actual law. -/
theorem ae_radial_window_geometry_full {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ (s pole : ℚ), 0 ≤ s → ∀ (k : ℤ) (n : ℕ),
      let s' := (s : ℝ).toNNReal
      AvoidsMod pole (r.V 0 s') →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf r.W s' 0-2*π*k)
        (wOf r.W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW r.W s') pole ((pole : ℝ)-wOf r.W s' 0-2*π*k) (r.V 0 s'-r.W s') T ∧
      RadialWindowForceRead (shiftW r.W s') (fun t => r.V 0 (s'+t)-r.W (s'+t)) T ∧
      ContinuousOn (radialTip (shiftW r.W s')) {r : ℝ≥0 | (r : ℝ) ≤ T} := by
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  letI := hP
  apply RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq.1 hρ hx hB hP0
  have hAll := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun pole : ℚ =>
    ae_all_iff.2 fun k : ℤ => ae_all_iff.2 fun n : ℕ =>
      ae_cut_window_geometry_full (μ := μ) (w := w) hq hρ hx hB RadTransfer.measurable_canonBM0
        RadTransfer.continuous_canonBM0 (s : ℝ).toNNReal (pole : ℝ) k n
  exact hAll.mono fun f hf s pole _ k n => hf s pole k n

theorem ae_radial_window_geometry_read {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ (s pole : ℚ), 0 ≤ s → ∀ (k : ℤ) (n : ℕ),
      let s' := (s : ℝ).toNNReal
      AvoidsMod pole (r.V 0 s') →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf r.W s' 0-2*π*k)
        (wOf r.W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW r.W s') pole ((pole : ℝ)-wOf r.W s' 0-2*π*k) (r.V 0 s'-r.W s') T ∧
      RadialWindowForceRead (shiftW r.W s') (fun t => r.V 0 (s'+t)-r.W (s'+t)) T := by
  filter_upwards [ae_radial_window_geometry_full (μ := μ) (w := w) hq hρ hx] with r h
  dsimp only at h ⊢
  intro s pole hs k n hav T hT hTc hin
  obtain ⟨hgeo,hread,-⟩ := h s pole hs k n hav T hT hTc hin
  exact ⟨hgeo,hread⟩

theorem ae_radial_window_geometry {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ (s pole : ℚ), 0 ≤ s → ∀ (k : ℤ) (n : ℕ),
      let s' := (s : ℝ).toNNReal
      AvoidsMod pole (r.V 0 s') →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf r.W s' 0-2*π*k)
        (wOf r.W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW r.W s') pole ((pole : ℝ)-wOf r.W s' 0-2*π*k) (r.V 0 s'-r.W s') T := by
  filter_upwards [ae_radial_window_geometry_read (μ := μ) (w := w) hq hρ hx] with r h
  dsimp only at h ⊢
  intro s pole hs k n hav T hT hTc hin
  exact (h s pole hs k n hav T hT hTc hin).1

end IGBlueprint.Lib.N23_1
