import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N23_1TargetWindow
import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib OneRad OneLaw ChartRad ChartProc ChartInst RadSew WinDet GapPath

/-- The observable access at a cut is formed entirely from the
original driver stopped at that deterministic capacity. -/
def cutAccess (s : ℝ≥0) (y : ℂ) (W : Angle) : ℂ :=
  accessRead s y (fun r => W (min r s))

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

theorem measurable_cutAccess (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (s : ℝ≥0) (y : ℂ) :
    Measurable[ChartRad.𝓗 q ρ μ x hBm hBc hρ P s 0]
      (fun ω => cutAccess s y (radProc q ρ μ w x B ω).W) := by
  apply (measurable_accessRead s y).comp
  refine (@measurable_pi_iff Ω ℝ≥0 (fun _ => ℝ) (ChartRad.𝓗 q ρ μ x hBm hBc hρ P s 0) _ _).2 ?_
  intro r
  have hle : radFilt q ρ μ x hBm hBc hρ (min r s) ≤ ChartRad.𝓗 q ρ μ x hBm hBc hρ P s 0 :=
    ((radFilt q ρ μ x hBm hBc hρ).mono (min_le_right _ _)).trans
      (by simpa only [add_zero] using ChartRad.le_𝓗 (q := q) (ρ := ρ) (μ := μ) (x := x) (P := P) hBm hBc hρ s 0)
  exact (measurable_radW hBm hBc hρ (min r s)).mono hle le_rfl

/-- For a deterministic cut and pole, every cleared canonical window
avoids the single access read from the original past, conditional on
that readout being a nonseed boundary point different from the pole. -/
theorem ae_cut_window_avoids (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) (pole : ℝ) (k : ℤ) (n : ℕ) (target : ℂ) :
    ∀ᵐ ω ∂P, let r := radProc q ρ μ w x B ω
      let Z := cutAccess s target r.W
      AvoidsMod pole (r.V 0 s) → Z ∈ circle → Z ≠ cis pole → Z ≠ cis (r.W s) →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (pole - wOf r.W s 0 - 2*π*k)
        (wOf r.W s) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      ∀ u : ℝ≥0, (u : ℝ) ≤ T → diskGenerated (shiftW r.W s) u ∧ radialTip (shiftW r.W s) u ≠ Z := by
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P s with h𝓗s
  let Z := fun ω => cutAccess s target (radProc q ρ μ w x B ω).W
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
  have hZm : Measurable[𝓗s 0] Z := measurable_cutAccess hBm hBc hρ s target
  have h4 : 4*p.ε = 1 / ((n : ℝ)+1) := by dsimp [p,prmOf]; ring
  have hpole : p.x = pole := rfl
  have hCanon := ae_canonW_polarity (𝓗 := 𝓗s) (p := p) (μ := μ) (cap := 1) hq hε hε4 hρ
    (by norm_num) hwm hwc hgm (continuous_gS hBc hρ s)
    (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
    (fun ω hω => goodPath_of_goodE hq.1 hρ hBc (hGood ω hω) s)
    (fun ω hω T hT => gapOn_of_goodE hq.1 hρ hBc (hGood ω hω) s hT)
    (measurable_targetCoord (p := p) hwm hwc hgm hε hεπ hZm)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hCanon,hNc] with ω hCanon hω
  dsimp only
  intro hav hz hzp hz0 T hT hTc hin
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
  have hz0' : Z ω ≠ cis (ws 0 ω) := by
    change Z ω ≠ cis ((radProc q ρ μ w x B ω).W (s+0))
    rwa [add_zero]
  exact radial_avoids_of_canon (cap := 1) (hwc ω) hε hεπ ha hT (by simpa only [NNReal.coe_one] using hTc) hin' hz hzp hz0' hpo

end IGBlueprint.Lib.N23_1
