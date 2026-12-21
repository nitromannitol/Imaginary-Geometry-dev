import IGBlueprint.Lib.N23_1RelativeGeometry
import IGBlueprint.Lib.N23_1WindowRotation
import IGBlueprint.Lib.N23_1DyadicFrontier
import IGBlueprint.Lib.N20_0GapMarginal
import IGBlueprint.Lib.N20_0View
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N20_0 WinDet RadSew

/-! The actual rational windows and force reads are also retained for
subsequent physical closing-time geometry. -/
theorem ae_phaseDriver_window_data {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ,
      let X := entranceGap q ρ μ B ω
      let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) X
      let e : PlaneRay := ⟨U,X,exteriorTipM U⟩
      ∀ s : ℚ, let W := (e.inward s).W
        let g : Angle := fun r => 2*π-X ((s : ℝ)+r)
        Continuous W ∧ Continuous g ∧ (∀ r,diskGenerated W r) ∧ LocalWindowFull W g ∧
          (∀ a : ℚ,0≤a → g ((a:ℝ).toNNReal)∈Ioo 0 (2*π)) := by
  have hAll := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun pole : ℚ =>
    ae_relative_window_full (μ := μ) hq hρ hBm hBc hB (s : ℝ) pole 0 0
  have hSep := ae_all_iff.2 fun s : ℚ => ae_entranceGap_interior (μ := μ) hq.1 hρ hBm hBc hB hB₀ (s : ℝ)
  filter_upwards [hAll,hSep,ae_generated_phaseDriver (μ := μ) hq.1 hρ hBm hBc hB,
    ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB] with ω hAll hSep hGen hGap θ
  dsimp only
  let X := entranceGap q ρ μ B ω
  let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) X
  let e : PlaneRay := ⟨U,X,exteriorTipM U⟩
  have he : e.generated := hGen θ
  have hU : Continuous U := N24_5.continuous_U_of_generated he
  intro s
  let W := (e.inward s).W
  let g : Angle := fun r => 2*π-X ((s : ℝ)+r)
  have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hg : Continuous g := continuous_const.sub (hGap.1.comp (continuous_const.add NNReal.continuous_coe))
  have hgen (r : ℝ≥0) : diskGenerated W r := (((he ((s : ℝ)+r)).2.2.2 s (le_add_of_nonneg_right r.2)).2.2.2 r le_rfl).1
  have hG (a : ℚ) (ha : 0 ≤ a) : g ((a : ℝ).toNNReal) ∈ Ioo 0 (2*π) := by
    have hx := hSep (s+a)
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    change 2*π-X ((s : ℝ)+((a : ℝ).toNNReal : ℝ)) ∈ Ioo 0 (2*π)
    rw [Real.coe_toNNReal _ ha']
    push_cast at hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hwin : LocalWindowFull W g := by
    intro a ha
    dsimp only
    intro T hT hT1 hTc hosc
    let a' := (a : ℝ).toNNReal
    let b : ℚ := s+a
    let R : Angle := fun r => relativeDriver q ρ μ B (b : ℝ) r ω
    let f : Angle := fun r => 2*π-X ((b : ℝ)+r)
    let c := W a'
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hab : (b : ℝ) = (s : ℝ)+(a' : ℝ) := by change ((s+a : ℚ) : ℝ) = (s : ℝ)+((a : ℝ).toNNReal : ℝ); push_cast; rw [Real.coe_toNNReal _ ha']
    have hR (r : ℝ≥0) : R r = -(U ((b : ℝ)+r)-U b) := relativeDriver_eq_phaseDriver q ρ μ θ B b r ω
    have hR0 : R 0 = 0 := by rw [hR]; simp
    have hRc : Continuous R := by
      rw [show R = fun r : ℝ≥0 => -(U ((b : ℝ)+r)-U b) from funext hR]
      exact ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const).neg
    have hWshift : (fun r => c+R r) = shiftW W a' := by
      funext r
      rw [hR,hab]
      dsimp [c,W,PlaneRay.inward,shiftW,e]
      change _ = e.w s-(U ((s : ℝ)+((a'+r : ℝ≥0) : ℝ))-U s)
      push_cast
      rw [show (s : ℝ)+(a' : ℝ)+(r : ℝ) = (s : ℝ)+((a' : ℝ)+r) by ring]
      ring
    have hgshift : f = shiftW g a' := by
      funext r
      dsimp [f,g,shiftW]
      rw [hab]
      push_cast
      rw [add_assoc]
    obtain ⟨pole,hpole1,hpole2,havoid⟩ := exists_rat_avoids
      (show π/2 < 3*π/2 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (f 0)
    have hy : (pole : ℝ) ∈ Icc (π/2) (3*π/2) := ⟨hpole1.le,hpole2.le⟩
    have hclear := canonical_window_clear_of_osc (continuous_wOf hRc 0) hy hT.le hTc (fun r hr => by
      have hh := hosc r hr
      have h := congrFun hWshift r.toNNReal
      change c+R r.toNNReal = W (a'+r.toNNReal) at h
      change |W (a'+r.toNNReal)-c| ≤ 1/4 at hh
      rw [←h,add_sub_cancel_left] at hh
      simpa [wOf,shiftW,hR0] using hh)
    have hloc := hAll b pole
    dsimp only at hloc
    have hloc' := hloc havoid T hT hT1 (by simpa using hclear)
    obtain ⟨hgeom,hread,hc⟩ := hloc'
    have hgen' (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : diskGenerated (fun r => c+R r) r := by
      rw [hWshift]
      apply (diskGenerated_of_cis (W := shiftW W a') (V := exteriorDriver U b) (fun v => ?_) r).2
      · exact (exteriorGenerated_of_generated he b).2 r
      · rw [show exteriorDriver U b v = exteriorDriver U s (a'+v) by
          dsimp [exteriorDriver]; rw [hab]; push_cast; rw [add_assoc]]
        exact inward_cis_exteriorDriver e s (a'+v)
    have hgeom' := RadialWindowGeometry.rotate hgeom hRc c hgen'
    have hread' := RadialWindowForceRead.rotate hread hRc c hgeom.1 hgen'
    have htip (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : radialTip (fun r => c+R r) r = cis c*radialTip R r :=
      N20_1.radialTip_rotate hRc (hgeom.1 r hr) c (hgen' r hr)
    have hc' : ContinuousOn (radialTip (fun r => c+R r)) {r : ℝ≥0 | (r : ℝ) ≤ T} :=
      (continuousOn_const.mul hc).congr htip
    rw [hWshift] at hgeom' hread' hc'
    change RadialWindowForceRead (shiftW W a') f T at hread'
    rw [hgshift] at hread'
    refine ⟨c+pole,pole,hy,rfl,?_,hread',hc'⟩
    simp only [Int.cast_zero,mul_zero,sub_zero] at hgeom'
    change RadialWindowGeometry (shiftW W a') (c+pole) pole (f 0) T at hgeom'
    rw [hgshift] at hgeom'
    simpa [shiftW] using hgeom'
  exact ⟨hW,hg,hgen,hwin,hG⟩

/-- The stationary Brownian construction has simultaneous separated
rational cuts and relative chart records. Each rational inward restart
has a simple full periodic frontier on every integer horizon. -/
theorem ae_phaseDriver_frontiers {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ,
      let X := entranceGap q ρ μ B ω
      let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) X
      let e : PlaneRay := ⟨U,X,exteriorTipM U⟩
      ∀ (s : ℚ), ∀ N : ℕ, PeriodicFrontier (e.inward s).W (fun r => 2*π-X ((s : ℝ)+r)) N := by
  filter_upwards [ae_phaseDriver_window_data (μ:=μ) hq hρ hBm hBc hB hB₀] with ω h θ
  dsimp only
  intro s N
  obtain ⟨hW,hg,hgen,hwin,hG⟩ := h θ s
  exact periodicFrontier_integer_of_local hW hg hgen hwin hG N

end IGBlueprint.Lib.N23_1
