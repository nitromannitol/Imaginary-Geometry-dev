import IGBlueprint.Lib.N20_0Relative
import IGBlueprint.Lib.N23_1CutGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N20_0 OneRad ChartRad ChartProc ChartPath ChartInst RadSew WinDet

variable {Ω : Type} [MeasurableSpace Ω]

/-- The stopped canonical record comparison on the stationary relative
Brownian driver, with its random initial gap. -/
theorem ae_relative_window_full {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P)
    (s z : ℝ) (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, let W : Angle := fun u => relativeDriver q ρ μ B s u ω
      let g : Angle := fun u => 2*π-entranceGap q ρ μ B ω (s+u)
      AvoidsMod z (g 0) → ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) (z-2*π*k) (wOf W 0) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry W z (z-2*π*k) (g 0) T ∧ RadialWindowForceRead W g T ∧
      ContinuousOn (radialTip W) {r : ℝ≥0 | (r : ℝ) ≤ T} := by
  classical
  let X := entranceGap q ρ μ B
  let C := entranceFuture B s
  let G := relativeDriver q ρ μ B s
  let E := (toMeasurable P {ω | ¬GoodGap q ρ μ (X ω s) (fun u => C u ω) (fun u : ℝ≥0 => X ω (s + u))})ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff, show {ω | ω ∉ E} = toMeasurable P {ω | ¬GoodGap q ρ μ (X ω s) (fun u => C u ω)
      (fun u : ℝ≥0 => X ω (s + u))} by ext ω; simp [E], measure_toMeasurable]
    exact ae_iff.1 (ae_entranceGap_goodFrom hq.1 hρ hBm hBc hB s)
  have hgood (ω : Ω) (hw : ω ∈ E) : GoodGap q ρ μ (X ω s) (fun u => C u ω) (fun u : ℝ≥0 => X ω (s + u)) := by
    by_contra h
    exact hw (subset_toMeasurable _ _ h)
  let H := RMk.hullFilt (entranceFiltration hBm s) P
  have hE0 : MeasurableSet[H 0] E := by
    refine MeasurableSpace.measurableSet_inf.2 ⟨hEm, ⟨univ, MeasurableSet.univ, ?_⟩⟩
    filter_upwards [hEa] with ω hw
    simp [hw]
  let w (u : ℝ≥0) (ω : Ω) := if ω ∈ E then G u ω else 0
  let g (u : ℝ≥0) (ω : Ω) := if ω ∈ E then 2 * π - X ω (s + u) else π
  let β (u : ℝ≥0) (ω : Ω) := -C u ω
  have hC := isFilteredBrownianReal_entranceFuture hBm hB s (P := P)
  have hCH : IsFilteredBrownianReal H C P := by
    refine ⟨hC.1, fun u => (hC.2.1 u).mono (RMk.le_hullFilt _ _ u) le_rfl, fun u v huv => ?_⟩
    exact (RMk.indep_hull (hC.2.2 u v huv).symm).symm
  have hβ : IsFilteredBrownianReal H β P := hCH.neg
  have hCc (ω : Ω) : Continuous (C · ω) := ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβc (ω : Ω) : Continuous (β · ω) := (hCc ω).neg
  have hβ0 (ω : Ω) : β 0 ω = 0 := by simp [β, C, entranceFuture]
  have hXm (u : ℝ≥0) : Measurable[H u] (fun ω => X ω (s + u)) := measurable_entranceGap_hull hρ hBm hBc hB s u
  have hX₀ (u : ℝ≥0) : Measurable[H u] (fun ω => X ω s) := by
    simpa only [NNReal.coe_zero, add_zero] using (hXm 0).mono (H.mono bot_le) le_rfl
  have hwm : StronglyAdapted H w := fun u =>
    (Measurable.ite (H.mono zero_le _ hE0)
      ((measurable_const.mul ((hXm u).sub (hX₀ u))).sub
      (measurable_const.mul ((measurable_const.mul (hCH.2.1 u)).add measurable_const))) measurable_const).stronglyMeasurable
  have hgm : StronglyAdapted H g := fun u =>
    (Measurable.ite (H.mono zero_le _ hE0) (measurable_const.sub (hXm u)) measurable_const).stronglyMeasurable
  have hwc (ω : Ω) : Continuous (w · ω) := by
    by_cases hw : ω ∈ E
    · simp only [w, if_pos hw, G, relativeDriver, X, C]
      exact (continuous_const.mul ((hgood ω hw).1.sub continuous_const)).sub
        (continuous_const.mul ((continuous_const.mul (hCc ω)).add (continuous_const.mul NNReal.continuous_coe)))
    · simp only [w, if_neg hw]; exact continuous_const
  have hgc (ω : Ω) : Continuous (g · ω) := by
    by_cases hw : ω ∈ E
    · simp only [g, if_pos hw]
      exact continuous_const.sub (hgood ω hw).1
    · simp only [g, if_neg hw]; exact continuous_const
  have hY (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) :
      g u ω = 2 * π - X ω (s + u) := if_pos hw
  have hnc (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) : noCollisionTime (fun v => g v ω) u := by
    rw [show (fun v => g v ω) = fun v : ℝ≥0 => 2 * π - X ω (s + v) from funext (hY ω hw)]
    exact N21_3.noCollisionTime_reflect ((hgood ω hw).2.2.1 u)
  have hcot (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) : cotInt (fun v => g v ω) u = -cotInt (fun v => X ω (s + v)) u := by
    simp only [cotInt, hY ω hw, N21_3.cot_two_pi_sub, intervalIntegral.integral_neg]
  have hwEq (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) :
      w u ω = Real.sqrt q * β u ω + q * (-μ) * u - ρ / 2 * cotInt (fun v => g v ω) u := by
    rw [show w u ω = G u ω from if_pos hw]
    change relativeDriver q ρ μ B s u ω = _
    rw [relativeDriver_eq_phaseDriver q ρ μ 0 B s u ω,
      phaseDriver_delta (θ := 0) hρ (hgood ω hw) u, hcot ω hw u]
    dsimp [β, C, entranceFuture, X]
    ring
  have hpath (ω : Ω) (hw : ω ∈ E) : GoodPath q (-μ) ρ (rp w ω) (rp g ω) (rp β ω) := by
    have hw₀ : w 0 ω = 0 := by simp [w, hw, G, relativeDriver, C, entranceFuture]
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · simpa only [rp, Real.toNNReal_zero, hw₀, zero_add, Real.coe_toNNReal _ hr, cotInt, kg] using hwEq ω hw r.toNNReal
    · have hc := GapContraction.intervalIntegrable_cot (hgc ω) (hnc ω hw r.toNNReal)
      change IntervalIntegrable (fun v : ℝ => Real.cot (g v.toNNReal ω / 2)) volume 0 r
      simpa only [Real.coe_toNNReal _ hr] using hc
  have hgap (ω : Ω) (hw : ω ∈ E) (T : ℝ) (hT : 0 ≤ T) : GapOn (rp w ω) (rp g ω) T := by
    have hw₀ : w 0 ω = 0 := by simp [w, hw, G, relativeDriver, C, entranceFuture]
    refine ⟨continuous_rp hgc ω, fun r => ?_, fun r hr => ?_, ?_, (hpath ω hw).gi T hT, ?_⟩
    · rw [rp, hY ω hw]
      exact ⟨by linarith [((hgood ω hw).2.1 r.toNNReal).2], by linarith [((hgood ω hw).2.1 r.toNNReal).1]⟩
    · simp only [rp, Real.toNNReal_zero, kg]
      change g r.toNNReal ω = g 0 ω - (w r.toNNReal ω - w 0 ω) +
        ∫ v in (0 : ℝ)..r, Real.cot (g v.toNNReal ω / 2)
      have hi : (∫ v in (0 : ℝ)..r, Real.cot (g v.toNNReal ω / 2)) = cotInt (fun u => g u ω) r.toNNReal := by
        simp only [cotInt, Real.coe_toNNReal _ hr.1]
      rw [hi, hY ω hw r.toNNReal, hY ω hw 0, hw₀, hwEq ω hw r.toNNReal, hcot ω hw]
      have h := (hgood ω hw).2.2.2 r.toNNReal
      change X ω (s + (r.toNNReal : ℝ)) = X ω s - Real.sqrt q * C r.toNNReal ω - q * μ * r.toNNReal +
        (ρ + 2) / 2 * cotInt (fun v => X ω (s + v)) r.toNNReal at h
      rw [h]
      simp only [β, NNReal.coe_zero, add_zero]
      ring
    · have ha := (hnc ω hw T.toNNReal).1
      rw [Real.coe_toNNReal _ hT, ae_restrict_iff' measurableSet_Icc] at ha
      exact ha
    · simpa only [rp, Real.coe_toNNReal _ hT] using ChartRad.intervalIntegrable_csc (hgc ω) (hnc ω hw T.toNNReal)
  let p := prmOf z k n
  have hε : 0 < p.ε := by simp [p,prmOf]; positivity
  have hε4 : 4*p.ε ≤ π := by
    simp only [p,prmOf]
    have h1 : 1 / ((n : ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hεπ : p.ε < π := by linarith
  have h4 : 4*p.ε = 1/((n : ℝ)+1) := by dsimp [p,prmOf]; ring
  have hCanon := ae_canonW_geometry (𝓗 := H) (p := p) (μ := -μ) (cap := 1) hq hε hε4 hρ
    (by norm_num) hwm hwc hgm hgc hβ hβc hβ0 hE0 hpath hgap
  filter_upwards [hCanon,hEa] with ω hCanon hω
  dsimp only
  intro hav T hT hTc hin
  have hw₀ : w 0 ω = 0 := by simp [w,hω,G,relativeDriver,C,entranceFuture]
  have hw' : (fun u => w u ω) = (fun u => G u ω) := funext fun u => if_pos hω
  have hg' : (fun u => g u ω) = (fun u : ℝ≥0 => 2*π-X ω (s+u)) := funext fun u => if_pos hω
  have hy0 : y0 p w ω = z-2*π*k := by simp [p,prmOf,y0,hw₀]
  have hrp : rp w ω = wOf (fun u => G u ω) 0 := by funext r; simp [rp,wOf,shiftW,w,hω]
  have hin' : ∀ a ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) a ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    intro a ha
    rw [hy0,hrp,h4]
    exact hin a ha
  have hy4 : y0 p w ω ∈ Icc (4*p.ε) (2*π-4*p.ε) := by
    have hh := hin' 0 ⟨le_rfl,hT.le⟩
    rwa [ChartInst.Yp_zero hwc hε hεπ] at hh
  have hyI : y0 p w ω ∈ Ioo 0 (2*π) := ⟨by linarith [hy4.1],by linarith [hy4.2]⟩
  have hsin : Real.sin ((y0 p w ω-g 0 ω)/2) ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.1 he
    simp only [NNReal.coe_zero,add_zero] at hav
    apply hav (k+j)
    rw [hy0,hY ω hω] at hj
    dsimp [X] at hj
    simp only [NNReal.coe_zero,add_zero] at hj
    push_cast
    linarith
  have ha : 0 < a0F p w g ω := aOf_pos hyI
  have hpo := hCanon hω hy4 hsin
  have hgeom := radial_geometry_of_canon (cap := 1) (hwc ω) hε hεπ ha hT
    (by simpa only [NNReal.coe_one] using hTc) hin' hpo
  refine ⟨?_,?_,?_⟩
  · rw [hw',hy0,hY ω hω] at hgeom
    exact hgeom
  · intro t τ ht hτt hcircle hlast
    obtain ⟨η,hη,hηc,side,hside,hcontact⟩ := hpo T hT.le (by simpa only [NNReal.coe_one] using hTc) hin'
    have hs' : 0 < side.sign*Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := by
      rw [bb,ChartInst.Yp_zero hwc hε hεπ,rp_zero]
      exact hside
    have hcircle' : radialTip (fun u => w u ω) τ ∈ circle := by rw [hw']; exact hcircle
    have hlast' (r : ℝ≥0) (hr : r ≤ t) (hrc : radialTip (fun u => w u ω) r ∈ circle) : r ≤ τ := by
      rw [hw'] at hrc; exact hlast r hr hrc
    have hread := radial_signed_force_eq_last_contact (hwc ω) hε hεπ ha hT hin' (hgap ω hω T hT.le) hs'
      hη hηc hcontact ht hτt hcircle' hlast'
    -- Make the two path equalities explicit at the force-reading arguments.
    change radialInv (fun u => w u ω) t (cis ((fun u => w u ω) t+(fun u => g u ω) t)) =
      (if τ = 0 then cis ((fun u => w u ω) 0+(fun u => g u ω) 0) else radialTip (fun u => w u ω) τ) at hread
    rw [hw',hg'] at hread
    exact hread
  · obtain ⟨hw,h0,hcd,-,-⟩ := canonical_window (hwc ω) hε hεπ ha hT hin'
    obtain ⟨η,hη,hηc,-,-,-⟩ := hpo T hT.le (by simpa only [NNReal.coe_one] using hTc) hin'
    have hh := hw.continuousOn_radialTip h0 (hcd.symm ▸ hη) hηc
    rw [hw'] at hh
    exact hh

end IGBlueprint.Lib.N23_1
