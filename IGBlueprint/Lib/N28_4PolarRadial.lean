import IGBlueprint.Lib.ChartFinC
import IGBlueprint.Lib.N28_4PolarThin
import IGBlueprint.Lib.N28_4PolarWindow
import IGBlueprint.RadialMarkov

/-!
# The radial tip curve with one force point has zero area, for `κ < 4`

The canonical chordal windows of the radial driver carry traces of zero area
(`ChartInst.ae_canonW_thin`); `volume_range_radialTip_of_thin` glues the windows.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.WinDet IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew IGBlueprint.Lib.ChartInst

def CanonThin (W : Angle) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ k : ℤ, ∀ n : ℕ,
    (∀ r ∈ Icc 0 T, Yp (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) r
      ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
    ∃ A0 : ℝ, 0 < A0 ∧ ∃ η : ℝ → ℂ,
      InteractingSLE.IsLoewnerTraceLT
        (chD A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T)
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T) η ∧
      ContinuousOn η (Icc 0
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T)) ∧
      volume (η '' Icc 0
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T) ∩
          QuantumZipper.H) = 0

theorem winThinE_of_canonThin {W : Angle} (hW : Continuous W) {s : ℝ≥0} {T x : ℝ} (hT : 0 ≤ T)
    (h : CanonThin W s T x) : WinThinE W s T x := by
  intro θ h0 hd hs
  have hw := continuous_wOf hW s
  obtain ⟨k, n, hkn⟩ := pole_canon (w := wOf W s) hw hT h0 hd hs
  set ε0 : ℝ := 1 / ((n : ℝ) + 1) with hε0def
  set ε : ℝ := ε0 / 4 with hεdef
  set y0 := x - wOf W s 0 - 2 * π * k with hy0
  have hε0 : 0 < ε0 := by positivity
  have hε01 : ε0 ≤ 1 := by
    rw [hε0def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hε : 0 < ε := by positivity
  have hεπ : ε < π := by linarith [Real.pi_gt_three]
  have hin0 : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε0 (2 * π - ε0) := fun r hr =>
    (hkn r hr).2
  have hin : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε (2 * π - ε) := fun r hr =>
    ⟨by linarith [(hin0 r hr).1], by linarith [(hin0 r hr).2]⟩
  obtain ⟨A0, hA0, η, hη, hηc, hthin⟩ := h k n hin0
  have hk : x - wOf W s 0 - y0 = 2 * π * k := by rw [hy0]; ring
  have hwW : ∀ r, 0 ≤ r → wOf W s r = shiftW W s r.toNNReal := fun r _ => rfl
  have hz : ∀ r ∈ Icc 0 T, zc θ (shiftW W s) r = Zp ε y0 (wOf W s) r := fun r hr => by
    have := zc_eq_of_inside (x := x) hwW hk hr.1 (hin r hr)
    rw [zc] at this ⊢
    rw [(hkn r hr).1]
    exact this
  have hwin : IsWindow (shiftW W s) T θ (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s))
      (up A0 ε y0 (wOf W s)) := by
    refine ⟨hT, hw.continuousOn, hd, hs, fun r _ => Ap_pos hA0 r, fun r hr => ?_, fun r hr => ?_,
      fun r hr => ?_, by simp [up]⟩
    · rw [hz r hr]; exact hasDerivWithinAt_Ap hw hε hεπ hT hr
    · rw [hz r hr]; exact hasDerivWithinAt_Cp hw hε hεπ hT hr
    · rw [udot, hz r hr]; exact hasDerivWithinAt_up hw hε hεπ hT hr
  have hcd : chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ (shiftW W s)
      (up A0 ε y0 (wOf W s)) T = chD A0 ε y0 (wOf W s) T := by
    funext v
    have hmem : max 0 (min T (invClock (up A0 ε y0 (wOf W s)) T v)) ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    rw [chordDriver, wch, hz _ hmem, chD]
  refine ⟨Ap A0 ε y0 (wOf W s), Cp A0 ε y0 (wOf W s), up A0 ε y0 (wOf W s), hwin, ?_, η, ?_, ?_, hthin⟩
  · rw [hwin.chordDriver_zero, wch, hz 0 ⟨le_rfl, hT⟩, Ap_zero, Cp_zero]; ring
  · rw [hcd]; exact hη
  · exact hηc


section Radial

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- **Canonical window traces of the radial driver**, almost surely, for every window from `s`
with a pole avoiding the force point. -/
theorem ae_canonThin (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, AvoidsMod z ((radProc q ρ μ w x B ω).V 0 s) →
      CanonThin (radProc q ρ μ w x B ω).W s T z := by
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P s with h𝓗s
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ x B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ x B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hwm : StronglyAdapted 𝓗s (wS q ρ μ w x B s) := fun r =>
    (measurable_wS hBm hBc hρ s r).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s (gS q ρ μ w x B s) := fun r =>
    (measurable_gS hBm hBc hρ s r).stronglyMeasurable
  set cap : ℝ≥0 := T.toNNReal + 1 with hcap
  have hcap0 : 0 < cap := by positivity
  have hTc : T < (cap : ℝ) := by
    rw [hcap, NNReal.coe_add, Real.coe_toNNReal _ hT, NNReal.coe_one]; linarith
  have hAll : ∀ k : ℤ, ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ Nᶜ →
      y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
        Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) →
      Real.sin ((y0 (prmOf z k n) (wS q ρ μ w x B s) ω - gS q ρ μ w x B s 0 ω) / 2) ≠ 0 →
      CanonWThin (prmOf z k n) cap (a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s))
        (wS q ρ μ w x B s) ω := fun k n => by
    have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith [Real.pi_gt_three]
    exact ae_canonW_thin (𝓗 := 𝓗s) (μ := μ) hq hε hε4 hρ hcap0 hwm (continuous_wS hBc hρ s) hgm
      (continuous_gS hBc hρ s) (isFilteredBrownianReal_βS hB hBm hBc hρ hx s)
      (continuous_βS hBc s) (βS_zero s) hGd
      (fun ω hω => goodPath_of_goodE hq.1 hρ hBc (hGood ω hω) s)
      (fun ω hω T hT => gapOn_of_goodE hq.1 hρ hBc (hGood ω hω) s hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n, hNc]
    with ω hall hω havoid k n hin
  have hy0 := y0_wS (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) s z k n ω
  have h4 : 4 * (1 / ((n : ℝ) + 1) / 4) = 1 / ((n : ℝ) + 1) := by ring
  have hin' : ∀ r ∈ Icc 0 T, Yp (prmOf z k n).ε (y0 (prmOf z k n) (wS q ρ μ w x B s) ω)
      (rp (wS q ρ μ w x B s) ω) r ∈
        Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := fun r hr => by
    rw [hy0, rp_wS]
    show Yp (1 / ((n : ℝ) + 1) / 4) _ _ r ∈
      Icc (4 * (1 / ((n : ℝ) + 1) / 4)) (2 * π - 4 * (1 / ((n : ℝ) + 1) / 4))
    rw [h4]
    exact hin r hr
  have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
  have hεπ : (prmOf z k n).ε < π := by
    simp only [prmOf]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hy4 : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := by
    have := hin' 0 ⟨le_rfl, hT⟩
    rwa [Yp_zero (continuous_wS hBc hρ s) hε hεπ] at this
  obtain ⟨η', h1, h2, h3⟩ := hall k n hω hy4 (sin_ne_of_avoids s z k n havoid) T hT hTc hin'
  have hyI : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  refine ⟨a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) ω, aOf_pos hyI, η', ?_, ?_, ?_⟩
  · rw [hy0, rp_wS] at h1; exact h1
  · rw [hy0, rp_wS] at h2; exact h2
  · rw [hy0, rp_wS] at h3; exact h3

end Radial

end IGBlueprint.Lib.N28_4

namespace IGBlueprint.Lib.N28_4.PolarPieces

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ChartInst IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.RadSew IGBlueprint.Lib.WinDet

open QuantumZipper.RS (CPath) in
/-- **The tip curve of one-force-point radial SLE has zero area**, for `κ < 4`. -/
theorem radial_area {q ρ μ w x : ℝ} (hq : 0 < q) (hq4 : q < 4) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2*Real.pi)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, volume (r.tip '' Ioi 0) = 0 := by
  change ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ), volume (r.tip '' Ioi 0) = 0
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  have hc := RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0
    (p := fun r => Continuous r.W)
    (Eventually.of_forall fun f => (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1)
  have hAll (s T z : ℚ) : ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ),
      0 ≤ s → 0 < T → AvoidsMod z (r.V 0 (s : ℝ).toNNReal) →
      WinThinE r.W (s : ℝ).toNNReal T z := by
    by_cases hT : 0 < T
    swap
    · exact Eventually.of_forall fun _ _ h => (hT h).elim
    have hT' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT.le
    have hWin := RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0
      (p := fun r => AvoidsMod (z : ℝ) (r.V 0 (s : ℝ).toNNReal) →
        WinThinE r.W (s : ℝ).toNNReal (T : ℝ) (z : ℝ)) (by
        filter_upwards [ae_canonThin (μ := μ) (w := w) ⟨hq, hq4⟩ hρ hx hB
          RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0
          (s : ℝ).toNNReal hT' (z : ℝ)] with f hf havoid
        exact winThinE_of_canonThin (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1
          hT' (hf havoid))
    exact hWin.mono fun _ h _ _ => h
  filter_upwards [hc, ae_all_iff.2 fun s => ae_all_iff.2 fun T => ae_all_iff.2 fun z => hAll s T z]
    with r hW htr
  exact measure_mono_null (image_subset_range _ _)
    (volume_range_radialTip_of_thin hW (r.V 0) htr)

end IGBlueprint.Lib.N28_4.PolarPieces
