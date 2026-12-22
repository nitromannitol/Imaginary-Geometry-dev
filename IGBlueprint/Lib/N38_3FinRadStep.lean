import IGBlueprint.Lib.N38_3FinRad
import IGBlueprint.Lib.N20_2Rad

/-!
# Node 38.3: the step from the radial to the chordal process

`radStep : RadStep`: almost surely, for all rational poles `a` and times `T`, the driver of the window of the radial process
is minus the driver of a chordal path with the given almost sure property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
  IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew
  IGBlueprint.Lib.SW
open IGBlueprint.Lib.RadialChordal (MarkFlow)

section Path

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w : ℝ}

/-- The conclusion of `RadStep` for one path, one pole and one time. -/
def Conc (p : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop) (r : Radial) (a T : ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, θ 0 = a → MarkFlow r.W T θ →
    (∀ s ∈ Icc (0 : ℝ) T, Real.sin ((θ s - r.W s.toNNReal) / 2) ≠ 0) →
    ∃ (A C c : ℝ → ℝ) (W₀ U₀ : ℝ≥0 → ℝ), IsWindow r.W T θ A C c ∧ chordDriver A C θ r.W c T 0 = 0 ∧ p W₀ U₀ ∧
      (∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ r.W c T v) ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ T → (U₀ (c t).toNNReal = 0 ↔ r.oneGap t = 0 ∨ r.oneGap t = fullTurn)

/-- The window theorem for all words of one pole and one time. -/
theorem ae_fit_all (hq : 0 < q) (hρ : -2 < ρ) (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (T z : ℝ)
    {pr : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop} (hp : Pair q ρ pr) :
    ∀ᵐ ω ∂P, GoodE q ρ μ fullTurn B ω ∧ ∀ (k : ℤ) (n m : ℕ), ∃ Gd : Set Ω, ω ∈ Gd ∧
      (ω ∈ EvW (prmOf z k n) (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0) Gd m false 0 →
        Fit pr (prmOf z k n) (T.toNNReal + 1)
          (a0F (prmOf z k n) (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0))
          (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0) ω) := by
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  set 𝓗s := ChartRad.𝓗 q ρ μ fullTurn hBm hBc hρ P 0 with h𝓗s
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ fullTurn B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ fullTurn B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hwm : StronglyAdapted 𝓗s (wS q ρ μ w fullTurn B 0) := fun r =>
    (measurable_wS hBm hBc hρ 0 r).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s (gS q ρ μ w fullTurn B 0) := fun r =>
    (measurable_gS hBm hBc hρ 0 r).stronglyMeasurable
  have hAll : ∀ k : ℤ, ∀ n m : ℕ, ∀ᵐ ω ∂P,
      ω ∈ EvW (prmOf z k n) (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0) Nᶜ m false 0 →
        Fit pr (prmOf z k n) (T.toNNReal + 1)
          (a0F (prmOf z k n) (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0))
          (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0) ω := fun k n m => by
    have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith [Real.pi_gt_three]
    exact ae_fit_event (𝓗 := 𝓗s) (μ := μ) hq hε hε4 hρ (by positivity) hwm (continuous_wS hBc hρ 0) hgm
      (continuous_gS hBc hρ 0) (isFilteredBrownianReal_βS hB hBm hBc hρ hx 0)
      (continuous_βS hBc 0) (βS_zero 0) hGd
      (fun ω hω => goodPath_of_goodE hq hρ hBc (hGood ω hω) 0)
      (fun ω hω T hT => gapOn_of_goodE hq hρ hBc (hGood ω hω) 0 hT) hp m
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun m => hAll k n m, hNc]
    with ω hall hω
  exact ⟨hGood ω hω, fun k n m => ⟨Nᶜ, hω, hall k n m⟩⟩

/-- **One pole and one time.** -/
theorem ae_conc (hq : 0 < q) (hρ : -2 < ρ) (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {T : ℝ} (hT : 0 ≤ T) (z : ℝ)
    {pr : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop} (hp : Pair q ρ pr) :
    ∀ᵐ ω ∂P, Conc pr (radProc q ρ μ w fullTurn B ω) z T := by
  filter_upwards [ae_fit_all (μ := μ) (w := w) hq hρ hB hBm hBc T z hp] with ω ⟨hG, hall⟩ θ h0 hd hs
  set r := radProc q ρ μ w fullTurn B ω with hr
  have hW : Continuous r.W := (continuous_radProc hBc hρ ω).1
  have hw0 : wOf r.W 0 = fun t : ℝ => r.W t.toNNReal := by
    funext t; show r.W (0 + t.toNNReal) = _; rw [zero_add]
  have hw : Continuous (wOf r.W 0) := continuous_wOf hW 0
  have hg : ∀ t : ℝ≥0, gS q ρ μ w fullTurn B 0 t ω = r.oneGap t := fun t => by
    show r.V 0 (0 + t) - r.W (0 + t) = r.V 0 t - r.W t
    rw [zero_add]
  have hgg := goodGap_gapPath (μ := μ) hBc hρ hG.1 hG.2
  have hgG : ∀ t : ℝ≥0, r.oneGap t = gapPath q ρ μ fullTurn B ω t := fun t => by
    rw [← hg, gS_eq_of_fin hG.1, zero_add]
  have hg0 : r.oneGap 0 = fullTurn := by
    rw [hgG, hgg.2.2.2 0]; simp [hB0, cotInt_zero]
  obtain ⟨k, n, hkn⟩ := pole_canon (w := wOf r.W 0) hw hT h0 (by rw [hw0]; exact hd) (by rw [hw0]; exact hs)
  set p := prmOf z k n with hpdef
  have hy0 : y0 p (wS q ρ μ w fullTurn B 0) ω = z - wOf r.W 0 0 - 2 * π * k := y0_wS 0 z k n ω
  have hrp : rp (wS q ρ μ w fullTurn B 0) ω = wOf r.W 0 := rp_wS 0 ω
  have hpε : p.ε = 1 / ((n : ℝ) + 1) / 4 := rfl
  have hε : 0 < p.ε := by rw [hpε]; positivity
  have hε1 : 4 * p.ε ≤ 1 := by
    rw [hpε]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  have hεπ : p.ε < π := by linarith [Real.pi_gt_three]
  set y := y0 p (wS q ρ μ w fullTurn B 0) ω with hydef
  have hin4 : ∀ s ∈ Icc 0 T, Yp p.ε y (wOf r.W 0) s ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun s hs => by
    have := (hkn s hs).2
    rw [← hy0, ← hpε, show 1 / ((n : ℝ) + 1) = 4 * p.ε by rw [hpε]; ring] at this
    exact this
  have hin : ∀ s ∈ Icc 0 T, Yp p.ε y (wOf r.W 0) s ∈ Icc p.ε (2 * π - p.ε) := fun s hs =>
    ⟨by linarith [(hin4 s hs).1], by linarith [(hin4 s hs).2]⟩
  have hy4 : y ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := by
    have := hin4 0 ⟨le_rfl, hT⟩
    rwa [WinDet.Yp_zero hw hε hεπ] at this
  have hyO : y ∈ Ioo 0 (2 * π) := ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  -- the event of the starting data
  have hgS0 : gS q ρ μ w fullTurn B 0 0 ω = 2 * π := by rw [hg, hg0]; rfl
  have hsin : Real.sin ((y - 2 * π) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hyO.2]) (by linarith [hyO.1])
  have hA0 : 0 < aOf y (2 * π) := aOf_pos hyO
  obtain ⟨m, hm⟩ := exists_nat_mem_Icc hA0
  obtain ⟨Gd, hGd, hfit⟩ := hall k n m
  have hE : ω ∈ EvW p (wS q ρ μ w fullTurn B 0) (gS q ρ μ w fullTurn B 0) Gd m false 0 := by
    refine ⟨hGd, hy4, ?_, ?_, ?_⟩
    · rw [a0F, hgS0]; exact hm
    · rw [hgS0]; simpa using hsin
    · rw [hgS0, vOf_eq hε ⟨by linarith [hy4.1], by linarith [hy4.2]⟩ ⟨by positivity, le_rfl⟩ hsin.ne]
      simp
  have hTc : T < ((T.toNNReal + 1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hT, NNReal.coe_one]; linarith
  obtain ⟨W₀, U₀, h1, h2, h3⟩ := hfit hE T hT hTc (by rw [hrp]; exact hin4)
  rw [a0F, hgS0, hrp, ← hydef] at h2 h3
  set A0 := aOf y (2 * π) with hA0def
  -- the canonical window
  have hwW : ∀ s, 0 ≤ s → wOf r.W 0 s = r.W s.toNNReal := fun s _ => by rw [hw0]
  have hk : z - wOf r.W 0 0 - y = 2 * π * k := by rw [hy0]; ring
  have hzc : ∀ s ∈ Icc 0 T, zc θ r.W s = Zp p.ε y (wOf r.W 0) s := fun s hs => by
    have := zc_eq_of_inside (x := z) hwW hk hs.1 (hin s hs)
    rw [zc] at this ⊢
    rw [(hkn s hs).1, ← hpε, ← hy0]
    exact this
  have hwin : IsWindow r.W T θ (Ap A0 p.ε y (wOf r.W 0)) (Cp A0 p.ε y (wOf r.W 0)) (up A0 p.ε y (wOf r.W 0)) := by
    refine ⟨hT, (hW.comp continuous_real_toNNReal).continuousOn, hd, hs, fun s _ => Ap_pos hA0 s, fun s hs => ?_,
      fun s hs => ?_, fun s hs => ?_, by simp [up]⟩
    · rw [hzc s hs]; exact hasDerivWithinAt_Ap hw hε hεπ hT hs
    · rw [hzc s hs]; exact hasDerivWithinAt_Cp hw hε hεπ hT hs
    · rw [udot, hzc s hs]; exact hasDerivWithinAt_up hw hε hεπ hT hs
  have hcd : chordDriver (Ap A0 p.ε y (wOf r.W 0)) (Cp A0 p.ε y (wOf r.W 0)) θ r.W (up A0 p.ε y (wOf r.W 0)) T =
      chD A0 p.ε y (wOf r.W 0) T := by
    funext v
    have hmem : max 0 (min T (invClock (up A0 p.ε y (wOf r.W 0)) T v)) ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    rw [chordDriver, wch, hzc _ hmem, chD]
  have hc0 : chordDriver (Ap A0 p.ε y (wOf r.W 0)) (Cp A0 p.ε y (wOf r.W 0)) θ r.W (up A0 p.ε y (wOf r.W 0)) T 0 = 0 := by
    rw [hwin.chordDriver_zero, wch, hzc 0 ⟨le_rfl, hT⟩, Ap_zero, Cp_zero]; ring
  refine ⟨_, _, _, W₀, U₀, hwin, hc0, h1, fun v hv => ?_, fun t ht => ?_⟩
  · rw [hcd]; exact h2 v hv
  · rw [h3 t ht]
    have e : rp (gS q ρ μ w fullTurn B 0) ω t = r.oneGap t := by
      show gS q ρ μ w fullTurn B 0 (t : ℝ).toNNReal ω = _
      rw [Real.toNNReal_coe, hg]
    rw [e]
    have hI : r.oneGap t ∈ Icc 0 (2 * π) := by rw [hgG]; exact hgg.2.1 t
    constructor
    · intro h
      by_contra hc
      push Not at hc
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hI.1.lt_of_ne' hc.1])
        (by linarith [hI.2.lt_of_ne hc.2])).ne' h
    · rintro (h | h)
      · rw [h]; simp
      · rw [h]; simp [fullTurn]

end Path

/-- **The radial process in a window is a chordal process.** -/
theorem radStep : RadStep := by
  intro K ρ μ w hK hρ p hp
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun T => ?_
  by_cases hT : 0 < T
  · have hT' : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
    have := RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hK hρ hx hB hP0
      (p := fun r => Conc p r a T)
      (ae_conc hK hρ hB RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0
        RadTransfer.canonBM0_zero hT' a hp)
    filter_upwards [this] with r hr θ _ h0 hd hs using hr θ h0 hd hs
  · exact ae_of_all _ fun r θ h => absurd h hT

end IGBlueprint.Lib.N38_3Fin
