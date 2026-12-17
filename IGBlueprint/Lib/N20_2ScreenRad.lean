import IGBlueprint.Lib.N20_2Rad
import IGBlueprint.Lib.N20_2Contact

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Node 20.2: flow screens in the canonical windows of the radial driver

`ScreenTraced W g s T x`: in every canonical window of `W` from time `s` with pole `x` whose pole
lies on the far side of the force point (`g` is the gap from `s`), the chordal driver restarted
at the chart time of the first zero of `sin (g / 2)` has the flow screen up to the end of the
window. `ae_screenTraced` gives it almost surely for the radial construction, from
`ae_screenW_event` exactly as `ae_landTraced` comes from `ae_landW_event`. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew IGBlueprint.Lib.ChartInst

/-- **Canonical windows with flow screens at the first zero of the gap.** -/
def ScreenTraced (W : Angle) (g : ℝ → ℝ) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ k : ℤ, ∀ n : ℕ,
    (∀ r ∈ Icc 0 T, Yp (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) r
      ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
    g 0 ∈ Ioo 0 (2 * π) → 0 < Real.sin ((x - wOf W s 0 - 2 * π * k - g 0) / 2) →
    ∀ r ∈ Ico 0 T, Real.sin (g r / 2) = 0 → (∀ r' ∈ Ico 0 r, Real.sin (g r' / 2) ≠ 0) →
    FlowScreen (fun v : ℝ≥0 =>
        chD (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
            (x - wOf W s 0 - 2 * π * k) (wOf W s) T
          (up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
            (x - wOf W s 0 - 2 * π * k) (wOf W s) r + v) -
        chD (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
            (x - wOf W s 0 - 2 * π * k) (wOf W s) T
          (up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
            (x - wOf W s 0 - 2 * π * k) (wOf W s) r))
      (ENNReal.ofReal (up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
          (x - wOf W s 0 - 2 * π * k) (wOf W s) T -
        up (aOf (x - wOf W s 0 - 2 * π * k) (g 0)) (1 / ((n : ℝ) + 1) / 4)
          (x - wOf W s 0 - 2 * π * k) (wOf W s) r))

section Radial

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- **Flow screens in the canonical windows of the radial driver**, almost surely, for every
window from `s` (`4 < q`, `ρ < q/2 − 2`). -/
theorem ae_screenTraced (hq4 : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, ScreenTraced (radProc q ρ μ w x B ω).W (rp (gS q ρ μ w x B s) ω) s T z := by
  have hq : 0 < q := by linarith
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
  have hε : ∀ n : ℕ, ∀ k : ℤ, 0 < (prmOf z k n).ε := fun n k => by simp only [prmOf]; positivity
  have h1n : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hAll : ∀ k : ℤ, ∀ n m : ℕ, ∀ᵐ ω ∂P,
      ω ∈ EvW (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) Nᶜ m (decide ((0 : ℕ) < 1)) 1 →
      WinHyp.ScreenW (prmOf z k n) cap (a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s))
        (wS q ρ μ w x B s) (gS q ρ μ w x B s) ω := fun k n m => by
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]; linarith [Real.pi_gt_three, h1n n]
    exact ae_screenW_event (𝓗 := 𝓗s) (μ := μ) hq4 (hε n k) hε4 hρ hρa hcap0 hwm
      (continuous_wS hBc hρ s) hgm (continuous_gS hBc hρ s)
      (isFilteredBrownianReal_βS hB hBm hBc hρ hx s) (continuous_βS hBc s) (βS_zero s) hGd
      (fun ω hω => goodPath_of_goodE hq hρ hBc (hGood ω hω) s)
      (fun ω hω T hT => gapOn_of_goodE hq hρ hBc (hGood ω hω) s hT) m (decide ((0 : ℕ) < 1)) one_pos
      (fun ω hω => by simpa using hω.2.2.2.1)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun m => hAll k n m,
    hNc] with ω hall hω k n hin hg0 hside r hr hz hne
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
  have hεπ : (prmOf z k n).ε < π := by
    simp only [prmOf]; linarith [Real.pi_gt_three, h1n n]
  have hy4 : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := by
    have := hin' 0 ⟨le_rfl, hT⟩
    rwa [Yp_zero (continuous_wS hBc hρ s) (hε n k) hεπ] at this
  have hyI : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [hy4.1, hε n k], by linarith [hy4.2, hε n k]⟩
  have hy' : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
      Icc (prmOf z k n).ε (2 * π - (prmOf z k n).ε) :=
    ⟨by linarith [hy4.1, hε n k], by linarith [hy4.2, hε n k]⟩
  rw [rp_zero] at hg0 hside ⊢
  have hsin : 0 < Real.sin ((y0 (prmOf z k n) (wS q ρ μ w x B s) ω -
      gS q ρ μ w x B s 0 ω) / 2) := by rw [hy0]; exact hside
  have hv := vOf_eq (hε n k) hy' (Ioo_subset_Icc_self hg0) hsin.ne'
  rw [if_pos hg0, if_pos hsin] at hv
  obtain ⟨m, hm⟩ := exists_nat_mem_Icc (aOf_pos (g := gS q ρ μ w x B s 0 ω) hyI)
  have hE : ω ∈ EvW (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s)
      Nᶜ m (decide ((0 : ℕ) < 1)) 1 :=
    ⟨hω, hy4, hm, by simpa using hsin, hv⟩
  have hsc := hall k n m hE T hT hTc hin' r hr hz hne
  have ha : a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) ω =
      aOf (z - wOf (radProc q ρ μ w x B ω).W s 0 - 2 * π * k) (gS q ρ μ w x B s 0 ω) := by
    rw [a0F, hy0]
  rw [ha, hy0, rp_wS] at hsc
  exact hsc

end Radial

section Assembly

open IGBlueprint.Lib.LbFin

/-- **The radial screen data**, almost surely: every rational window has flow screens at the
first zero of the gap. -/
theorem ae_screenData {q ρ μ w : ℝ} (hq4 : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ s T z : ℚ, 0 ≤ s → 0 ≤ T →
      ScreenTraced r.W (fun u => r.oneGap ((s : ℝ).toNNReal + u.toNNReal))
        (s : ℝ).toNNReal T z := by
  have hq : 0 < q := by linarith
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hL : ∀ s T z : ℚ, ∀ᵐ f ∂P, 0 ≤ s → 0 ≤ T →
      ScreenTraced (radProc q ρ μ w π RadTransfer.canonBM0 f).W
        (fun u => (radProc q ρ μ w π RadTransfer.canonBM0 f).oneGap
          ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z := fun s T z => by
    by_cases hT : (0 : ℝ) ≤ T
    · filter_upwards [ae_screenTraced (μ := μ) (w := w) hq4 hρ hρa hx hB
        RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0 (s : ℝ).toNNReal hT z]
        with f hf _ _ using hf
    · exact Eventually.of_forall fun f _ h => absurd (by exact_mod_cast h) hT
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun T => ae_all_iff.2 fun z =>
    hL s T z] with f hl
  exact fun s T z hs hT => hl s T z hs hT

end Assembly

end IGBlueprint.Lib.N20_2
