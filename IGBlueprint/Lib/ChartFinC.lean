import IGBlueprint.Lib.ChartFinB
import IGBlueprint.Lib.ChartRad
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.RadCoverE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Validity of the one-point radial law

The radial construction read after a time `s` gives a driver and a gap adapted to the shifted
augmented filtration and solving the gap system along the shifted Brownian motion. The window
theorem (`ChartFinB.ae_canonW`) then gives the canonical window traces of every window of the
radial driver from `s`, almost surely, for a pole avoiding the force point. Through
`WinCanon.winTracedE_of_canon`, `RadTransfer.ae_radial_of_ae` and `RadSew.ae_valid_of_tracedE`
the radial law of the one-point word is almost surely valid with infinite lifetime. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew

section Radial

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

/-- The window parameters of `(k, n)` with pole `z`. -/
def prmOf (z : ℝ) (k : ℤ) (n : ℕ) : Prm := ⟨1 / ((n : ℝ) + 1) / 4, z, k⟩

theorem y0_wS (s : ℝ≥0) (z : ℝ) (k : ℤ) (n : ℕ) (ω : Ω) :
    y0 (prmOf z k n) (wS q ρ μ w x B s) ω =
      z - wOf (radProc q ρ μ w x B ω).W s 0 - 2 * π * k := by
  simp [y0, prmOf, wS, wOf, shiftW]

theorem rp_wS (s : ℝ≥0) (ω : Ω) :
    rp (wS q ρ μ w x B s) ω = wOf (radProc q ρ μ w x B ω).W s := rfl

theorem sin_ne_of_avoids (s : ℝ≥0) (z : ℝ) (k : ℤ) (n : ℕ) {ω : Ω}
    (h : AvoidsMod z ((radProc q ρ μ w x B ω).V 0 s)) :
    Real.sin ((y0 (prmOf z k n) (wS q ρ μ w x B s) ω - gS q ρ μ w x B s 0 ω) / 2) ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
  apply h (k + j)
  simp only [y0, prmOf, wS, gS, add_zero] at hj
  push_cast
  linarith

/-- **Canonical window traces of the radial driver**, almost surely, for every window from `s`
with a pole avoiding the force point. -/
theorem ae_canonTraced (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, AvoidsMod z ((radProc q ρ μ w x B ω).V 0 s) →
      CanonTraced (radProc q ρ μ w x B ω).W s T z := by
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
      CanonW (prmOf z k n) cap (a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s))
        (wS q ρ μ w x B s) ω := fun k n => by
    have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith [Real.pi_gt_three]
    exact ae_canonW (𝓗 := 𝓗s) (μ := μ) hq hε hε4 hρ hcap0 hwm (continuous_wS hBc hρ s) hgm
      (continuous_gS hBc hρ s) (isFilteredBrownianReal_βS hB hBm hBc hρ hx s)
      (continuous_βS hBc s) (βS_zero s) hGd
      (fun ω hω => goodPath_of_goodE hq hρ hBc (hGood ω hω) s)
      (fun ω hω T hT => gapOn_of_goodE hq hρ hBc (hGood ω hω) s hT)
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
  obtain ⟨η', h1, h2⟩ := hall k n hω hy4 (sin_ne_of_avoids s z k n havoid) T hT hTc hin'
  have hyI : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  refine ⟨a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) ω, aOf_pos hyI, η', ?_, ?_⟩
  · rw [hy0, rp_wS] at h1; exact h1
  · rw [hy0, rp_wS] at h2; exact h2

end Radial

open QuantumZipper.RS (CPath) in
/-- **The one-point radial law is almost surely valid, with infinite lifetime.** -/
theorem ae_valid_radial {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), r.life = ⊤ ∧ r.valid := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  refine ae_valid_of_tracedE ?_ ?_ ?_
  · exact RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 (p := fun r => r.life = ⊤)
      (Eventually.of_forall fun f => radProc_life f)
  · exact RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 (p := fun r => Continuous r.W)
      (Eventually.of_forall fun f =>
        (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1)
  · intro s T z _ hT
    have hT' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT.le
    refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0
      (p := fun r => AvoidsMod (z : ℝ) (r.V 0 (s : ℝ).toNNReal) →
        WinTracedE r.W (s : ℝ).toNNReal (T : ℝ) (z : ℝ)) ?_
    filter_upwards [ae_canonTraced (μ := μ) (w := w) hq hρ hx hB RadTransfer.measurable_canonBM0
      RadTransfer.continuous_canonBM0 (s : ℝ).toNNReal hT' (z : ℝ)] with f hf havoid
    exact winTracedE_of_canon (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1 hT'
      (hf havoid)

end IGBlueprint.Lib.ChartInst
