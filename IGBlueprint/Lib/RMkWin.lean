import IGBlueprint.Lib.RMkMarkov
import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Window traces of the radial driver from a stopping time

The window theorem `ChartInst.ae_canonW` holds for any filtration. Here it is used with the
filtration of the stopping times `S + r` of the completed natural filtration of the driving
Brownian motion: the radial driver and gap read from `S` are adapted to it, and the Brownian
increments after `S` form a filtered Brownian motion for it (strong Markov property, Leo's
`StrongMarkov`). This gives the canonical window traces of the radial driver from `S`
(`ae_canonTraced_stop`), the stopping-time version of `ChartInst.ae_canonTraced`. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew
  IGBlueprint.Lib.ChartInst InteractingSLE.Bessel
open QuantumZipper.StrongMarkov (smShift smPath isBrownianReal_smShift indep_smPath)

section Stop

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem isStoppingTime_add {F : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0}
    (hS : IsStoppingTime F (fun ω => (S ω : WithTop ℝ≥0))) (r : ℝ≥0) :
    IsStoppingTime F (fun ω => ((S ω + r : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases hr : r ≤ t
  · have e : {ω | ((S ω + r : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        {ω | (S ω : WithTop ℝ≥0) ≤ ((t - r : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_setOf_eq, WithTop.coe_le_coe]
      exact (le_tsub_iff_right hr).symm
    rw [e]
    exact F.mono tsub_le_self _ (hS (t - r))
  · have e : {ω | ((S ω + r : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_empty_iff_false, iff_false]
      intro h
      exact hr (le_trans le_add_self h)
    rw [e]
    exact @MeasurableSet.empty _ (F t)

/-- The filtration of the stopping times `S + r`. -/
def stopFilt {F : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0}
    (hS : IsStoppingTime F (fun ω => (S ω : WithTop ℝ≥0))) : Filtration ℝ≥0 mΩ where
  seq r := (isStoppingTime_add hS r).measurableSpace
  mono' r r' h := (isStoppingTime_add hS r).measurableSpace_mono (isStoppingTime_add hS r')
    fun ω => by
      show ((S ω + r : ℝ≥0) : WithTop ℝ≥0) ≤ ((S ω + r' : ℝ≥0) : WithTop ℝ≥0)
      exact WithTop.coe_le_coe.2 (add_le_add_right h _)
  le' r := (isStoppingTime_add hS r).measurableSpace_le

theorem nullSet_hull (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) {N : Set Ω} (hN : MeasurableSet N)
    (hN0 : P N = 0) (t : ℝ≥0) : MeasurableSet[hullFilt F P t] N :=
  MeasurableSpace.measurableSet_inf.2 ⟨hN, ⟨∅, @MeasurableSet.empty _ (F t), ae_eq_empty.2 hN0⟩⟩

theorem nullSet_stop (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (hullFilt F P) τ) {N : Set Ω} (hN : MeasurableSet N) (hN0 : P N = 0) :
    MeasurableSet[hτ.measurableSpace] N := by
  refine ⟨le_iSup (fun t => hullFilt F P t) 0 _ (nullSet_hull F P hN hN0 0), fun i => ?_⟩
  exact nullSet_hull F P (hN.inter ((hullFilt F P).le i _ (hτ i)))
    (measure_mono_null inter_subset_left hN0) i

end Stop

section Win

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

theorem prog_B (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) :
    IsStronglyProgressive (hullFilt (natFilt hBm) P) B :=
  StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => ((natFilt_adapted hBm t).mono (le_hullFilt _ P t) le_rfl).stronglyMeasurable) hBc

/-- **The increments after a stopping time form a filtered Brownian motion.** -/
theorem isFilteredBrownianReal_stop (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime (hullFilt (natFilt hBm) P) (fun ω => (S ω : WithTop ℝ≥0))) :
    IsFilteredBrownianReal (stopFilt hS) (fun r ω => βS B (S ω) r ω) P := by
  have hind := hind_natFilt hB hBm (P := P)
  have hBp := prog_B (P := P) hBm hBc
  refine ⟨isBrownianReal_smShift hB.toIsPreBrownianReal hBc hBm hind hS, fun r => ?_,
    fun s t hst => ?_⟩
  · have h1 := measurable_stopped' hBp (isStoppingTime_add hS r)
    have h2 := (measurable_stopped' hBp hS).mono ((hS.measurableSpace_mono
      (isStoppingTime_add hS r)) fun ω => by
        show (S ω : WithTop ℝ≥0) ≤ ((S ω + r : ℝ≥0) : WithTop ℝ≥0)
        exact WithTop.coe_le_coe.2 le_self_add) le_rfl
    exact h1.sub h2
  · have hSs := isStoppingTime_add hS s
    have h := indep_smPath hB.toIsPreBrownianReal hBc hBm hind hSs
    have hf : (fun ω => βS B (S ω) t ω - βS B (S ω) s ω) =
        (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ smPath B (fun ω => S ω + s) := by
      funext ω
      simp only [βS, Function.comp_apply, smPath, smShift]
      rw [add_assoc, add_tsub_cancel_of_le hst]
      ring
    have hle : MeasurableSpace.comap (fun ω => βS B (S ω) t ω - βS B (S ω) s ω) inferInstance ≤
        MeasurableSpace.comap (smPath B (fun ω => S ω + s)) MeasurableSpace.pi := by
      rw [hf]
      exact ((measurable_pi_apply (t - s) : Measurable fun f : ℝ≥0 → ℝ => f (t - s)).comp
        (comap_measurable _)).comap_le
    exact indep_of_indep_of_le_left h.symm hle

/-- **Canonical window traces of the radial driver from a stopping time.** -/
theorem ae_canonTraced_stop (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    {S : Ω → ℝ≥0}
    (hS : IsStoppingTime (hullFilt (natFilt hBm) P) (fun ω => (S ω : WithTop ℝ≥0)))
    {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, AvoidsMod z ((radProc q ρ μ w x B ω).V 0 (S ω)) →
      CanonTraced (radProc q ρ μ w x B ω).W (S ω) T z := by
  set 𝓗s := stopFilt hS with h𝓗s
  set wR : ℝ≥0 → Ω → ℝ := fun r ω => wS q ρ μ w x B (S ω) r ω with hwR
  set gR : ℝ≥0 → Ω → ℝ := fun r ω => gS q ρ μ w x B (S ω) r ω with hgR
  set βR : ℝ≥0 → Ω → ℝ := fun r ω => βS B (S ω) r ω with hβR
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ x B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ :=
    (nullSet_stop (natFilt hBm) P (isStoppingTime_add hS 0) hNm hN0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ x B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hW := prog_Wp (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx
  have hV := prog_Vp (q := q) (μ := μ) (w := w) hB hBm hBc hρ hx 0
  have hwm : StronglyAdapted 𝓗s wR := fun r =>
    (measurable_stopped' hW (isStoppingTime_add hS r)).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s gR := fun r =>
    ((measurable_stopped' hV (isStoppingTime_add hS r)).sub
      (measurable_stopped' hW (isStoppingTime_add hS r))).stronglyMeasurable
  have hwc : ∀ ω, Continuous (wR · ω) := fun ω => continuous_wS hBc hρ (S ω) ω
  have hgc : ∀ ω, Continuous (gR · ω) := fun ω => continuous_gS hBc hρ (S ω) ω
  have hβc : ∀ ω, Continuous (βR · ω) := fun ω => continuous_βS hBc (S ω) ω
  have hβ0 : ∀ ω, βR 0 ω = 0 := fun ω => βS_zero (S ω) ω
  have hβ : IsFilteredBrownianReal 𝓗s βR P := isFilteredBrownianReal_stop hB hBm hBc hS
  set cap : ℝ≥0 := T.toNNReal + 1 with hcap
  have hcap0 : 0 < cap := by positivity
  have hTc : T < (cap : ℝ) := by
    rw [hcap, NNReal.coe_add, Real.coe_toNNReal _ hT, NNReal.coe_one]; linarith
  have hAll : ∀ k : ℤ, ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ Nᶜ →
      y0 (prmOf z k n) wR ω ∈ Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) →
      Real.sin ((y0 (prmOf z k n) wR ω - gR 0 ω) / 2) ≠ 0 →
      CanonW (prmOf z k n) cap (a0F (prmOf z k n) wR gR) wR ω := fun k n => by
    have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith [Real.pi_gt_three]
    exact ae_canonW (𝓗 := 𝓗s) (μ := μ) hq hε hε4 hρ hcap0 hwm hwc hgm hgc hβ hβc hβ0 hGd
      (fun ω hω => goodPath_of_goodE hq hρ hBc (hGood ω hω) (S ω))
      (fun ω hω T hT => gapOn_of_goodE hq hρ hBc (hGood ω hω) (S ω) hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n, hNc]
    with ω hall hω havoid k n hin
  have hy0 : y0 (prmOf z k n) wR ω =
      z - wOf (radProc q ρ μ w x B ω).W (S ω) 0 - 2 * π * k :=
    y0_wS (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) (S ω) z k n ω
  have hrp : rp wR ω = wOf (radProc q ρ μ w x B ω).W (S ω) := rfl
  have h4 : 4 * (1 / ((n : ℝ) + 1) / 4) = 1 / ((n : ℝ) + 1) := by ring
  have hin' : ∀ r ∈ Icc 0 T, Yp (prmOf z k n).ε (y0 (prmOf z k n) wR ω) (rp wR ω) r ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := fun r hr => by
    rw [hy0, hrp]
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
  have hy4 : y0 (prmOf z k n) wR ω ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := by
    have := hin' 0 ⟨le_rfl, hT⟩
    have hw' : Continuous (rp wR ω) := (hwc ω).comp continuous_real_toNNReal
    rwa [Yp_zero hw' hε hεπ] at this
  have hsin : Real.sin ((y0 (prmOf z k n) wR ω - gR 0 ω) / 2) ≠ 0 :=
    sin_ne_of_avoids (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) (S ω) z k n havoid
  obtain ⟨η', h1, h2⟩ := hall k n hω hy4 hsin T hT hTc hin'
  have hyI : y0 (prmOf z k n) wR ω ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  refine ⟨a0F (prmOf z k n) wR gR ω, aOf_pos hyI, η', ?_, ?_⟩
  · rw [hy0, hrp] at h1; exact h1
  · rw [hy0, hrp] at h2; exact h2

end Win

end IGBlueprint.Lib.RMk
