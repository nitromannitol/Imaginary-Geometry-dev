import IGBlueprint.Lib.N2_4Region
import IGBlueprint.Lib.N2_4Optional

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25 InteractingSLE.Zhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {q ρ sk c x y a d R : ℝ} {N : ℝ≥0}

/-- A bound for every compact localization bounds the event of hitting in all sufficiently
large localizations. The localization events do not need to be monotone. -/
theorem measure_eventually_mem_le {E : ℕ → Set Ω} {ε : ℝ≥0∞}
    (hE : ∀ n, Q (E n) ≤ ε) :
    Q {ω | ∀ᶠ n in atTop, ω ∈ E n} ≤ ε := by
  let S (n : ℕ) := ⋂ m ≥ n, E m
  have hm : Monotone S := fun n m hnm _ hω => by
    simp only [S, mem_iInter] at hω ⊢
    exact fun j hj => hω j (hnm.trans hj)
  rw [show {ω | ∀ᶠ n in atTop, ω ∈ E n} = ⋃ n, S n by
    ext ω
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, S, mem_iInter],
    hm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (iInter₂_subset n le_rfl)).trans (hE n)

/-- Optional stopping specialized to the two gaps in the truncated one-mark dynamics. -/
theorem tamed_measure_exit_le {L H V : ℝ} {F : OneMarkState → ℝ}
    (hB : IsFilteredBrownianReal 𝓖 B Q) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hρ : -2 < ρ) (hc : 0 < c) (ha : a ∈ Ioo 0 1)
    (hF : ContDiffOn ℝ 3 F (scaleRegion sk 0))
    (hgen : ∀ p ∈ landingRegion sk c a d R, Ito.itoGen F p (tPsi sk ρ c p) = 0)
    (hlow : ∀ p ∈ landingRegion sk c a d R, L ≤ F p)
    (h0 : ∀ ω, statePath (tState sk ρ c y (fun _ => x) B) B 0 ω ∉ landingExit sk c a d R)
    (hstart : ∀ ω, F (tState sk ρ c y (fun _ => x) B 0 ω, 0) = V) :
    let Λ := tState sk ρ c y (fun _ => x) B
    (H - L) * Q.real {ω | H ≤ F (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω)}
      ≤ V - L :=
  mul_measure_ge_hitStop_le hB hBc hB0
    (measurable_tState hρ hc hB.2.1 measurable_const)
    (fun ω => continuous_tState hρ hc (hBc ω))
    (fun ω t => tState_eq hρ hc (hBc ω) t)
    (isOpen_scaleRegion sk 0) hF (continuous_tPsi hρ hc).continuousOn isCompact_landingRegion
    (landingRegion_subset hc ha) isClosed_landingExit closure_compl_landingExit_subset h0 hgen hlow hstart

/-- The compact exit estimates use deterministic initial gaps. -/
theorem tamed_state_zero (ω : Ω) :
    tState sk ρ c y (fun _ : Ω => x) B 0 ω = (0, fun _ => x, fun _ => 0, y) := by
  simp [tState, tU1, tU2, Sec2.markFlow_zero]

/-- The positive scale function, as an observable on the full state. Outside the gap interval
its additive normalization does not affect the localized generator. -/
def positiveScaleObs (α β sk : ℝ) (p : OneMarkState) : ℝ :=
  scaleFn α β (gapRatio sk 0 p) + scaleFromZero α β (1 / 2)

theorem positiveScaleObs_eq {α β : ℝ} (hα : α < 1) {p : OneMarkState} (hp : p ∈ scaleRegion sk 0) :
    positiveScaleObs α β sk p = scaleFromZero α β (gapRatio sk 0 p) := by
  have hr : gapRatio sk 0 p ∈ Ioo 0 1 := ratio_mem hp
  rw [scaleFromZero_eq hα hr, positiveScaleObs, add_comm]

theorem scaleFromZero_le_scaleFromZero {α β u v : ℝ}
    (hα : α < 1) (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (huv : u ≤ v) :
    scaleFromZero α β u ≤ scaleFromZero α β v := by
  rw [scaleFromZero_eq hα hu, scaleFromZero_eq hα hv]
  exact add_le_add_right (scaleFn_le_scaleFn hu hv huv) _

theorem measure_scale_exit_le (hB : IsFilteredBrownianReal 𝓖 B Q)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ) (hc : 0 < c) (ha : a ∈ Ioo 0 1)
    (hα : 2 * (2 + ρ) / q < 1)
    (h0 : ((0, fun _ : Fin 1 => x, fun _ : Fin 0 => 0, y), 0) ∉ landingExit sk c a d R) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    let Λ := tState sk ρ c y (fun _ => x) B
    scaleFromZero α β a *
        Q.real {ω | a ≤ gapRatio sk 0 (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω)}
      ≤ scaleFromZero α β (x / y) := by
  haveI := hB.isProbabilityMeasure'
  dsimp only
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  let Λ := tState sk ρ c y (fun _ => x) B
  let F := positiveScaleObs α β sk
  let p₀ : OneMarkState := ((0, fun _ => x, fun _ => 0, y), 0)
  have hstart (ω : Ω) : statePath Λ B 0 ω = p₀ := by
    simp only [statePath, Λ, tamed_state_zero, hB0, p₀]
  have h0' (ω : Ω) : statePath Λ B 0 ω ∉ landingExit sk c a d R := by simpa only [hstart] using h0
  have hp₀ : p₀ ∈ scaleRegion sk 0 :=
    landingRegion_subset hc ha (closure_compl_landingExit_subset (subset_closure h0))
  have hg₀ : gapRatio sk 0 p₀ = x / y := by simp [p₀, gapRatio, gapU, gapX, stW]
  have hdiff : ContDiffOn ℝ 3 F (scaleRegion sk 0) := (contDiffOn_scaleObs α β sk 0).add contDiffOn_const
  have hgen p (hp : p ∈ landingRegion sk c a d R) : Ito.itoGen F p (tPsi sk ρ c p) = 0 := by
    have hreg := landingRegion_subset hc ha hp
    obtain ⟨hU, hX⟩ := tPsi_eq_on_landingRegion hc ha hρ hp
    have hscale : ContDiffAt ℝ 2 (scaleObs α β sk (0 : Fin 1)) p :=
      ((contDiffOn_scaleObs α β sk (0 : Fin 1)).contDiffAt
        ((isOpen_scaleRegion sk (0 : Fin 1)).mem_nhds hreg)).of_le (by norm_num)
    change Ito.itoGen (fun z => scaleObs α β sk 0 z + scaleFromZero α β (1 / 2)) p _ = 0
    rw [Ito.itoGen_add hscale contDiffAt_const, itoGen_scaleObs_eq_zero hq hsk rfl rfl hreg hU hX,
      itoGen_const', add_zero]
  have hlow p (hp : p ∈ landingRegion sk c a d R) : 0 ≤ F p := by
    have hreg := landingRegion_subset hc ha hp
    change 0 ≤ positiveScaleObs α β sk p
    rw [positiveScaleObs_eq (show α < 1 from hα) hreg]
    exact scaleFromZero_nonneg (Ioo_subset_Icc_self (ratio_mem hreg))
  have hvalue (ω : Ω) : F (Λ 0 ω, 0) = scaleFromZero α β (x / y) := by
    have he : (Λ 0 ω, 0) = p₀ := by simp only [Λ, tamed_state_zero, p₀]
    rw [he]
    change positiveScaleObs α β sk p₀ = _
    rw [positiveScaleObs_eq (show α < 1 from hα) hp₀, hg₀]
  have hbound := tamed_measure_exit_le (H := scaleFromZero α β a) (N := N) hB hBc hB0 hρ hc ha
    hdiff hgen hlow h0' hvalue
  rw [sub_zero, sub_zero] at hbound
  have hsub :
      {ω | a ≤ gapRatio sk 0 (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω)} ⊆
        {ω | scaleFromZero α β a ≤ F (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω)} := by
    intro ω hω
    have hmem := mem_K_of_le_hitStop (N := N) (fun ω => continuous_tState hρ hc (hBc ω))
      hBc closure_compl_landingExit_subset (h0' ω) le_rfl
    have hreg := landingRegion_subset hc ha hmem
    exact (scaleFromZero_le_scaleFromZero hα ha (ratio_mem hreg) hω).trans_eq
      (positiveScaleObs_eq hα hreg).symm
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top Q _))
    (scaleFromZero_nonneg (Ioo_subset_Icc_self ha))) hbound

/-- The corrected logarithm bounds the probability of reaching a small positive distance
before the ratio barrier or a compact exit. -/
theorem measure_distance_exit_le {K M : ℝ} (hB : IsFilteredBrownianReal 𝓖 B Q)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ) (hc : 0 < c)
    (ha : a ∈ Ioo 0 1) (hd : 0 < d) (hdM : d ≤ M)
    (hK : ∀ r ∈ Ioc 0 a, |exposureCorrector q (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) a r| ≤ K)
    (hM : ∀ p ∈ Metric.closedBall (0 : OneMarkState) R, pointDistance 0 p ≤ M)
    (h0 : ((0, fun _ : Fin 1 => x, fun _ : Fin 0 => 0, y), 0) ∉ landingExit sk c a d R) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    let Λ := tState sk ρ c y (fun _ => x) B
    (Real.log M - Real.log d) *
        Q.real {ω | pointDistance 0 (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω) ≤ d}
      ≤ -Real.log (y - x) + exposureCorrector q α β a (x / y) + Real.log M + K := by
  haveI := hB.isProbabilityMeasure'
  dsimp only
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  let Λ := tState sk ρ c y (fun _ => x) B
  let F : OneMarkState → ℝ := correctedDistance q α β a sk (0 : Fin 1)
  let p₀ : OneMarkState := ((0, fun _ => x, fun _ => 0, y), 0)
  have hα : 0 < α := div_pos (mul_pos (by norm_num) (by linarith)) hq
  have hstart (ω : Ω) : statePath Λ B 0 ω = p₀ := by
    simp only [statePath, Λ, tamed_state_zero, hB0, p₀]
  have h0' (ω : Ω) : statePath Λ B 0 ω ∉ landingExit sk c a d R := by simpa only [hstart] using h0
  have hg₀ : gapRatio sk 0 p₀ = x / y := by simp [p₀, gapRatio, gapU, gapX, stW]
  have hpoint₀ : pointDistance 0 p₀ = y - x := rfl
  have hdiff : ContDiffOn ℝ 3 F (scaleRegion sk 0) := contDiffOn_correctedDistance hq.ne' hα ha
  have hgen p (hp : p ∈ landingRegion sk c a d R) : Ito.itoGen F p (tPsi sk ρ c p) = 0 := by
    obtain ⟨hU, hX⟩ := tPsi_eq_on_landingRegion hc ha hρ hp
    exact itoGen_correctedDistance hq hsk hρ ha (landingRegion_subset hc ha hp) hU hX
  have hcorr p (hp : p ∈ landingRegion sk c a d R) :
      -K ≤ exposureCorrector q α β a (gapRatio sk 0 p) :=
    (abs_le.1 (hK _ ⟨(ratio_mem (landingRegion_subset hc ha hp)).1,
      ratio_le_of_landingRegion hc ha hp⟩)).1
  have hlow p (hp : p ∈ landingRegion sk c a d R) : -Real.log M - K ≤ F p := by
    have hm : pointDistance 0 p ≤ M := hM p (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2.2)
    have hlog := Real.log_le_log (hd.trans_le hp.2.2.1) hm
    unfold F correctedDistance
    linarith [hcorr p hp]
  have hvalue (ω : Ω) : F (Λ 0 ω, 0) = -Real.log (y - x) + exposureCorrector q α β a (x / y) := by
    have he : (Λ 0 ω, 0) = p₀ := by simp only [Λ, tamed_state_zero, p₀]
    rw [he]
    change -Real.log (pointDistance (0 : Fin 1) p₀) + exposureCorrector q α β a (gapRatio sk 0 p₀) = _
    rw [hg₀, hpoint₀]
  have hbound := tamed_measure_exit_le (H := -Real.log d - K) (N := N) hB hBc hB0 hρ hc ha
    hdiff hgen hlow h0' hvalue
  have hsub :
      {ω | pointDistance 0 (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω) ≤ d} ⊆
        {ω | -Real.log d - K ≤ F (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω)} := by
    intro ω hω
    set p := statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω
    have hmem : p ∈ landingRegion sk c a d R := mem_K_of_le_hitStop
      (fun ω => continuous_tState hρ hc (hBc ω)) hBc closure_compl_landingExit_subset (h0' ω) le_rfl
    have heq : pointDistance 0 p = d := le_antisymm hω hmem.2.2.1
    change -Real.log d - K ≤ -Real.log (pointDistance 0 p) + exposureCorrector q α β a (gapRatio sk 0 p)
    rw [heq]
    linarith [hcorr p hmem]
  have hdiff' : 0 ≤ Real.log M - Real.log d := sub_nonneg.2 (Real.log_le_log hd hdM)
  have hres := mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top Q _)) hdiff'
  change (-Real.log d - K - (-Real.log M - K)) * _ ≤ _ at hbound
  rw [show -Real.log d - K - (-Real.log M - K) = Real.log M - Real.log d by ring] at hbound
  linarith [hres.trans hbound]

end IGBlueprint.Lib.N2_4
