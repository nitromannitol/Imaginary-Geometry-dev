import IGBlueprint.Lib.N4_1KernelGreen
import IGBlueprint.Lib.N4_1Hit
import IGBlueprint.Lib.N4_1DiffEv
import InteractingSLE.Foundations.Loewner.FiniteEndpointStatement

/-! # Node 4.1, the stop kernel: the Green form up to the lifetime

For a random time `σ` which is at most the lifetime (and may be equal to it), the remaining Green
form `vcov` at `σ` is the Green form of the complement of the trace up to `σ`, for all tests at
once (`vcov_eq_greenCov_of_le`). Before the lifetime this is `green_stage`. At a finite lifetime
both sides are limits along times before the lifetime: the energy is continuous in time, and the
trace ends off `ℍ`, so the domains shrink as in `tendsto_greenCov_shrink`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (vcov runE goodSet integrand against_chordPoisson_eq)
open IGBlueprint.Lib.N4_1Diff (Ev goodSet_spec isIntegrand_coupling)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- The remaining Green form at a finite time. -/
theorem vcov_coe (σ : Ω → ℝ≥0) (φ ψ : HTest) (ω : Ω) :
    vcov P X (fun ω => (σ ω : ℝ≥0∞)) φ ψ ω =
      greenCov (points hWin) φ ψ - runE P X φ ψ (σ ω) ω := by
  have e : below (fun ω => (σ ω : ℝ≥0∞)) ω ∩ Ioi 0 = Ioo 0 (σ ω : ℝ) := by
    ext u
    simp only [below, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by simpa using (ENNReal.ofReal_lt_iff_lt_toReal h2.le ENNReal.coe_ne_top).1 h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ENNReal.coe_ne_top).2 (by simpa using h2), h1⟩
  rw [vcov, runE, e, integral_Ioc_eq_integral_Ioo]

/-- The running energy before the lifetime. -/
theorem runE_eq {ω : Ω} (hg : ω ∈ goodSet P X)
    (hgen : InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hw : ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life}) (hw0 : (X ω).W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (X ω).life) (φ ψ : HTest) :
    runE P X φ ψ t ω = greenCov (points hWin) φ ψ -
      greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t)) φ ψ := by
  rw [← (green_stage (X ω) hgen hw hw0 ht φ ψ).2, runE,
    intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp only [integrand]
  rw [← against_chordPoisson_eq X _ hg hu.1.le φ, ← against_chordPoisson_eq X _ hg hu.1.le ψ]

theorem isOpen_off_track {η : ℝ≥0 → ℂ} (hη : Continuous η) (t : ℝ≥0) :
    IsOpen (IGBlueprint.H \ η '' Icc 0 t) :=
  QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hη).isClosed

/-- **The Green forms off the trace converge at a real endpoint.** -/
theorem exists_seq_greenCov {η : ℝ≥0 → ℂ} (hη : Continuous η) {t : ℝ≥0} (ht : 0 < t)
    (hend : (η t).im ≤ 0) :
    ∃ s : ℕ → ℝ≥0, (∀ n, s n < t) ∧ Tendsto s atTop (𝓝 t) ∧ ∀ φ : HTest,
      Tendsto (fun n => greenCov (IGBlueprint.H \ η '' Icc 0 (s n)) φ φ) atTop
        (𝓝 (greenCov (IGBlueprint.H \ η '' Icc 0 t) φ φ)) := by
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hex : ∀ n : ℕ, ∃ s < t, ∀ u ∈ Icc s t, dist (η u) (η t) < 1 / ((n : ℝ) + 1) ∧
      dist u t < 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : ∀ᶠ u in 𝓝 t, dist (η u) (η t) < 1 / ((n : ℝ) + 1) ∧ dist u t < 1 / ((n : ℝ) + 1) :=
      ((Metric.tendsto_nhds.1 hη.continuousAt) _ (hε n)).and (Metric.ball_mem_nhds t (hε n))
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, ht⟩
    obtain ⟨s, hls, hst⟩ := exists_between hl
    exact ⟨s, hst, fun u hu => hsub ⟨hls.trans_le hu.1, hu.2⟩⟩
  choose s hst hs using hex
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨s, hst, ?_, fun φ => ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
      (fun n => (hs n (s n) ⟨le_rfl, (hst n).le⟩).2.le) hlim)
  · refine tendsto_greenCov_shrink (fun n => isOpen_off_track hη _) (fun n => sdiff_subset)
      (isOpen_off_track hη t)
      (fun n => sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right (hst n).le)))
      hend hε hlim ?_ φ
    rintro n z ⟨⟨hzH, hzs⟩, hzt⟩
    have hz : z ∈ η '' Icc 0 t := by
      by_contra hc
      exact hzt ⟨hzH, hc⟩
    obtain ⟨u, hu, rfl⟩ := hz
    have hsu : s n ≤ u := by
      by_contra hc
      exact hzs ⟨u, ⟨hu.1, (not_le.1 hc).le⟩, rfl⟩
    exact (hs n u ⟨hsu, hu.2⟩).1.le

/-- The running energy is continuous in time. -/
theorem continuous_runE_ev (hC : Ev q w P F X B) (φ ψ : HTest) (ω : Ω) :
    Continuous fun t : ℝ≥0 => runE P X φ ψ t ω := by
  set f : ℝ → ℝ := fun u => integrand P X φ ω u * integrand P X ψ ω u with hf
  have hint : IntegrableOn f (Ioi 0) :=
    ((isIntegrand_coupling hC φ).memLp ω).integrable_mul ((isIntegrand_coupling hC ψ).memLp ω)
  set g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f with hg
  have hgi : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hc := intervalIntegral.continuous_primitive (μ := volume) (f := g)
    (fun a b => hgi.intervalIntegrable) 0
  have e : (fun t : ℝ≥0 => runE P X φ ψ t ω) = fun t : ℝ≥0 => ∫ x in (0 : ℝ)..(t : ℝ), g x := by
    funext t
    rw [intervalIntegral.integral_of_le t.coe_nonneg, runE]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [hg, Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu.1), hf]
  rw [e]
  exact hc.comp NNReal.continuous_coe

/-- **The remaining Green form at a time up to the lifetime is the Green form off the trace.** -/
theorem vcov_eq_greenCov_of_le (hC : Ev q w P F X B) (hq : 0 < q) {σ : Ω → ℝ≥0}
    (hreg : ∀ᵐ ω ∂P, (X ω).generated) (hσ : ∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) ≤ (X ω).life) :
    ∀ᵐ ω ∂P, ∀ φ : HTest, vcov P X (fun ω => (σ ω : ℝ≥0∞)) φ φ ω =
      greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (σ ω))) φ φ := by
  have hP : IsProbabilityMeasure P := hC.1
  have hend := InteractingSLE.IsIntegratedSLEEvolution.ae_notMem_H_of_isGeneratingTrace hC.2.1.1 hq
    (γ := fun ω => (X ω).η) hC.2.2
  filter_upwards [hreg, hσ, hend, hC.2.1.1.2.2.2.2,
    measure_eq_zero_iff_ae_notMem.1 (goodSet_spec hC).2.1] with ω hgen hle hne hp hg φ
  have hg' : ω ∈ goodSet P X := by simpa using hg
  have hcont : ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life} := hp.2.2.2.1
  have hη : Continuous (X ω).η := N4_3Start.eta_continuous hgen
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → runE P X φ φ t ω =
      greenCov (points hWin) φ φ - greenCov (IGBlueprint.H \ (X ω).track t) φ φ := fun t ht => by
    rw [runE_eq hg' hgen.1 hcont hp.1 ht φ φ, sdiff_self_inter]
  rw [vcov_coe, sdiff_self_inter]
  suffices hE : runE P X φ φ (σ ω) ω =
      greenCov (points hWin) φ φ - greenCov (IGBlueprint.H \ (X ω).track (σ ω)) φ φ by
    rw [hE]; ring
  rcases hle.lt_or_eq with hl | hl
  · exact hlt _ hl
  rcases eq_or_lt_of_le (zero_le (a := σ ω)) with h0 | h0
  · -- the path is killed at time zero
    have h1 : IGBlueprint.H \ (X ω).track (σ ω) = points hWin := by
      rw [← h0, Stage.track, Icc_self, image_singleton, hgen.1.1]
      refine sdiff_singleton_eq_self ?_
      intro hH
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hH)
    rw [h1, sub_self, runE, ← h0]
    simp
  · have him : ((X ω).η (σ ω)).im ≤ 0 := not_lt.1 (hne (σ ω) hl)
    obtain ⟨s, hs, hsl, hG⟩ := exists_seq_greenCov hη h0 him
    have h1 := ((continuous_runE_ev hC φ φ ω).tendsto (σ ω)).comp hsl
    have h2 : Tendsto (fun n => runE P X φ φ (s n) ω) atTop
        (𝓝 (greenCov (points hWin) φ φ - greenCov (IGBlueprint.H \ (X ω).track (σ ω)) φ φ)) := by
      have h3 := (hG φ).const_sub (greenCov (points hWin) φ φ)
      refine h3.congr fun n => ?_
      exact (hlt (s n) ((ENNReal.coe_lt_coe.2 (hs n)).trans_eq hl)).symm
    exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.N4_1Kernel
