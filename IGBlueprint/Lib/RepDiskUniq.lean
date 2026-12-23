import IGBlueprint.S21Radial
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N21_1PairCodePast

/-!
# The clauses of 21.1 determine the joint law at a live word: up to a fixed time

`Data q b C a P`: the path marginal of `P` is the radial law, and at each fixed time before the
lifetime the field has the conditional Gaussian character of 21.1. Two laws with these data give the
same character to each event of the path up to a time `s`, on `s < life` (`data_eq_at`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RepDisk

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_1Parts

/-- What is used of the clauses of 21.1: the path marginal and the characters at fixed times. -/
def Data (q b C : ℝ) (a : CircleWord) (P : Measure DiskPair) : Prop :=
  P.map Prod.fst = radial q (b/Real.sqrt q) a ∧
  ∃ M : Radial → ℝ≥0 → DiskField, ∀ s : ℝ≥0,
    let ν := P.restrict {x | (s : ℝ≥0∞) < x.1.life}
    GreenGiven ν (readSigma ν fun x : DiskPair => x.1.record a s) Prod.snd (fun x => M x.1 s)
      (fun x => x.1.residual s) ∧
    FieldMartAt ν (fun t x => x.1.innovation a q b t) (fun _ => (s : ℝ≥0∞)) (fun x => x.1.poisson)
      (a.harmonic q C) (fun x => x.1.residual s) (fun x => M x.1 s)

theorem recordStop_const {ρ : Measure Radial} (s : ℝ≥0) :
    RecordStop ρ Radial.past (fun _ => s) := by
  refine ⟨aemeasurable_const, fun t => ?_⟩
  by_cases h : s ≤ t
  · exact ⟨univ, @MeasurableSet.univ _ (observed _), ae_of_all _ fun r => by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty _ (observed _), ae_of_all _ fun r => by simp [h]⟩

theorem data_of_kernels {q b C : ℝ} {L : CircleWord → Measure DiskPair} (hL : DiskKernels q b C L)
    {a : CircleWord} (ha : a.ordered) : Data q b C a (L a) := by
  obtain ⟨hc, -, M, -, h⟩ := hL.2 a ha
  exact ⟨hc.1, M, fun s => ⟨(h _ (recordStop_const s)).1, (h _ (recordStop_const s)).2.1⟩⟩

theorem data_of_terminal {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : ¬a.killed) {P : Measure DiskPair} (hP : DiskTerminal q b C a P) : Data q b C a P := by
  obtain ⟨M, hM⟩ := N21_1MeanPath.main q b C hq a ha hk
  exact ⟨hP.1, M, fun s => green_mart_of_meanPath hq ha hk hP hM (recordStop_const s)⟩

/-- A Borel reading of the variance left at the time `s`. -/
def varRead (φ : DiskTest) (s : ℝ≥0) (r : Radial) : ℝ := termRead φ ⟨r.W, r.V, s⟩

theorem measurable_setLife (s : ℝ≥0) :
    Measurable fun r : Radial => (⟨r.W, r.V, s⟩ : Radial) := by
  refine measurable_comap_iff.2 ?_
  have h : Measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
    comap_measurable _
  exact h.fst.prodMk (h.snd.fst.prodMk (measurable_const.prodMk h.snd.snd.snd))

theorem measurable_varRead (φ : DiskTest) (s : ℝ≥0) : Measurable (varRead φ s) :=
  (measurable_termRead φ).comp (measurable_setLife s)

theorem varRead_eq {r : Radial} (hr : Continuous r.W) (φ : DiskTest) (s : ℝ≥0) :
    varRead φ s r = greenCov D φ φ -
      ∫ t in (0 : ℝ)..s, against (r.poisson t.toNNReal) φ * against (r.poisson t.toNNReal) φ := by
  unfold varRead
  rw [termRead_eq (r := ⟨r.W, r.V, s⟩) hr]
  unfold termCov
  congr 1
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg s), integral_Ioc_eq_integral_Ioo]
  have : {u : ℝ | ENNReal.ofReal u < (s : ℝ≥0∞)} ∩ Ioi 0 = Ioo 0 (s : ℝ) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h, h0⟩
      exact ⟨h0, by rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le] at h⟩
    · rintro ⟨h0, h⟩
      exact ⟨by rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le], h0⟩
  rw [this]
  rfl

theorem ae_cont {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) :
    ∀ᵐ r ∂radial q μ a, r ∈ IGBlueprint.Lib.RadTransfer.Cont :=
  (ae_cont_termRead hq ha 0).mono fun _ h => h.1

theorem measurable_life : Measurable Radial.life := IGBlueprint.Lib.OneUnique.measurable_life

theorem measurable_pastRead (s : ℝ≥0) : Measurable fun r : Radial => r.past s := by
  have h : Measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
    comap_measurable _
  have hl := measurable_life
  refine (Measurable.of_eval fun t => (measurable_pi_apply (min s t)).comp h.fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply (min s t)).comp ((measurable_pi_apply i).comp h.snd.fst)).prodMk ?_)
  exact Measurable.ite (measurableSet_le hl measurable_const) hl measurable_const

/-- **The character at a fixed time is an integral over the radial law**, with an integrand which
does not depend on the joint law. -/
theorem data_eq_at {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed)
    (φ : DiskTest) (s : ℝ≥0) : ∃ F : Radial → ℂ, ∀ P : Measure DiskPair, Data q b C a P →
      ∀ B, MeasurableSet B → ∫ x in Prod.fst ⁻¹' {r | r.past s ∈ B ∧ (s : ℝ≥0∞) < r.life},
        cis (x.2 φ) ∂P = ∫ r in {r | r.past s ∈ B ∧ (s : ℝ≥0∞) < r.life}, F r
          ∂radial q (b/Real.sqrt q) a := by
  obtain ⟨M₀, hM₀⟩ := N21_1MeanPath.main q b C hq a ha hk
  let F (r : Radial) : ℂ := charGaussian (M₀ r s φ) (varRead φ s r)
  have hFm : Measurable F := by
    have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
    exact hc.measurable.comp (((LQGMetric.measurable_distOn_apply φ).comp
      (hM₀.1.comp (measurable_id.prodMk measurable_const))).prodMk (measurable_varRead φ s))
  refine ⟨F, fun P hP B hB => ?_⟩
  have := isProbabilityMeasure_radial (q := q) (μ := b/Real.sqrt q) hq ha
  have : IsProbabilityMeasure P := by
    refine (Measure.isProbabilityMeasure_map_iff (μ := P) measurable_fst.aemeasurable).1 ?_
    rw [hP.1]; infer_instance
  obtain ⟨hfst, M, hM⟩ := hP
  obtain ⟨hG, hI⟩ := hM s
  have hSl : MeasurableSet {r : Radial | (s : ℝ≥0∞) < r.life} :=
    measurableSet_lt measurable_const measurable_life
  have hSB : MeasurableSet {r : Radial | r.past s ∈ B} := measurable_pastRead s hB
  set S : Set Radial := {r | r.past s ∈ B ∧ (s : ℝ≥0∞) < r.life} with hS
  have hSm : MeasurableSet S := hSB.inter hSl
  set ν := P.restrict {x : DiskPair | (s : ℝ≥0∞) < x.1.life} with hν
  have hνmap : ν.map Prod.fst =
      (radial q (b/Real.sqrt q) a).restrict {r | (s : ℝ≥0∞) < r.life} :=
    map_fst_restrict hfst hSl.nullMeasurableSet
  have hSe : (P.restrict (Prod.fst ⁻¹' S)) = ν.restrict (Prod.fst ⁻¹' {r : Radial | r.past s ∈ B}) := by
    rw [hν, Measure.restrict_restrict (measurable_fst hSB)]
    rfl
  -- the event is read from the record
  have hrec : MeasurableSet[readSigma ν fun x : DiskPair => x.1.record a s]
      (Prod.fst ⁻¹' {r : Radial | r.past s ∈ B}) := by
    refine MeasurableSpace.measurableSet_generateFrom ⟨measurable_fst hSB, _, ?_, ae_of_all _ fun _ => Iff.rfl⟩
    exact ⟨{z | z.2.1 ∈ B}, measurable_snd.fst hB, rfl⟩
  -- the mean and the variance do not depend on the joint law
  have hmean : ∀ᵐ x ∂ν, M x.1 s φ = M₀ x.1 s φ := by
    have h0 := tendstoInMeasure_comp_fst (ν := ν) (hνmap.symm ▸ hM₀.2.2 _ (recordStop_const s) φ)
    filter_upwards [tendstoInMeasure_ae_unique (hI.1 φ) h0] with x hx
    exact sub_right_injective hx
  have hcont : ∀ᵐ x ∂ν, x.1 ∈ IGBlueprint.Lib.RadTransfer.Cont := by
    refine ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable ?_)
    rw [hfst]; exact ae_cont hq ha
  have hint : Integrable (fun x : DiskPair => cis (x.2 φ)) ν :=
    (integrable_const (1 : ℝ)).mono' ((measurable_cis_apply φ).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_cis _).le)
  have hcond : ∀ᵐ x ∂ν, (ν[fun x : DiskPair => cis (x.2 φ)|
      readSigma ν fun x : DiskPair => x.1.record a s]) x = F x.1 := by
    filter_upwards [hG.2.2 φ, hmean, hcont, hI.2 φ φ] with x h1 h2 h3 h4
    refine h1.trans ?_
    simp only [F, h2, varRead_eq h3.1]
    congr 1
    rw [ENNReal.coe_toReal, N21_1Pair.points_diskWin] at h4
    linarith
  rw [hSe, ← setIntegral_condExp (IGBlueprint.Lib.N21_3.readSigma_le _ _) hint hrec,
    integral_congr_ae (ae_restrict_of_ae hcond), ← hSe, ← hfst,
    setIntegral_map hSm hFm.aestronglyMeasurable measurable_fst.aemeasurable]

end IGBlueprint.Lib.RepDisk
