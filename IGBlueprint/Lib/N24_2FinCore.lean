import IGBlueprint.Lib.N24_2FinKer
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N21_1SealedTest
import IGBlueprint.Lib.N21_1RestartMeanTests
import IGBlueprint.Lib.N21_1DiskKilled

/-!
# Node 24.2: the countable form of the survival property

`Core q μ a K P`: the pair law `P` has the path law `radial q μ a`, its characters over the events of
the stopped path agree with those of `K` for tests supported in the domain, and a Dirichlet test of
the domain shifts the characters by the Gaussian factor `lc`. `Core.cond` turns this into a
statement on conditional laws which holds for all tests at once, and `core_of_cond` is the converse.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N2_3R (incl)
open LQGMetric.MarkovZB LQGMetric

/-! ### The Gaussian factor -/

/-- The factor by which the test `-Δψ/2π` shifts the characters of the field. -/
def lc (φ ψ : DiskTest) : ℂ :=
  ((Real.exp (-(∫ z, ψ z * dirTest ψ z) / 2 - ∫ z, ψ z * φ z) : ℝ) : ℂ)

theorem dirTest_eq (ψ : DiskTest) : (dirTest ψ : ℂ → ℝ) = negLap ψ :=
  funext (disk_dirTest_spec ψ).1

theorem cov_dir {A : Window} (hA : A ≤ dWin) {ψ : DiskTest} (hψ : tsupport ψ ⊆ A) (φ : DiskTest) :
    greenCov (points A) (dirTest ψ) φ = ∫ z, ψ z * φ z := by
  rw [dirTest_eq]
  exact N26_1Fin.greenCov_lap diskWin_admissible hA ⟨ψ.contDiff, ψ.hasCompactSupport, hψ⟩ φ

theorem cov_quad {A : Window} (hA : A ≤ dWin) {ψ : DiskTest} (hψ : tsupport ψ ⊆ A) (φ : DiskTest) :
    greenCov (points A) (φ + dirTest ψ : DiskTest) (φ + dirTest ψ : DiskTest) =
      greenCov (points A) φ φ + 2 * (∫ z, ψ z * φ z) + ∫ z, ψ z * dirTest ψ z := by
  have h := N26_1Fin.greenCov_quad diskWin_admissible hA 1 (dirTest ψ) φ
  rw [one_smul, add_comm (dirTest ψ) φ, cov_dir hA hψ, cov_dir hA hψ] at h
  rw [h]; ring

theorem lc_eq (φ ψ : DiskTest) : lc φ ψ =
    ((Real.exp (-(greenCov (points dWin) (φ + dirTest ψ : DiskTest) (φ + dirTest ψ : DiskTest) -
      greenCov (points dWin) φ φ) / 2) : ℝ) : ℂ) := by
  rw [cov_quad le_rfl ψ.tsupport_subset]
  unfold lc
  congr 2; ring

theorem tendsto_lc {φ ψ : DiskTest} {u v : ℕ → DiskTest} (hu : Tendsto u atTop (𝓝 φ))
    (hv : Tendsto v atTop (𝓝 ψ)) : Tendsto (fun n => lc (u n) (v n)) atTop (𝓝 (lc φ ψ)) := by
  have hd : Tendsto (fun n => dirTest (v n)) atTop (𝓝 (dirTest ψ)) := by
    have := (N21_1Sealed.dirCLM.continuous.tendsto ψ).comp hv
    simpa only [Function.comp_def, N21_1Sealed.dirCLM_apply] using this
  have h1 := tendsto_disk_greenCov (hu.add hd)
  have h2 := tendsto_disk_greenCov hu
  simp only [lc_eq, points_diskWin]
  exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
    (((h1.sub h2).neg).div_const 2))

/-! ### Conditional laws with the survival property -/

/-- The two conditional laws of the field over a surviving set `A`. -/
def Cc (A : Set ℂ) (μ μ' : Measure DiskField) : Prop :=
  (∀ φ : DiskTest, tsupport φ ⊆ A → ∫ h, cis (h φ) ∂μ = ∫ h, cis (h φ) ∂μ') ∧
  ∀ φ ψ : DiskTest, tsupport ψ ⊆ A →
    ∫ h, cis (h (φ + dirTest ψ)) ∂μ = lc φ ψ * ∫ h, cis (h φ) ∂μ

theorem measurable_cisf (φ : DiskTest) : Measurable fun h : DiskField => cis (h φ) :=
  measurable_test measurable_id φ

theorem tendsto_char {μ : Measure DiskField} [IsProbabilityMeasure μ] {φ : DiskTest}
    {u : ℕ → DiskTest} (hu : Tendsto u atTop (𝓝 φ)) :
    Tendsto (fun n => ∫ h, cis (h (u n)) ∂μ) atTop (𝓝 (∫ h, cis (h φ) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_cisf _).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun h => (N22_1Fin.norm_cis _).le) (ae_of_all _ fun h => ?_)
  exact (continuous_cis.tendsto _).comp ((h.continuous.tendsto φ).comp hu)

open N21_1RestartMean in
/-- The survival property for the tests of the countable family passes to all tests. -/
theorem cc_of_countable {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ points dWin) {μ μ' : Measure DiskField}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h1 : ∀ i, tsupport (winTest i) ⊆ A → ∫ h, cis (h (winTest i)) ∂μ = ∫ h, cis (h (winTest i)) ∂μ')
    (h2 : ∀ i j, tsupport (winTest j) ⊆ A →
      ∫ h, cis (h (winTest i + dirTest (winTest j))) ∂μ =
        lc (winTest i) (winTest j) * ∫ h, cis (h (winTest i)) ∂μ) : Cc A μ μ' := by
  have key : ∀ (U : Window) (hU : U ≤ dWin) (φ : DiskTest), tsupport φ ⊆ U →
      ∃ i : ℕ → Finset ℕ × CoordJ, (∀ j, tsupport (winTest (i j)) ⊆ U) ∧
        Tendsto (fun j => winTest (i j)) atTop (𝓝 φ) := by
    intro U hU φ hφ
    obtain ⟨ψ, rfl⟩ := N21_1Sealed.exists_incl hU φ hφ
    obtain ⟨i, χ, hi, hχ⟩ := exists_winTest_tendsto hU ψ
    refine ⟨i, fun j => ?_, ?_⟩
    · rw [hi]; exact N21_1Sealed.tsupport_incl hU _
    · simp only [hi]
      exact ((incl U dWin).continuous.tendsto ψ).comp hχ
  let U : Window := ⟨A, hA⟩
  refine ⟨fun φ hφ => ?_, fun φ ψ hψ => ?_⟩
  · obtain ⟨i, hi, hl⟩ := key U hAD φ hφ
    exact tendsto_nhds_unique ((tendsto_char hl).congr fun j => h1 _ (hi j)) (tendsto_char hl)
  · obtain ⟨i, -, hl⟩ := key dWin le_rfl φ φ.tsupport_subset
    obtain ⟨j, hj, hl'⟩ := key U hAD ψ hψ
    have hd : Tendsto (fun n => dirTest (winTest (j n))) atTop (𝓝 (dirTest ψ)) := by
      have := (N21_1Sealed.dirCLM.continuous.tendsto ψ).comp hl'
      simpa only [Function.comp_def, N21_1Sealed.dirCLM_apply] using this
    refine tendsto_nhds_unique (tendsto_char (hl.add hd))
      (((tendsto_lc hl hl').mul (tendsto_char hl)).congr fun n => (h2 _ _ (hj n)).symm)

/-! ### The property of the joint law -/

/-- The countable form of the survival property, relative to the pair law `K`. -/
structure Core (q μ : ℝ) (a : CircleWord) (K P : Measure DiskPair) : Prop where
  prob : IsProbabilityMeasure P
  fst : P.map Prod.fst = radial q μ a
  char : ∀ (t : ℚ≥0) (φ : DiskTest) (B : Set RadialCode), MeasurableSet B →
    (∀ c ∈ B, tsupport φ ⊆ dm t c) →
    ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂P =
      ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂K
  lin : ∀ (t : ℚ≥0) (φ ψ : DiskTest) (B : Set RadialCode), MeasurableSet B →
    (∀ c ∈ B, tsupport ψ ⊆ dm t c) →
    ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 (φ + dirTest ψ)) ∂P =
      lc φ ψ * ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂P

theorem measurable_cod1 (t : ℝ≥0) : Measurable fun x : DiskPair => cod t x.1 :=
  (measurable_cod t).comp measurable_fst

theorem dm_open (t : ℝ≥0) (c : RadialCode) : IsOpen (dm t c) :=
  RadGen.isOpen_radialDomain ((decode_cset c).1.comp continuous_real_toNNReal).continuousOn

theorem dm_sub (t : ℝ≥0) (c : RadialCode) : dm t c ⊆ points dWin := by
  rw [points_diskWin]; exact fun _ h => RadSew.radialDomain_subset_D h

theorem map_cod {P K : Measure DiskPair} (h : P.map Prod.fst = K.map Prod.fst) (t : ℝ≥0) :
    P.map (fun x => cod t x.1) = K.map fun x => cod t x.1 := by
  have h1 := Measure.map_map (μ := P) (measurable_cod t) measurable_fst
  have h2 := Measure.map_map (μ := K) (measurable_cod t) measurable_fst
  exact h1.symm.trans ((congrArg _ h).trans h2)

variable {q μ : ℝ} {a : CircleWord} {K P : Measure DiskPair}

/-- **The conditional form of the survival property**, for all tests at once. -/
theorem Core.cond [IsProbabilityMeasure K] (hK : K.map Prod.fst = radial q μ a) (h : Core q μ a K P)
    (t : ℚ≥0) {ν ν' : Kernel RadialCode DiskField} [IsMarkovKernel ν] [IsMarkovKernel ν']
    (hν : GivenL P (fun x => cod t x.1) Prod.snd ν) (hν' : GivenL K (fun x => cod t x.1) Prod.snd ν') :
    ∀ᵐ c ∂P.map (fun x => cod t x.1), Cc (dm t c) (ν c) (ν' c) := by
  have := h.prob
  have hE : ∀ i, MeasurableSet {c : RadialCode | tsupport (N21_1RestartMean.winTest i) ⊆ dm t c} := fun i =>
    measurableSet_dm t (N21_1RestartMean.winTest i).hasCompactSupport
  have h1 := ae_all_iff.2 fun i => ae_int_eq (measurable_cod1 t) (map_cod (h.fst.trans hK.symm) t) hν hν'
    (measurable_cisf (N21_1RestartMean.winTest i)) (measurable_cisf _) (fun _ => (N22_1Fin.norm_cis _).le)
    (fun _ => (N22_1Fin.norm_cis _).le) (k := 1) (hE i) fun B hB hBE => by
      rw [one_mul]; exact h.char t _ B hB fun c hc => hBE hc
  have h2 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_int_eq (measurable_cod1 t) rfl hν hν
    (measurable_cisf (N21_1RestartMean.winTest i + dirTest (N21_1RestartMean.winTest j)))
    (measurable_cisf (N21_1RestartMean.winTest i)) (fun _ => (N22_1Fin.norm_cis _).le)
    (fun _ => (N22_1Fin.norm_cis _).le) (k := lc (N21_1RestartMean.winTest i) (N21_1RestartMean.winTest j))
    (hE j) fun B hB hBE => h.lin t _ _ B hB fun c hc => hBE hc
  filter_upwards [h1, h2] with c h1 h2
  exact cc_of_countable (dm_open t c) (dm_sub t c) (fun i hi => (h1 i hi).trans (one_mul _))
    fun i j hj => h2 i j hj

theorem setInt_ker {P : Measure DiskPair} [IsProbabilityMeasure P] {t : ℝ≥0} {ν : Kernel RadialCode DiskField}
    [IsMarkovKernel ν] (hν : GivenL P (fun x => cod t x.1) Prod.snd ν) (φ : DiskTest)
    {B : Set RadialCode} (hB : MeasurableSet B) :
    ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂P =
      ∫ c in B, ∫ h, cis (h φ) ∂ν c ∂P.map fun x => cod t x.1 := by
  have h := hν.setIntegral (f := fun x => cis (x.2 φ)) ((measurable_cisf φ).comp measurable_snd)
    (fun _ => (N22_1Fin.norm_cis _).le) hB
  rw [setIntegral_map hB (measurable_int ν (measurable_cisf φ)).aestronglyMeasurable
    (measurable_cod1 t).aemeasurable]
  exact h

/-- The converse of `Core.cond`. -/
theorem core_of_cond [IsProbabilityMeasure P] [IsProbabilityMeasure K]
    (hP : P.map Prod.fst = radial q μ a) (hK : K.map Prod.fst = radial q μ a)
    (h : ∀ t : ℚ≥0, ∃ ν ν' : Kernel RadialCode DiskField, IsMarkovKernel ν ∧ IsMarkovKernel ν' ∧
      GivenL P (fun x => cod t x.1) Prod.snd ν ∧ GivenL K (fun x => cod t x.1) Prod.snd ν' ∧
      ∀ᵐ c ∂P.map (fun x => cod t x.1), Cc (dm t c) (ν c) (ν' c)) : Core q μ a K P := by
  refine ⟨inferInstance, hP, fun t φ B hB hs => ?_, fun t φ ψ B hB hs => ?_⟩
  · obtain ⟨ν, ν', _, _, h1, h2, h3⟩ := h t
    rw [setInt_ker h1 φ hB, setInt_ker h2 φ hB, ← map_cod (hP.trans hK.symm) t]
    refine setIntegral_congr_ae hB ?_
    filter_upwards [h3] with c hc hcB
    exact hc.1 φ (hs c hcB)
  · obtain ⟨ν, ν', _, _, h1, -, h3⟩ := h t
    rw [setInt_ker h1 _ hB, setInt_ker h1 φ hB, ← integral_const_mul]
    refine setIntegral_congr_ae hB ?_
    filter_upwards [h3] with c hc hcB
    exact hc.2 φ ψ (hs c hcB)

/-- The survival property is preserved by averages. -/
theorem Core.half {P Q : Measure DiskPair} (hP : Core q μ a K P) (hQ : Core q μ a K Q) :
    Core q μ a K ((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) := by
  have := hP.prob
  have := hQ.prob
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  have hs : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hi : ∀ (R : Measure DiskPair) [IsProbabilityMeasure R] (φ : DiskTest) (S : Set DiskPair),
      Integrable (fun x : DiskPair => cis (x.2 φ)) ((2⁻¹ : ℝ≥0∞) • (R.restrict S)) := fun R _ φ S =>
    ((integrable_test measurable_snd φ).restrict).smul_measure h2
  have hsplit : ∀ (φ : DiskTest) (S : Set DiskPair),
      ∫ x in S, cis (x.2 φ) ∂((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) =
        (2⁻¹ : ℝ) • (∫ x in S, cis (x.2 φ) ∂P) + (2⁻¹ : ℝ) • ∫ x in S, cis (x.2 φ) ∂Q := by
    intro φ S
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure (hi P φ S) (hi Q φ S), integral_smul_measure, integral_smul_measure]
    simp
  refine ⟨⟨?_⟩, ?_, fun t φ B hB hs' => ?_, fun t φ ψ B hB hs' => ?_⟩
  · simp [hs]
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, hP.fst, hQ.fst,
      ← add_smul, hs, one_smul] <;> exact measurable_fst.aemeasurable
  · rw [hsplit, hP.char t φ B hB hs', hQ.char t φ B hB hs', ← add_smul]
    norm_num
  · rw [hsplit, hsplit, hP.lin t φ ψ B hB hs', hQ.lin t φ ψ B hB hs']
    simp only [Complex.real_smul]
    ring

end IGBlueprint.Lib.N24_2Fin
