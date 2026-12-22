import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N21_1DiskGaussGivenAll
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1PairMarkov
import InteractingSLE.Spec.Coupling.ProtectedKernel

/-!
# Node 21.1: the terminal characterization determines the joint law

* `pair_ext`: a finite measure on `X × DiskField` is determined by its characters.
* `ae_termCov`: the terminal variance has a nonnegative Borel version.
* `DiskTerminal.unique`: at most one joint law satisfies `DiskTerminal`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (enc)

theorem cis_eq (x : ℝ) : cis x = Complex.exp (Complex.I * (x : ℂ)) := by
  unfold cis; rw [mul_comm]

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

theorem measurable_cis_apply (φ : DiskTest) : Measurable fun h : DiskField => cis (h φ) :=
  measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)

/-- A finite measure on `X × DiskField` is determined by the characters of the field on the
events of the first coordinate. -/
theorem pair_ext {X : Type} [MeasurableSpace X] {m₁ m₂ : Measure (X × DiskField)}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h : ∀ A : Set X, MeasurableSet A → ∀ φ : DiskTest,
      ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂m₁ = ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂m₂) :
    m₁ = m₂ := by
  have key (A : Set X) (hA : MeasurableSet A) :
      (m₁.restrict (Prod.fst ⁻¹' A)).map Prod.snd = (m₂.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
    apply InteractingSLE.Coupling.ext_of_integral_cexp
    intro ψ
    have hm : Measurable fun g : DiskField => Complex.exp (Complex.I * (g ψ : ℂ)) := by
      simpa only [cis_eq] using measurable_cis_apply ψ
    rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
    simpa only [cis_eq] using h A hA ψ
  have rect (A : Set X) (B : Set DiskField) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      m₁ (A ×ˢ B) = m₂ (A ×ˢ B) := by
    have e := congrArg (fun m : Measure DiskField => m B) (key A hA)
    simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)] at e
    rwa [show A ×ˢ B = Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A by ext x; simp [and_comm]]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact rect A B hA hB
  · rw [← univ_prod_univ]
    exact rect univ univ .univ .univ

/-- A Borel reading of the terminal variance. -/
def termRead (φ : DiskTest) (r : Radial) : ℝ :=
  greenCov D φ φ - ∫ u in {u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0,
    diskTestPoissonRead φ (enc r.W, u.toNNReal) * diskTestPoissonRead φ (enc r.W, u.toNNReal)

theorem termRead_eq {r : Radial} (hc : Continuous r.W) (φ : DiskTest) :
    termRead φ r = termCov r φ := by
  unfold termRead termCov
  simp only [diskTestPoissonRead_eq hc]

theorem measurable_termRead (φ : DiskTest) : Measurable (termRead φ) := by
  let E : Set (Radial × ℝ) := {p | ENNReal.ofReal p.2 < p.1.life ∧ 0 < p.2}
  have hEm : MeasurableSet E := (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_fst)).inter
      (measurableSet_lt measurable_const measurable_snd)
  have henc : Measurable fun r : Radial => enc r.W := measurable_encodeRadial.fst
  have hr : Measurable fun p : Radial × ℝ => diskTestPoissonRead φ (enc p.1.W, p.2.toNNReal) :=
    (measurable_diskTestPoissonRead φ).comp
      ((henc.comp measurable_fst).prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hK := (hr.mul hr).indicator hEm
  have hI := (hK.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine measurable_const.sub (?_ : Measurable fun r : Radial =>
    ∫ u in {u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0,
      diskTestPoissonRead φ (enc r.W, u.toNNReal) * diskTestPoissonRead φ (enc r.W, u.toNNReal))
  convert hI using 2 with r
  have hs : MeasurableSet ({u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0) :=
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const).inter measurableSet_Ioi
  rw [← integral_indicator hs]
  rfl

/-- Continuous paths and a nonnegative terminal variance, for the law of every ordered word. -/
theorem ae_cont_termRead {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (φ : DiskTest) :
    ∀ᵐ r ∂radial q μ a, r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ 0 ≤ termRead φ r := by
  have hK := disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl φ
  by_cases hk : a.killed
  · rw [radial_eq_dirac_of_killed hq ha hk]
    have hsol := killedRadial_solves (q := q) (μ := μ) (B := 0) ha hk rfl
    have hl : (killedRadial a).life = 0 :=
      ((hsol.2 0 (by simp)).2.1.1 (by simpa only [killedRadial_atCut] using hk)).symm
    have h0 : 0 ≤ termRead φ (killedRadial a) := by
      unfold termRead; rw [hl]; simpa using hK
    exact (ae_dirac_iff (p := fun r => r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ 0 ≤ termRead φ r)
      (IGBlueprint.Lib.RadTransfer.measurableSet_cont.inter
        (measurableSet_le measurable_const (measurable_termRead φ)))).2 ⟨⟨hsol.1.1, hsol.1.2.1⟩, h0⟩
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  let : IsProbabilityMeasure P := hP
  rw [← hL]
  apply ae_radial_of_experiment hX.2.1 hXc
  have hInt := isIntegrand_radial hq ha hX hL hXc
  have hg := ae_of_ae_map hX.2.1.aemeasurable (hL.symm ▸ ae_radialValidityEvent hq ha)
  filter_upwards [hg] with ω hω
  refine ⟨hXc ω, ?_⟩
  have h := diskVCov_self_nonneg (hXc ω) (fun ψ => (hInt ψ).memLp ω) (fun ω => (X ω).life) φ
  refine h.trans_eq ?_
  unfold diskVCov termRead
  congr 1
  refine setIntegral_congr_fun ((measurableSet_below _ ω).inter measurableSet_Ioi) fun u hu => ?_
  simp only [diskIntegrand_eq (hXc ω).1 hω hu.1, diskTestPoissonRead_eq (hXc ω).1]

theorem ae_termRead {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (φ : DiskTest) :
    ∀ᵐ r ∂radial q μ a, termRead φ r = termCov r φ ∧ 0 ≤ termRead φ r :=
  (ae_cont_termRead hq ha φ).mono fun _ hr => ⟨termRead_eq hr.1.1 φ, hr.2⟩

theorem isProbabilityMeasure_radial {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) :
    IsProbabilityMeasure (radial q μ a) := by
  have h : RadialLaw q μ a (radial q μ a) :=
    Classical.epsilon_spec (existsUnique_radialLaw_all hq ha).exists
  obtain ⟨e, F, X, B, hs, hX, hL⟩ := h
  have := hs.1
  rw [← hL]
  exact (Measure.isProbabilityMeasure_map_iff hX).2 hs.1

theorem DiskTerminal.isProbabilityMeasure {q b C : ℝ} {a : CircleWord} {P : Measure DiskPair}
    (hq : 0 < q) (ha : a.ordered) (h : DiskTerminal q b C a P) : IsProbabilityMeasure P := by
  have := isProbabilityMeasure_radial (q := q) (μ := b/Real.sqrt q) hq ha
  refine (Measure.isProbabilityMeasure_map_iff (μ := P) measurable_fst.aemeasurable).1 ?_
  rw [h.1]; infer_instance

/-- The path marginal of the joint law restricted to an event of the path. -/
theorem map_fst_restrict {ρ : Measure Radial} {P : Measure DiskPair} (hP : P.map Prod.fst = ρ)
    {s : Set Radial} (hs : NullMeasurableSet s ρ) :
    (P.restrict (Prod.fst ⁻¹' s)).map Prod.fst = ρ.restrict s := by
  obtain ⟨s', -, hs', he⟩ := hs.exists_measurable_superset_ae_eq
  have hf : Measurable (Prod.fst : DiskPair → Radial) := measurable_fst
  have he₁ : ∀ᵐ r ∂P.map Prod.fst, (r ∈ s) = (r ∈ s') := hP.symm ▸ he.symm
  have he' : (Prod.fst ⁻¹' s : Set DiskPair) =ᵐ[P] Prod.fst ⁻¹' s' :=
    (ae_of_ae_map hf.aemeasurable he₁).mono fun x hx => hx
  rw [Measure.restrict_congr_set he', ← Measure.restrict_map hf hs', hP, Measure.restrict_congr_set he]

/-- The terminal characters determine the joint law. -/
theorem DiskTerminal.unique {q b C : ℝ} {a : CircleWord} {P P' : Measure DiskPair}
    (hq : 0 < q) (ha : a.ordered) (h : DiskTerminal q b C a P) (h' : DiskTerminal q b C a P') :
    P = P' := by
  have := h.isProbabilityMeasure hq ha
  have := h'.isProbabilityMeasure hq ha
  refine pair_ext fun A hA φ => ?_
  obtain ⟨J, hJ, e⟩ := h.2 φ
  obtain ⟨J', hJ', e'⟩ := h'.2 φ
  rw [e A hA, e' A hA]
  have hJJ := tendstoInMeasure_ae_unique hJ.2 hJ'.2
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hJJ] with r hr
  rw [hr]

end IGBlueprint.Lib.N21_1Parts
