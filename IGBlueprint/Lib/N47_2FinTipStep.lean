import IGBlueprint.Lib.N47_2FinTipCon
import IGBlueprint.Lib.N42_1FinLaw
import IGBlueprint.Lib.N40_1FinLaw
import InteractingSLE.Spec.Exist.StagedLawData

/-!
# Node 47.2, the single step

A flow-line driver of IG I, given the retained history (`𝒢`), and the sampled strand of the blueprint
walk, given the record of the walk (`𝒟`), for one field. On an event where the coarse record is a
function of the fine one (`Knows`) and both launch at the same angle in the same field, they agree:

* `step`: almost surely on `A`, if the word is ready, the driver is the driver of the sampled strand
  (`DrivesQ`, at rational times), and if the word is not ready, the lifetime is zero;
* `DrivesQ.drives`: agreement at all times up to which the driver is continuous.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N42_1Fin (sampler Cont field_char charGaussian_eq measurable_cis integrable_cis)

variable {k : ℝ}

/-- Agreement of a driver and a stage at rational times, with the same lifetime. -/
def DrivesQ (E : (ℝ≥0 → ℝ) × ℝ≥0∞) (a : Stage) : Prop :=
  E.2 = a.life ∧ ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → E.1 (q : ℝ).toNNReal = a.W (q : ℝ).toNNReal

theorem Drives.rat {E : (ℝ≥0 → ℝ) × ℝ≥0∞} {a : Stage} (h : Drives E a) : DrivesQ E a :=
  ⟨h.1, fun _ hq => h.2 _ hq⟩

theorem DrivesQ.congr {E : (ℝ≥0 → ℝ) × ℝ≥0∞} {a b : Stage} (h : DrivesQ E a) (h' : DrivesQ (a.W, a.life) b) :
    DrivesQ E b :=
  ⟨h.1.trans h'.1, fun q hq => (h.2 q (hq.trans_eq h'.1.symm)).trans (h'.2 q hq)⟩

/-- **Agreement at all times** up to which the driver is continuous. -/
theorem DrivesQ.drives {E : (ℝ≥0 → ℝ) × ℝ≥0∞} {a : Stage} (h : DrivesQ E a) (ha : Continuous a.W)
    (hl : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (hE : ContinuousOn E.1 (Iic t)) : E.1 t = a.W t := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · have h1 := h.2 0 (by simpa using hl)
    have h2 : t = 0 := h0.symm
    simpa [h2] using h1
  · have hC : IsClosed {s : ℝ≥0 | E.1 (min s t) = a.W (min s t)} := by
      refine isClosed_eq ?_ (ha.comp (continuous_id.min continuous_const))
      exact hE.comp_continuous (continuous_id.min continuous_const) fun s => mem_Iic.2 (min_le_right _ _)
    have hD : Dense (range fun q : ℚ => ((q : ℝ).toNNReal : ℝ≥0)) :=
      DenseRange.comp (g := Real.toNNReal) (f := ((↑) : ℚ → ℝ))
        (Function.Surjective.denseRange fun x => ⟨x, Real.toNNReal_coe⟩) Rat.denseRange_cast continuous_real_toNNReal
    have h1 := hD.open_subset_closure_inter (isOpen_Iio (a := t))
    have h2 : closure (Iio t ∩ range fun q : ℚ => ((q : ℝ).toNNReal : ℝ≥0)) ⊆
        {s : ℝ≥0 | E.1 (min s t) = a.W (min s t)} := by
      refine closure_minimal ?_ hC
      rintro _ ⟨hq, q, rfl⟩
      show E.1 (min _ t) = a.W (min _ t)
      rw [min_eq_left (le_of_lt hq)]
      exact h.2 q (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hq) ht)
    have h3 : t ∈ closure (Iio t) := by
      rw [closure_Iio' (a := t) ⟨(0 : ℝ≥0), h0⟩]; exact self_mem_Iic
    have h4 := closure_minimal (h1.trans h2) hC h3
    simpa using h4

theorem measurableSet_drivesQ {Ω : Type} [MeasurableSpace Ω] {E : Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} (hE : Measurable E)
    {a : Ω → Stage} (ha : Measurable a) : MeasurableSet {ω | DrivesQ (E ω) (a ω)} := by
  have h1 : Measurable fun ω => (a ω).life := PathMeasurable.measurable_life.comp ha
  have h2 : ∀ t : ℝ≥0, Measurable fun ω => (a ω).W t := fun t =>
    (N2_3.measurable_drive_W_at t).comp (N2_3.measurable_toDrive.comp ha)
  have h3 : ∀ t : ℝ≥0, Measurable fun ω => (E ω).1 t := fun t => (measurable_pi_apply t).comp (measurable_fst.comp hE)
  have e : {ω | DrivesQ (E ω) (a ω)} = {ω | (E ω).2 = (a ω).life} ∩ ⋂ q : ℚ,
      ({ω | (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < (a ω).life}ᶜ ∪
        {ω | (E ω).1 (q : ℝ).toNNReal = (a ω).W (q : ℝ).toNNReal}) := by
    ext ω
    simp only [DrivesQ, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
  rw [e]
  exact (measurableSet_eq_fun (measurable_snd.comp hE) h1).inter (MeasurableSet.iInter fun q =>
    (measurableSet_lt measurable_const h1).compl.union (measurableSet_eq_fun (h3 _) (h2 _)))

/-- Word fields with the same characters on the rational tests are equal. -/
theorem field_ext {v w : Word} (h : ∀ p : RatIdx, ∫ T, cis (T (ratTest p)) ∂v.field k =
    ∫ T, cis (T (ratTest p)) ∂w.field k) : v.field k = w.field k := by
  have := N7_1F.isProb_word k v
  have := N7_1F.isProb_word k w
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => ?_
  have h3 := h ⟨s, q⟩
  simp only [ratTest, N42_1Fin.cis_eq] at h3
  exact h3

/-- **Words with the same field** have the same heights and are ready together. -/
theorem heights_of_field (hk : 0 < k) {v w : Word} (hv : v.ordered) (hw : w.ordered)
    (h : v.field k = w.field k) : (v.ready ↔ w.ready) ∧ v.heights k = w.heights k := by
  have := N7_1F.isProb_word k v
  have h1 := N7_1F.gff_word k v
  have h2 := N7_1F.gff_word k w
  rw [← h] at h2
  have h3 := Exist.StagedLaw.eq_of_isGFFWithBoundaryData' (N37_3.mean_spec k v) (N37_3.mean_spec k w) h1 h2
  obtain ⟨-, a, -, b⟩ := N7_4Fin.same_of_heights hk hv hw ⟨v.marks ∪ w.marks,
    (N42_1Fin.marks_finite v).union (N42_1Fin.marks_finite w),
    fun y hy => h3 y (fun h => hy (.inl h)) fun h => hy (.inr h)⟩
  exact ⟨a, b⟩

/-- A variable of modulus one whose mean has modulus one is constant. -/
theorem ae_const_of_norm {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℂ} (hf : ∀ᵐ ω ∂ν, ‖f ω‖ ≤ 1) {c : ℂ} (hc : ‖c‖ = 1) (h : ∫ ω, f ω ∂ν = c) :
    ∀ᵐ ω ∂ν, f ω = c := by
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hf with h1 | h1
  · rw [average_eq_integral, h] at h1
    exact h1
  · rw [h, hc] at h1
    simp at h1

/-- The driver and the force points of the stage are continuous. -/
def ContD (a : Stage) : Prop := Continuous a.W ∧ ∀ s i, Continuous (a.V s i)

open scoped Classical in
theorem measurableSet_cont : MeasurableSet {a : Stage | ContD a} := by
  have h1 : Measurable fun a : Drive => (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
    comap_measurable _
  have h2 : Measurable fun a : Drive => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h1))
  have h3 := (h2.comp N2_3.measurable_toDrive) (measurableSet_singleton true)
  convert h3 using 1
  ext a
  simp only [ContD, mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_singleton_iff, decide_eq_true_eq]

variable {Ω : Type} {𝒢 𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {A : Set Ω} {E : Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} {X : Ω → HField} {v : Ω → Word} {θ : ℝ}

omit [StandardBorelSpace Ω] in
/-- The strand of the ready word of a fixed record, against a word with the same field. -/
theorem fine_strand (hk : flowing k) {κ : Measure Ω} [IsProbabilityMeasure κ] {Y : Ω → HField}
    (hY : Measurable Y) {u w : Word} (hu : u.ordered) (hw : w.ordered) (h : κ.map Y = u.field k)
    (he : u.field k = w.field k) (hr : u.ready) :
    ∀ᵐ ω ∂κ, DrivesQ ((sampleStage (k, w, Y ω)).W, (sampleStage (k, w, Y ω)).life) (sampleStage (k, u, Y ω)) ∧
      ContD (sampleStage (k, u, Y ω)) := by
  obtain ⟨h1, h2⟩ := heights_of_field hk.1 hu hw he
  have h3 := sample_congr hk (h1.1 hr) hr h2.symm
  have h4 := N40_1Fin.ae_sample hk hr (N40_1Fin.ae_reg hk hr)
  rw [← he, ← h] at h3
  rw [← h] at h4
  filter_upwards [ae_of_ae_map hY.aemeasurable h3, ae_of_ae_map hY.aemeasurable h4] with ω a1 a2
  exact ⟨⟨a1.1, fun q _ => by rw [show (sampleStage (k, w, Y ω)).W = _ from a1.2.2]⟩, ⟨a2.1.fr.1, a2.1.fr.2.1⟩⟩

/-- The conclusion of the single step at one sample. -/
def Agree (k : ℝ) (E : (ℝ≥0 → ℝ) × ℝ≥0∞) (v : Word) (g : HField) : Prop :=
  (v.ready → DrivesQ E (sampleStage (k, v, g)) ∧ ContD (sampleStage (k, v, g))) ∧ (¬ v.ready → E.2 = 0)

omit [StandardBorelSpace Ω] in
theorem measurableSet_agree (hE : Measurable E) {Y : Ω → HField} (hY : Measurable Y) (hv : Measurable v) :
    MeasurableSet {ω | Agree k (E ω) (v ω) (Y ω)} := by
  have h1 : MeasurableSet {ω | (v ω).ready} := N42_1Fin.measurableSet_ready hv
  have h2 : Measurable fun ω => sampleStage (k, v ω, Y ω) :=
    sampler.1.comp (measurable_const.prodMk (hv.prodMk hY))
  have e : {ω | Agree k (E ω) (v ω) (Y ω)} = ({ω | (v ω).ready}ᶜ ∪ ({ω | DrivesQ (E ω) (sampleStage (k, v ω, Y ω))} ∩
      (fun ω => sampleStage (k, v ω, Y ω)) ⁻¹' {a | ContD a})) ∩ ({ω | (v ω).ready} ∪ {ω | (E ω).2 = 0}) := by
    ext ω
    simp only [Agree, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage, or_iff_not_imp_left, not_not]
  rw [e]
  exact (h1.compl.union ((measurableSet_drivesQ hE h2).inter (h2 measurableSet_cont))).inter
    (h1.union (measurableSet_eq_fun (measurable_snd.comp hE) measurable_const))

omit [StandardBorelSpace Ω] in
/-- **The single step, under one coarse conditional law.** -/
theorem coarse_step (hk : flowing k) {Y : Ω → HField} (hY : Measurable Y) (hv : Measurable v)
    {ν : Measure Ω} [IsProbabilityMeasure ν] {κ : Kernel Ω Ω} [IsMarkovKernel κ] (hν : ν = ν.bind κ)
    (hκ : ∀ᵐ ω ∂ν, (v ω).ordered ∧ (∀ᵐ ω' ∂κ ω, v ω' = v ω) ∧ (κ ω).map Y = (v ω).field k)
    {w : Word} (hw : w.ordered) (hm : ν.map Y = w.field k)
    (hr : w.ready → ∀ᵐ ω ∂ν, Drives (E ω) (sampleStage (k, w, Y ω))) (hn : ¬ w.ready → ∀ᵐ ω ∂ν, (E ω).2 = 0) :
    ∀ᵐ ω ∂ν, Agree k (E ω) (v ω) (Y ω) := by
  have hev : ∀ φ : HTest, Measurable fun ω => cis (Y ω φ) := fun φ =>
    measurable_cis.comp ((measurable_distOn_apply φ).comp hY)
  have hchar : ∀ (μ : Measure Ω) (u : Word), μ.map Y = u.field k → ∀ φ : HTest,
      ∫ ω, cis (Y ω φ) ∂μ = ∫ T, cis (T φ) ∂u.field k := fun μ u h φ => by
    rw [← h, integral_map hY.aemeasurable]
    exact (measurable_cis.comp (measurable_distOn_apply φ)).aestronglyMeasurable
  -- the words have the field of `w`
  have h1 : ∀ᵐ ω ∂ν, (v ω).field k = w.field k := by
    have h2 : ∀ᵐ ω ∂ν, ∀ p : RatIdx, ∫ T, cis (T (ratTest p)) ∂(v ω).field k =
        ∫ T, cis (T (ratTest p)) ∂w.field k := by
      refine ae_all_iff.2 fun p => ?_
      set V := N42_1Fin.gc IGBlueprint.H (ratTest p) (ratTest p)
      set r : ℂ := ((Real.exp (-V / 2) : ℝ) : ℂ) with hrdef
      have hr0 : r ≠ 0 := by rw [hrdef]; exact_mod_cast (Real.exp_pos _).ne'
      have h3 := integral_mix hν (f := fun ω => cis (Y ω (ratTest p)))
        (integrable_cis ((measurable_distOn_apply _).comp hY).aestronglyMeasurable)
      rw [hchar ν w hm, field_char, charGaussian_eq] at h3
      have h4 : ∀ᵐ ω ∂ν, ∫ ω', cis (Y ω' (ratTest p)) ∂κ ω =
          cis (∫ z, (v ω).mean k z * ratTest p z) * r := hκ.mono fun ω a => by
        rw [hchar _ _ a.2.2, field_char, charGaussian_eq]
      rw [integral_congr_ae h4, integral_mul_const] at h3
      have h5 := ae_const_of_norm (ν := ν) (f := fun ω => cis (∫ z, (v ω).mean k z * ratTest p z))
        (Eventually.of_forall fun ω => by unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
        (c := cis (∫ z, w.mean k z * ratTest p z)) (by unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
        (mul_right_cancel₀ hr0 h3).symm
      filter_upwards [h5] with ω a
      rw [field_char, field_char, charGaussian_eq, charGaussian_eq, a]
    exact h2.mono fun ω a => field_ext a
  by_cases hwr : w.ready
  · have h6 : ∀ᵐ ω ∂ν, (v ω).ready → DrivesQ ((sampleStage (k, w, Y ω)).W, (sampleStage (k, w, Y ω)).life)
        (sampleStage (k, v ω, Y ω)) ∧ ContD (sampleStage (k, v ω, Y ω)) := by
      have m1 : Measurable fun ω => sampleStage (k, w, Y ω) :=
        sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk hY))
      have m2 : Measurable fun ω => sampleStage (k, v ω, Y ω) :=
        sampler.1.comp (measurable_const.prodMk (hv.prodMk hY))
      refine ae_of_mix hν ?_ ?_
      · have m3 : Measurable fun ω => ((sampleStage (k, w, Y ω)).W, (sampleStage (k, w, Y ω)).life) :=
          (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp (N2_3.measurable_toDrive.comp m1)).prodMk
            (PathMeasurable.measurable_life.comp m1)
        have m4 := (N42_1Fin.measurableSet_ready hv).inter
          ((measurableSet_drivesQ m3 m2).inter (m2 measurableSet_cont)).compl
        convert m4 using 1
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, Classical.not_imp]
      · filter_upwards [hκ, h1] with ω a1 a2
        by_cases hr' : (v ω).ready
        · filter_upwards [a1.2.1, fine_strand hk hY a1.1 hw a1.2.2 a2 hr'] with ω' b1 b2 _
          rw [b1]; exact b2
        · filter_upwards [a1.2.1] with ω' b1 b2
          exact absurd (b1 ▸ b2) hr'
    filter_upwards [hr hwr, h6, h1, hκ] with ω a1 a2 a3 a4
    have a5 := (heights_of_field hk.1 a4.1 hw a3).1
    exact ⟨fun hr' => ⟨a1.rat.congr (a2 hr').1, (a2 hr').2⟩, fun hn' => absurd (a5.2 hwr) hn'⟩
  · filter_upwards [hn hwr, h1, hκ] with ω a1 a3 a4
    have a5 := (heights_of_field hk.1 a4.1 hw a3).1
    exact ⟨fun hr' => absurd (a5.1 hr') hwr, fun _ => a1⟩

theorem step_of_measurable (hk : flowing k) (h𝒢 : 𝒢 ≤ mΩ) (h𝒟 : 𝒟 ≤ mΩ) (hA : Knows 𝒢 𝒟 P A)
    (hE : Measurable E) (hX : Measurable X) (hv : Measurable v)
    (h1 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → ∃ (b' : ℝ → ℝ) (J' : Finset ℝ) (h' : Ω → HField),
      (∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, h' ω = X ω) ∧
        IsFlowLineDriver k b' J' θ (condExpKernel P 𝒢 ω₀) h' (fun t ω => (E ω).1 t) fun ω => (E ω).2)
    (h2 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → (v ω₀).ordered ∧ (∀ᵐ ω ∂condExpKernel P 𝒟 ω₀, v ω = v ω₀) ∧
      (condExpKernel P 𝒟 ω₀).map (fun ω => shift (X ω) (θ * chi k)) = (v ω₀).field k) :
    ∀ᵐ ω ∂P, ω ∈ A → Agree k (E ω) (v ω) (shift (X ω) (θ * chi k)) := by
  have hY : Measurable fun ω => shift (X ω) (θ * chi k) := (N42_1Fin.measurable_shift _).comp hX
  obtain ⟨A', hA', hAA'⟩ := hA.known
  have hAn : NullMeasurableSet A P := ((h𝒢 _ hA').nullMeasurableSet).congr hAA'.symm
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := 𝒢) ?_ ?_
  · have h3 := hAn.inter (measurableSet_agree (k := k) hE hY hv).compl.nullMeasurableSet
    convert h3 using 1
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Classical.not_imp]
  · filter_upwards [h1, hA.ae_mem h𝒢, hA.tower h𝒢 h𝒟, CondKernelAe.ae_ae_condExpKernel (m := 𝒢) h2,
      hA.ae_notMem h𝒢] with ω₀ a1 a2 a3 a4 a5
    by_cases h0 : ω₀ ∈ A
    · obtain ⟨b', J', h', e, hF⟩ := a1 h0
      obtain ⟨w, hw, hm, hr, hn⟩ := driver_sample hk hF
      have e' : (fun ω => shift (h' ω) (θ * chi k)) =ᵐ[condExpKernel P 𝒢 ω₀] fun ω => shift (X ω) (θ * chi k) :=
        e.mono fun ω h => by show shift (h' ω) _ = _; rw [h]
      rw [Measure.map_congr e'] at hm
      have hκ : ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, (v ω).ordered ∧ (∀ᵐ ω' ∂fine h𝒟 P ω, v ω' = v ω) ∧
          (fine h𝒟 P ω).map (fun ω => shift (X ω) (θ * chi k)) = (v ω).field k := by
        filter_upwards [a2 h0, a4] with ω b1 b2
        exact b2 b1
      refine (coarse_step hk hY hv (a3 h0) hκ hw hm (fun hr' => ?_) hn).mono fun ω h _ => h
      filter_upwards [hr hr', e'] with ω b1 b2
      rw [← b2]; exact b1
    · filter_upwards [a5 h0] with ω b b'
      exact absurd b' b

/-- **The single step.** `𝒢` is the retained history of the staged construction, `𝒟` the record of the
blueprint walk, `A` the event of the launch. Given `𝒢`, `E` is a flow-line driver of angle `θ` in the field
`X`; given `𝒟`, the field `X` turned by `θ` is the field of the word `v`. Then almost surely on `A` the
driver `E` is the driver of the sampled strand, or the word is not ready and the lifetime is zero. -/
theorem step (hk : flowing k) (h𝒢 : 𝒢 ≤ mΩ) (h𝒟 : 𝒟 ≤ mΩ) (hA : Knows 𝒢 𝒟 P A)
    (hE : Measurable E) (hX : AEMeasurable X P) (hv : AEMeasurable v P)
    (h1 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → ∃ (b' : ℝ → ℝ) (J' : Finset ℝ) (h' : Ω → HField),
      (∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, h' ω = X ω) ∧
        IsFlowLineDriver k b' J' θ (condExpKernel P 𝒢 ω₀) h' (fun t ω => (E ω).1 t) fun ω => (E ω).2)
    (h2 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → (v ω₀).ordered ∧ (∀ᵐ ω ∂condExpKernel P 𝒟 ω₀, v ω = v ω₀) ∧
      (condExpKernel P 𝒟 ω₀).map (fun ω => shift (X ω) (θ * chi k)) = (v ω₀).field k) :
    ∀ᵐ ω ∂P, ω ∈ A → Agree k (E ω) (v ω) (shift (X ω) (θ * chi k)) := by
  have e1 := hX.ae_eq_mk
  have e2 := hv.ae_eq_mk
  have h3 := step_of_measurable hk h𝒢 h𝒟 hA hE hX.measurable_mk hv.measurable_mk (θ := θ) (P := P)
    (by
      filter_upwards [h1, CondKernelAe.ae_ae_condExpKernel (m := 𝒢) e1] with ω₀ a1 a2 a3
      obtain ⟨b', J', h', e, hF⟩ := a1 a3
      exact ⟨b', J', h', by filter_upwards [e, a2] with ω c1 c2 using c1.trans c2, hF⟩)
    (by
      filter_upwards [h2, CondKernelAe.ae_ae_condExpKernel (m := 𝒟) e1,
        CondKernelAe.ae_ae_condExpKernel (m := 𝒟) e2, e2] with ω₀ a1 a2 a3 a4 a5
      obtain ⟨c1, c2, c3⟩ := a1 a5
      rw [← a4]
      refine ⟨c1, ?_, ?_⟩
      · filter_upwards [c2, a3] with ω d1 d2 using d2.symm.trans d1
      · rw [← c3]
        refine Measure.map_congr ?_
        filter_upwards [a2] with ω d
        rw [← d])
  filter_upwards [h3, e1, e2] with ω a1 a2 a3
  rw [a2, a3]
  exact a1

end IGBlueprint.Lib.N47_2FinTip
