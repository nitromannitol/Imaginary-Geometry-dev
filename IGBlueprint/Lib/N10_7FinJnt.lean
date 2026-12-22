import IGBlueprint.Lib.N10_7FinAw

/-!
# Node 10.7: joint events of a pass and a sample

The joint law of a pass and of its sample is `μ ⊗ₘ θ`. `joint_apply`, `joint_fst`, `joint_null`: events of
observations and samples. `esc_meas`: the curves that come low after leaving a ball. `rat_high`: a bank
that is high at the rational points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Near' near_iff measurableSet_near)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB)
open IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

section Joint

variable {Ω Z C : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace C]
  {μ : Measure Ω} [IsFiniteMeasure μ] {θ : Kernel Ω C} [IsMarkovKernel θ]

/-- An event of an observation and the sample. -/
theorem joint_apply {F : Ω → Z} (hF : AEMeasurable F μ) {U : Set (Z × C)} (hU : MeasurableSet U) :
    (μ ⊗ₘ θ) {z | (F z.1, z.2) ∈ U} = ∫⁻ ω, θ ω {c | (F ω, c) ∈ U} ∂μ := by
  have hm := hF.measurable_mk
  have hV : MeasurableSet {z : Ω × C | (hF.mk F z.1, z.2) ∈ U} :=
    ((hm.comp measurable_fst).prodMk measurable_snd) hU
  have h1 : (μ ⊗ₘ θ) {z | (F z.1, z.2) ∈ U} = (μ ⊗ₘ θ) {z | (hF.mk F z.1, z.2) ∈ U} := by
    refine measure_congr ?_
    have h2 : ∀ᵐ z ∂(μ ⊗ₘ θ), F z.1 = hF.mk F z.1 := by
      have h3 : ∀ᵐ ω ∂(μ ⊗ₘ θ).map Prod.fst, F ω = hF.mk F ω := by
        have : (μ ⊗ₘ θ).map Prod.fst = μ := Measure.fst_compProd μ θ
        rw [this]; exact hF.ae_eq_mk
      exact ae_of_ae_map measurable_fst.aemeasurable h3
    filter_upwards [h2] with z hz
    show ((F z.1, z.2) ∈ U) = ((hF.mk F z.1, z.2) ∈ U)
    rw [hz]
  rw [h1, Measure.compProd_apply hV]
  refine lintegral_congr_ae ?_
  filter_upwards [hF.ae_eq_mk] with ω hω
  show θ ω {c | (hF.mk F ω, c) ∈ U} = _
  rw [hω]

/-- An event of the first coordinate. -/
theorem joint_fst (E : Set Ω) : (μ ⊗ₘ θ) {z | z.1 ∈ E} ≤ μ E := by
  have h : (μ ⊗ₘ θ).map Prod.fst = μ := Measure.fst_compProd μ θ
  calc _ ≤ (μ ⊗ₘ θ).map Prod.fst E := Measure.le_map_apply measurable_fst.aemeasurable E
    _ = _ := by rw [h]

/-- A null event of the sample, when its conditional law is `κ`. -/
theorem joint_null {F : Ω → Z} {κ : Z → Measure C}
    (h : ∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
      ∫⁻ ω in F ⁻¹' A, θ ω B ∂μ = ∫⁻ ω in F ⁻¹' A, κ (F ω) B ∂μ) {p : C → Prop} {B : Set C}
    (hB : MeasurableSet B) (hpB : ∀ c, ¬ p c → c ∈ B) (h0 : ∀ᵐ ω ∂μ, κ (F ω) B = 0) :
    ∀ᵐ z ∂(μ ⊗ₘ θ), p z.2 := by
  refine measure_mono_null (t := {z : Ω × C | z.2 ∈ B}) (fun z hz => hpB _ hz) ?_
  rw [show {z : Ω × C | z.2 ∈ B} = Prod.snd ⁻¹' B from rfl, Measure.compProd_apply (measurable_snd hB)]
  have h1 := h univ B MeasurableSet.univ hB
  rw [preimage_univ, setLIntegral_univ, setLIntegral_univ] at h1
  refine Eq.trans h1 ?_
  rw [lintegral_congr_ae (g := fun _ => 0) h0, lintegral_zero]

end Joint

/-- The rest of a curve after its first exit from a ball. -/
def aft (ρ : ℝ) (c : Curve) : Curve := c.part (c.firstTime (outB ρ)) 1

theorem measurable_aft (ρ : ℝ) : Measurable (aft ρ) :=
  N17_2Step.measurable_part (N2_9.measurable_firstTime (isClosed_outB ρ)) measurable_const

theorem aft_trace (ρ : ℝ) (c : Curve) : (aft ρ c).trace = c.run '' Icc (c.firstTime (outB ρ)) 1 :=
  N15_1.trace_part c (N2_9.firstTime_nonneg _ _) (N2_9.firstTime_le_one _ _) le_rfl

/-- The same event for a chart in the space of charts. -/
theorem esc_iff {f : BankMap} {ρ b : ℝ} {c : Curve} (hc : c.trace ⊆ closure half) :
    c ∈ Esc (fillChart f) ρ b ↔ c.run 1 ∉ outB ρ ∨ Near' f (bk id) (lowC b) (aft ρ c) := by
  have hid : EqOn (fillChart (bk id)) id (closure half) := fill_bk continuousOn_id
  have hsub : (aft ρ c).trace ⊆ closure half := by
    rw [aft_trace]
    rintro _ ⟨u, hu, rfl⟩
    exact hc ⟨u, ⟨(N2_9.firstTime_nonneg _ _).trans hu.1, hu.2⟩, rfl⟩
  refine or_congr Iff.rfl (Iff.trans ?_ (near_iff fun q hq => by rw [hid hq]; exact hq).symm)
  constructor
  · rintro ⟨u, hu, h⟩
    have h1 : c.run u ∈ (aft ρ c).trace := by rw [aft_trace]; exact ⟨u, hu, rfl⟩
    exact ⟨hsub, _, h1, by rw [hid (hsub h1)]; exact h⟩
  · rintro ⟨-, q, hq, h⟩
    rw [hid (hsub hq)] at h
    rw [aft_trace] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    exact ⟨u, hu, h⟩

/-- A bank that is high at the rational points is high. -/
theorem rat_high {f : SphereMap} (hf : Cht f) {s : Side} {r a : ℝ} (hr : 0 < r)
    (h : ∀ q : ℚ, a ≤ q → f (realPt (s.sign * q)) ∉ lowC r) :
    (∀ x, a ≤ x → f (realPt (s.sign * x)) ∉ lowC (Real.exp (-1) * r)) ∧ f pole ∉ lowC (Real.exp (-1) * r) := by
  have hO : lowC (Real.exp (-1) * r) ⊆ pt '' ball (0 : ℂ) r := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨z, mem_ball_zero_iff.2 (hz.trans_lt ?_), rfl⟩
    exact mul_lt_of_lt_one_left hr (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num))
  have hO' : pt '' ball (0 : ℂ) r ⊆ lowC r := image_mono ball_subset_closedBall
  have hop : IsOpen (pt '' ball (0 : ℂ) r) := OnePoint.isOpenMap_coe _ isOpen_ball
  constructor
  · intro x hx hl
    have hc : Continuous fun y : ℝ => f (realPt (s.sign * y)) :=
      hf.cont.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))) fun y => realPt_mem _
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (hop.preimage hc) x (hO hl)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine h q (hx.trans hq1.le) (hO' (h1 ?_))
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro hl
    have h1 : Tendsto (fun x : ℝ => f (realPt (s.sign * x))) atTop (𝓝 (f pole)) :=
      (hf.cont.continuousWithinAt N17_2Chart.pole_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨far_pole s, Eventually.of_forall fun x => realPt_mem _⟩)
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (h1.eventually (hop.mem_nhds (hO hl)))
    obtain ⟨q, hq1, -⟩ := exists_rat_btwn (show max x₁ a < max x₁ a + 1 by linarith)
    exact h q ((le_max_right _ _).trans hq1.le) (hO' (hx₁ q ((le_max_left _ _).trans hq1.le)))

end IGBlueprint.Lib.N10_7Fin
