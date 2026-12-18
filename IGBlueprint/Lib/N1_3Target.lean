import IGBlueprint.Lib.N1_3Restart
import IGBlueprint.Lib.N1_1LocalGap

/-! The mean is linear in capacity and homogeneous of degree one in length.
The only possibility is zero. The physical martingale problem then has
exactly the drift of a passive mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_3
open IGBlueprint N1_1 InteractingSLE InteractingSLE.Sec7.Lemma71C
  InteractingSLE.Sec7.PocketTraversal
variable {E : Set Curve} {μ : Measure Curve}

theorem target_centered [IsProbabilityMeasure μ]
    (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c) (ha : ∀ᵐ c ∂μ, c ∈ E)
    (hz : ∀ c, WE E c 0 = 0)
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)}
    {m : ℝ} (hm : Martingale (fun t c => WE E c t - m*t) F μ) : m = 0 := by
  have mean (t : ℝ≥0) : (∫ c, WE E c t ∂μ) = m * t := by
    have hi : Integrable (fun c => WE E c t) μ := by
      refine ((hm.integrable t).add (integrable_const (m*(t : ℝ)))).congr ?_
      exact Eventually.of_forall fun c => sub_add_cancel _ _
    have he := integral_martingale_zero hm (fun c => by simp [hz]) t
    rw [integral_sub hi (integrable_const _)] at he
    simpa using sub_eq_zero.mp he
  have he := dilation_read hdil hE hg ha (α := 2) (by norm_num) 4
  norm_num at he
  have hw := measurable_WE_at hE (fun c hc => (hg c hc).2.1)
  have hh := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) he
  change (∫ x, id x ∂μ.map (fun c => 2 * WE E c 1)) = (∫ x, id x ∂μ.map (fun c => WE E c 4)) at hh
  rw [integral_map ((hw 1).const_mul 2).aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (hw 4).aemeasurable measurable_id.aestronglyMeasurable] at hh
  change (∫ c, 2 * WE E c 1 ∂μ) = ∫ c, WE E c 4 ∂μ at hh
  rw [integral_const_mul,mean,mean] at hh
  norm_num at hh
  linarith

theorem passive_body (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hr : RestartU μ (fun _ _ ν => ν = μ)) :
    ∃ q, OneBody .right (fun _ => μ) q 0 := by
  haveI : IsProbabilityMeasure μ := hr.1
  obtain ⟨E,hE,hnull,hg⟩ := exists_measurable_ae (target_goodD hdil hr)
  have ha : ∀ᵐ c ∂μ, c ∈ E := mem_ae_iff.2 hnull
  have hd := fun c hc => (hg c hc).2.1
  have hm := measurable_WE_at hE hd
  have hz (c : Curve) : WE E c 0 = 0 := by
    by_cases h : c ∈ E
    · exact WE_zero h (hd c h) (hg c h).2.2
    · simp only [WE,drvE,indicator_of_notMem h,StageLaw.reg_eq continuous_const]
  obtain ⟨m,σ,hσ,hM,hQ⟩ := target_levy hdil hr hE hg ha hm hz
  have h0 := target_centered hdil hE hg ha hz hM
  subst m
  simp only [zero_mul,sub_zero] at hM hQ
  let F := ContinuousLevy.filt hm
  let M := fun (t : ℝ≥0) c => -WE E c t
  have hN : Martingale M F μ := hM.neg
  have hN2 : Martingale (fun t c => M t c ^ 2 - σ^2 * t) F μ := by
    simpa only [M,neg_sq] using hQ
  have hc (c : Curve) : Continuous (M · c) := (continuous_WE E c).neg
  have hloc := Martingale.IsLocalMartingale hN (fun c => (hc c).isCadlag)
  have hloc2 := Martingale.IsLocalMartingale hN2
    (fun c => (((hc c).pow 2).sub (continuous_const.mul NNReal.continuous_coe)).isCadlag)
  have hw : Adapted F (fun t c => WE E c t) := fun t => (hM.stronglyAdapted t).measurable
  refine ⟨σ^2,oneBody_right_of_gap hσ (by norm_num) ?_⟩
  intro x hx
  have hv : Adapted F (fun t c => VE E x c t) := fun t =>
    MartChar.measurable_rightImg_realPath (𝓕 := F) (W := fun t c => WE E c t)
      hw (continuous_WE E) x t
  have hae : ∀ᵐ c ∂μ, c ∈ E ∧ GoodD c := ha.mono fun c hc => ⟨hc,hg c hc⟩
  have hg' : GapData μ E x σ (2-2) := by
    refine gapData_of_local hx (by norm_num) hae hw hv hN.stronglyAdapted hc
      (fun c => by simp [M,hz]) hloc hloc2 ?_
    filter_upwards [hae] with c h t
    obtain ⟨-, -, -, -, he, -⟩ := mark_fields_stageE h.1 h.2.1 h.2.2.1 h.2.2.2 hx
    change VE E x c t - WE E c t = x + -WE E c t + _
    exact (congrArg (fun z => z - WE E c t) (he t)).trans (by ring)
  rw [sub_self] at hg'
  refine ⟨E,hE,hd,hae.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩,hg',?_⟩
  intro he
  subst σ
  exact deterministic_of_zero_noise hx (by norm_num) hae hg'

end IGBlueprint.Lib.N1_3
