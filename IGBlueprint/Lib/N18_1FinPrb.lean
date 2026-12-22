import IGBlueprint.Lib.N18_1FinPrbB
import IGBlueprint.Lib.N18_1FinStep
import IGBlueprint.Lib.N18_1FinKap
import IGBlueprint.Lib.N21_2FinTests

/-!
# Node 18.1: the side probabilities from a strip coupling

`sideProb`: the difference of the two fields of a strip coupling has mean `2 a Re z`, and it is `b` on the
left of the path and `-b` off the left. So the probability `p z` of the left side has
`b (2 p z - 1) = 2 a Re z` in the sense of distributions. Both sides are continuous.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The mean of a field on a test function. -/
theorem gff_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {h : Ω → Fld U} {m : ℂ → ℝ}
    (hG : GFF P h m) (φ : Test U) :
    Integrable (fun ω => h ω φ) P ∧ ∫ ω, h ω φ ∂P = ∫ z, m z * φ z := by
  have := hG.1
  have hX : IsZBGFFProcess U (fun φ ω => h ω φ - ∫ z, m z * φ z) P := hG.2.2
  have h1 : Integrable (fun ω => h ω φ - ∫ z, m z * φ z) P :=
    (hX.gaussian.hasGaussianLaw_eval φ).memLp_two.integrable (by norm_num)
  have h2 : Integrable (fun ω => h ω φ) P := by
    refine (h1.add (integrable_const (∫ z, m z * φ z))).congr (Eventually.of_forall fun ω => ?_)
    simp
  refine ⟨h2, ?_⟩
  have h3 : ∫ ω, (h ω φ - ∫ z, m z * φ z) ∂P = 0 := hX.centered φ
  rw [integral_sub h2 (integrable_const _)] at h3
  simp at h3
  linarith

open Classical in
/-- The Borel version of the difference of the fields. -/
def sgn (b : ℝ) (x : Curve × ℂ) : ℝ := if x ∈ leftPairs then b else -b

theorem meas_sgn (b : ℝ) : Measurable (sgn b) :=
  Measurable.ite measurableSet_leftPairs measurable_const measurable_const

theorem abs_sgn (b : ℝ) (x : Curve × ℂ) : |sgn b x| ≤ |b| := by
  unfold sgn; split_ifs <;> simp

theorem sgn_loc (b : ℝ) (c : Curve) : LocallyIntegrable fun z => sgn b (c, z) :=
  N9_5Fin.bdd_loc ((meas_sgn b).comp (measurable_const.prodMk measurable_id)) fun _ => abs_sgn b _

variable {μ : Measure Curve} [IsProbabilityMeasure μ]

/-- Almost every chord misses almost every point of the strip. -/
theorem ae_off (hch : ∀ᵐ c ∂μ, halfChord c)
    (hoff : ∀ z ∈ points Vstrip, ∀ᵐ c ∂μ, pt (stripToH z) ∉ c.trace) :
    ∀ᵐ c ∂μ, ∀ᵐ z : ℂ, z ∈ points Vstrip → (c, z) ∈ offPairs := by
  have hm : MeasurableSet {x : Curve × ℂ | x.2 ∈ points Vstrip → (x.1, x.2) ∈ offPairs} := by
    have e : {x : Curve × ℂ | x.2 ∈ points Vstrip → (x.1, x.2) ∈ offPairs} =
        (Prod.snd ⁻¹' points Vstrip)ᶜ ∪ offPairs := by
      ext x; exact imp_iff_not_or
    rw [e]
    exact (measurable_snd Vstrip.isOpen.measurableSet).compl.union measurableSet_offPairs
  refine (Measure.ae_ae_comm hm).2 (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points Vstrip
  · filter_upwards [hch, hoff z hz] with c h1 h2 _ using ⟨h1, hz, h2⟩
  · exact Eventually.of_forall fun c h => absurd h hz

open Classical in
/-- Off the chord the Borel version is the frozen difference. -/
theorem reg_sgn (b : ℝ) {c : Curve} (h : ∀ᵐ z : ℂ, z ∈ points Vstrip → (c, z) ∈ offPairs) :
    regular Vstrip (fun x => if onLeft c x then b else -b) = regular Vstrip fun z => sgn b (c, z) := by
  refine (regular_ae ((sgn_loc b c).locallyIntegrableOn _) ?_).symm
  refine (ae_restrict_iff' Vstrip.isOpen.measurableSet).2 ?_
  filter_upwards [h] with z hz hzV
  have e : (c, z) ∈ leftPairs ↔ onLeft c z := ⟨fun h => h.2, fun h => ⟨hz hzV, h⟩⟩
  unfold sgn
  by_cases hl : onLeft c z
  · rw [ite_eq_left hl, ite_eq_left (e.2 hl)]
  · rw [ite_eq_right hl, ite_eq_right fun h => hl (e.1 h)]

/-- The mean difference is continuous in the point. -/
theorem cont_mean (b : ℝ) (hch : ∀ᵐ c ∂μ, halfChord c)
    (hoff : ∀ z ∈ points Vstrip, ∀ᵐ c ∂μ, pt (stripToH z) ∉ c.trace) :
    ContinuousOn (fun z => ∫ c, sgn b (c, z) ∂μ) (points Vstrip) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun _ => |b|) (Eventually.of_forall fun w =>
    ((meas_sgn b).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun c => abs_sgn b _) (integrable_const _) ?_
  filter_upwards [hch, hoff z hz] with c h1 h2
  obtain ⟨r, hr, h3⟩ := side_near h1 hz h2
  refine (continuousAt_const (y := sgn b (c, z))).congr ?_
  filter_upwards [ball_mem_nhds z hr] with w hw
  obtain ⟨h4, h5, h6⟩ := h3 c h1 (mem_ball_self hr) w hw
  have e : (c, z) ∈ leftPairs ↔ (c, w) ∈ leftPairs :=
    ⟨fun h => ⟨⟨h1, h4, h5⟩, h6.1 h.2⟩, fun h => ⟨⟨h1, hz, h2⟩, h6.2 h.2⟩⟩
  show sgn b (c, z) = sgn b (c, w)
  unfold sgn
  by_cases hl : (c, z) ∈ leftPairs
  · rw [ite_eq_left hl, ite_eq_left (e.1 hl)]
  · rw [ite_eq_right hl, ite_eq_right fun h => hl (e.2 h)]

/-- The mean difference in terms of the probability of the left side. -/
theorem mean_sgn (b : ℝ) (hch : ∀ᵐ c ∂μ, halfChord c) {z : ℂ} (hz : z ∈ points Vstrip)
    (hoff : ∀ᵐ c ∂μ, pt (stripToH z) ∉ c.trace) :
    ∫ c, sgn b (c, z) ∂μ = b * (2 * μ.real {c | onLeft c z} - 1) := by
  have hA : MeasurableSet {c : Curve | (c, z) ∈ leftPairs} :=
    (measurable_id.prodMk measurable_const) measurableSet_leftPairs
  have e1 : μ.real {c | onLeft c z} = μ.real {c | (c, z) ∈ leftPairs} := by
    refine measureReal_congr ?_
    filter_upwards [hch, hoff] with c h1 h2
    exact propext ⟨fun h => ⟨⟨h1, hz, h2⟩, h⟩, fun h => h.2⟩
  have e2 : (fun c => sgn b (c, z)) =
      fun c => {c : Curve | (c, z) ∈ leftPairs}.indicator (fun _ => 2 * b) c - b := by
    funext c
    unfold sgn
    by_cases h : (c, z) ∈ leftPairs
    · rw [ite_eq_left h, indicator_of_mem (show c ∈ {c : Curve | (c, z) ∈ leftPairs} from h)]; ring
    · rw [ite_eq_right h, indicator_of_notMem (show c ∉ {c : Curve | (c, z) ∈ leftPairs} from h)]; ring
  rw [e1, e2, integral_sub ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_const _ hA]
  simp
  ring

/-- **The side probabilities** from a strip coupling. -/
theorem sideProb : SideProb := by
  intro q w a b cf hq hw hb ⟨P, hP, hG1, hG2, hp, _, hd⟩ hch hoff
  have hlaw : P.map Prod.fst = adjLaw q w w := by
    have e : adjLaw q w w = (paired q (.adjacent w w)).map Prod.fst := (N4_5ZT.paired_fst hq hw).symm
    rw [e, ← hp.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp.1]
    rfl
  have hμ : IsProbabilityMeasure (adjLaw q w w) :=
    hlaw ▸ (inferInstance : IsProbabilityMeasure (P.map Prod.fst))
  generalize adjLaw q w w = μ at hlaw hμ hch hoff ⊢
  have hae : ∀ᵐ x ∂P, x.2.1 - x.2.2 = regular Vstrip fun z => sgn b (x.1, z) := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (hlaw.symm ▸ ae_off hch hoff)
    filter_upwards [hd, h1] with x h2 h3
    rw [h2]; exact reg_sgn b h3
  have key : EqOn (fun z => ∫ c, sgn b (c, z) ∂μ) (fun z => 2 * a * z.re) (points Vstrip) := by
    refine N21_2Fin.eqOn_of_tested Vstrip.isOpen (cont_mean b hch hoff) (by fun_prop) fun φ => ?_
    obtain ⟨i1, m1⟩ := gff_mean hG1 φ
    obtain ⟨i2, m2⟩ := gff_mean hG2 φ
    have hφ : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hF : Integrable (fun x : Curve × ℂ => sgn b x * φ x.2) (μ.prod volume) := by
      refine (hφ.comp_snd μ).bdd_mul (meas_sgn b).aestronglyMeasurable (c := |b|)
        (Eventually.of_forall fun x => abs_sgn b x)
    have s1 : ∫ z, (∫ c, sgn b (c, z) ∂μ) * φ z = ∫ c, (∫ z, sgn b (c, z) * φ z) ∂μ := by
      rw [integral_integral_swap (f := fun c z => sgn b (c, z) * φ z) hF]
      exact integral_congr_ae (Eventually.of_forall fun z => (integral_mul_const _ _).symm)
    have s2 : ∫ c, (∫ z, sgn b (c, z) * φ z) ∂μ = ∫ x, (x.2.1 φ - x.2.2 φ) ∂P := by
      have hm : AEStronglyMeasurable (fun c => ∫ z, sgn b (c, z) * φ z) (P.map Prod.fst) := by
        rw [hlaw]; exact hF.aestronglyMeasurable.integral_prod_right'
      rw [← hlaw, integral_map measurable_fst.aemeasurable hm]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have h1 : (x.2.1 - x.2.2) φ = ∫ z, sgn b (x.1, z) * φ z := by
        rw [hx, N25_2.regular_apply ((sgn_loc b x.1).locallyIntegrableOn _)]
      exact h1.symm
    rw [s1, s2, integral_sub i1 i2, m1, m2]
    have e1 : ∫ z : ℂ, -a * z.re * φ z = -∫ z : ℂ, a * z.re * φ z := by
      rw [← integral_neg]; congr 1; funext z; ring
    have e2 : ∫ z : ℂ, 2 * a * z.re * φ z = 2 * ∫ z : ℂ, a * z.re * φ z := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    rw [e1, e2]; ring
  intro z hz
  have h1 : ∫ c, sgn b (c, z) ∂μ = 2 * a * z.re := key hz
  rw [mean_sgn b hch hz (hoff z hz)] at h1
  field_simp
  linarith

end IGBlueprint.Lib.N18_1Fin
