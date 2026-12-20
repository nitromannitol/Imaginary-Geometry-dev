import IGBlueprint.Lib.N21_3VisibleTransfer
import IGBlueprint.Lib.N21_3CenterReads
import IGBlueprint.Lib.N21_3TestMean
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

def fullRecordRead (p : Seed) (t : ℝ) (z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) :=
  if p.ρ=0 then recMap p.ρ t (z.1,markMap t (fun u=>((z.2.1 u).1,(z.2.1 u).2.2)),z.2.2) else z

theorem measurable_fullRecordRead (p : Seed) (t : ℝ) : Measurable (fullRecordRead p t) := by
  unfold fullRecordRead
  split_ifs
  · have h (u : ℝ) : Measurable (fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord=>z.2.1 u) :=
      (measurable_pi_apply u).comp measurable_snd.fst
    exact (measurable_recMap p.ρ t).comp (measurable_fst.prodMk
      (((measurable_markMap t).comp (Measurable.of_eval fun u=>(h u).fst.prodMk (h u).snd.snd)).prodMk measurable_snd.snd))
  · exact measurable_id

theorem ae_fullRecordRead {p : Seed} (hp : p.good) {K : Measure (PlanePair p)}
    (hKray : K.map Prod.fst=p.rayLaw) (t : ℝ) :
    (fun x : PlanePair p=>x.1.record p.ρ t)=ᵐ[K] fullRecordRead p t ∘ VisibleRecord p t := by
  filter_upwards [ae_of_ae_map (measurable_fst : Measurable (Prod.fst : PlanePair p→PlaneRay)).aemeasurable
      (hKray.symm ▸ ae_passive p hp)] with x hx
  by_cases hr : p.ρ=0
  · have hP : (fun u=>((VisibleRecord p t x).2.1 u |>.1,(VisibleRecord p t x).2.1 u |>.2.2))=x.1.unmarked t := by
      funext u
      simp only [VisibleRecord,visibleRay,if_pos hr,PlaneRay.forget,PlaneRay.record,PlaneRay.past,PlaneRay.unmarked]
    simp only [fullRecordRead,if_pos hr,Function.comp_apply,hP,markMap_unmarked hx.1 hx.2]
    have hh := record_eq x.1 p.ρ (s:=t) (t:=t) le_rfl
    rw [hh]
    rfl
  · simp [fullRecordRead,VisibleRecord,visibleRay,hr]

theorem reference_variance_read {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (hKray : K.map Prod.fst=p.rayLaw) (t : ℝ) (g : PlaneTest) (hg : resonant p.r g) :
    ∃ c : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord)→ℝ,Measurable c ∧
      (∀ᵐ x∂J,c (VisibleRecord p t x)=greenCov (x.1.outside t) g g) ∧
      (∀ᵐ x∂K,c (VisibleRecord p t x)=greenCov (x.1.outside t) g g) := by
  haveI := hK.1
  let X (x : PlanePair p) := x.2.character g
  have hXm : Measurable X := (measurable_character (seed_r_pos hp) hg).comp measurable_snd
  have hXi : Integrable X K := Integrable.of_bound hXm.aestronglyMeasurable 1
    (ae_of_all _ fun x=>by unfold X ModField.character; rw [IGBlueprint.Lib.norm_cis])
  obtain ⟨c,hcm,hc⟩ := exists_record_condExp ((measurable_fixed_record p t).comp measurable_fst) hXi
  obtain ⟨M,hM,hχ⟩ := exists_charMart K hK
  let v z := -2*Real.log ‖c (fullRecordRead p t z)‖
  have hvm : Measurable v := measurable_const.mul (Real.measurable_log.comp
    ((hcm.comp (measurable_fullRecordRead p t)).norm))
  have hKv : ∀ᵐ x∂K,v (VisibleRecord p t x)=greenCov (x.1.outside t) g g := by
    filter_upwards [hc,(hχ g hg).2 t,ae_fullRecordRead hp hKray t] with x hx hy hz
    have he : c (fullRecordRead p t (VisibleRecord p t x))=charGaussian (M t x g) (greenCov (x.1.outside t) g g) := by
      rw [← show x.1.record p.ρ t=fullRecordRead p t (VisibleRecord p t x) from hz]
      exact hx.symm.trans hy
    unfold v
    rw [he,norm_charGaussian_cm,Real.log_exp]
    ring
  have hKv' : ∀ᵐ x∂K,v ((visibleRay p x.1).record p.ρ t)=greenCov ((visibleRay p x.1).outside t) g g := by
    filter_upwards [hKv] with x hx
    rwa [visible_outside]
  refine ⟨v,hvm,?_,hKv⟩
  filter_upwards [ae_visible_transfer hp hJ hK (P:=fun e=>v (e.record p.ρ t)=greenCov (e.outside t) g g) hKv'] with x hx
  rwa [visible_outside] at hx

end IGBlueprint.Lib.N21_3
