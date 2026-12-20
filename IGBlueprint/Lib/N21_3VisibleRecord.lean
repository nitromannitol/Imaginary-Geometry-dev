import IGBlueprint.Lib.N21_3AngleLaw
import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N20_0CausalGap
import IGBlueprint.Lib.N21_3Meas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

def visibleRay (p : Seed) (e : PlaneRay) : PlaneRay :=
  if p.ρ=0 then e.forget else e

theorem measurable_visibleRay (p : Seed) : Measurable (visibleRay p) := by
  unfold visibleRay
  split_ifs
  · exact measurable_forget
  · exact measurable_id

def VisibleRecord (p : Seed) (s : ℝ) (x : PlanePair p) :=
  (visibleRay p x.1).record p.ρ s

theorem measurable_visibleRecord (p : Seed) (s : ℝ) : Measurable (VisibleRecord p s) :=
  (measurable_fixed_record p s).comp ((measurable_visibleRay p).comp measurable_fst)

def eraseRecord (p : Seed) (s : ℝ) (z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) :=
  if p.ρ=0 then (z.1,fun t=>((z.2.1 t).1,(0:ℝ),(z.2.1 t).2.2),
      CircleWord.reciprocal (-(z.2.1 s).1.arg) (-(z.2.1 s).1.arg) p.ρ) else z

theorem measurable_eraseRecord (p : Seed) (s : ℝ) : Measurable (eraseRecord p s) := by
  unfold eraseRecord
  split_ifs
  · have hp : Measurable (fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord=>fun t=>((z.2.1 t).1,(0:ℝ),(z.2.1 t).2.2)) :=
      Measurable.of_eval fun t=>((measurable_pi_apply t).comp measurable_snd.fst).fst.prodMk
        (measurable_const.prodMk ((measurable_pi_apply t).comp measurable_snd.fst).snd.snd)
    have ha : Measurable (fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord=> -(z.2.1 s).1.arg) :=
      (Complex.measurable_arg.comp ((measurable_pi_apply s).comp measurable_snd.fst).fst).neg
    exact measurable_fst.prodMk (hp.prodMk ((measurable_reciprocal p.ρ).comp (ha.prodMk ha)))
  · exact measurable_id

theorem visibleRecord_read (p : Seed) (s : ℝ) (x : PlanePair p) :
    VisibleRecord p s x=eraseRecord p s (x.1.record p.ρ s) := by
  by_cases hr : p.ρ=0 <;> simp [VisibleRecord,visibleRay,eraseRecord,hr,PlaneRay.record,
    PlaneRay.past,PlaneRay.initial,PlaneRay.v,PlaneRay.w,PlaneRay.forget,fracTurn]
  rfl

theorem visibleRecord_filtration_le (p : Seed) (J : Measure (PlanePair p)) (s : ℝ) :
    readSigma J (VisibleRecord p s)≤recFilt J p.ρ s := by
  apply readSigma_mono
  rw [show VisibleRecord p s=eraseRecord p s ∘ (fun x : PlanePair p=>x.1.record p.ρ s) from funext (visibleRecord_read p s)]
  exact observed_comp_le (measurable_eraseRecord p s)

theorem visible_centerValue (p : Seed) (e : PlaneRay) (s : ℝ) :
    centerValue (visibleRay p e) p s=centerValue e p s := by
  by_cases hr : p.ρ=0 <;> simp [visibleRay,hr,centerValue_explicit,PlaneRay.V,PlaneRay.forget,uu]

theorem visible_outside (p : Seed) (e : PlaneRay) (s : ℝ) :
    (visibleRay p e).outside s=e.outside s := by
  by_cases hr : p.ρ=0 <;> simp [visibleRay,hr,PlaneRay.outside,PlaneRay.trace,PlaneRay.forget]

end IGBlueprint.Lib.N21_3
