import IGBlueprint.Lib.N24_4View
import IGBlueprint.Lib.N24_4Passive
import IGBlueprint.Lib.N24_5D
import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N20_0PlaneMeas

/-! The dilation has a measurable inverse on normalized samples. This
allows transport of almost-sure facts without a measurability assumption
on the predicate being transported. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N24_4
open N24_5 N24_5Scale

theorem measurableSet_normalized : MeasurableSet {e : PlaneRay | e.normalized} := by
  have h : Measurable fun e : PlaneRay => e.U 0 :=
    (measurable_pi_apply _).comp N20_0.measurable_planeU
  exact measurableSet_eq_fun h ((Complex.measurable_arg.comp N21_2.continuous_cis.measurable).comp h)

theorem undo_viewed {e : PlaneRay} (he : e.normalized) (d : ℝ) :
    (e.viewedAt d).viewedAt (-d) = e := by
  rw [N29_1.viewedAt_add,neg_add_cancel,N29_1.viewedAt_zero he]

/-- Change the capacity origin by an arbitrary real time on a joint sample. -/
def rescale (p : Seed) (d : ℝ) (x : PlanePair p) : PlanePair p :=
  (x.1.viewedAt d, x.2.inChart ⊤ (fun z => (Real.exp d : ℂ)*z) (fun _ => -p.b*d))

variable {p : Seed} (hp : p.good) (d : ℝ)
include hp

theorem rescale_measurable : Measurable (rescale p d) :=
  ((measurable_viewedAt d).comp measurable_fst).prodMk
    ((measurable_inChart_scale (N21_2.seed_r_pos hp) (by simp : (Real.exp d : ℂ) ≠ 0)
      (-p.b*d)).comp measurable_snd)

theorem rescale_inverse (x : PlanePair p) (hx : x.1.normalized) :
    rescale p (-d) (rescale p d x) = x := by
  refine Prod.ext (undo_viewed hx d) ?_
  simp only [rescale,Real.exp_neg,Complex.ofReal_inv,mul_neg]
  exact inChart_scale_inv (N21_2.seed_r_pos hp) (by simp) _ _

theorem rescale_preserving (J : Measure (PlanePair p)) :
    MeasurePreserving (rescale p d) J (J.map (rescale p d)) :=
  ⟨rescale_measurable hp d,rfl⟩

theorem rescale_back {J : Measure (PlanePair p)} (h : ∀ᵐ x ∂J, x.1.normalized) :
    MeasurePreserving (rescale p (-d)) (J.map (rescale p d)) J := by
  refine ⟨rescale_measurable hp _,?_⟩
  rw [Measure.map_map (rescale_measurable hp _) (rescale_measurable hp d)]
  have hi : rescale p (-d) ∘ rescale p d =ᵐ[J] id := h.mono fun x hx => rescale_inverse hp d x hx
  rw [Measure.map_congr hi,Measure.map_id]

theorem rescale_undo (J : Measure (PlanePair p)) :
    ∀ᵐ y ∂J.map (rescale p d), rescale p d (rescale p (-d) y) = y := by
  have hn : ∀ᵐ y ∂J.map (rescale p d), y.1.normalized :=
    (ae_map_iff (rescale_measurable hp d).aemeasurable (measurable_fst measurableSet_normalized)).2
      (Filter.Eventually.of_forall fun x => normalized_viewed x.1 _)
  filter_upwards [hn] with y hy
  simpa only [neg_neg] using rescale_inverse hp (-d) y hy

theorem rescale_canonical {J : Measure (PlanePair p)} (h : ∀ᵐ x ∂J, x.1.canonical) :
    ∀ᵐ y ∂J.map (rescale p d), y.1.canonical := by
  have hS := rescale_back hp d (h.mono fun _ hx => hx.1)
  filter_upwards [rescale_undo hp d J,hS.quasiMeasurePreserving.ae h] with y hy hx
  exact hy ▸ (show (rescale p d (rescale p (-d) y)).1.canonical from canonical_viewed hx d)

end IGBlueprint.Lib.N24_4
