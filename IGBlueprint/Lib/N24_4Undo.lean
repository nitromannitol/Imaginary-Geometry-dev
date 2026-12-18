import IGBlueprint.Lib.N24_4View
import IGBlueprint.Lib.N24_4Passive
import IGBlueprint.Lib.N24_5H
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

theorem shift_measurable {p : Seed} (hp : p.good) : Measurable (Prod.map dRay (dField p)) :=
  ((measurable_viewedAt (Real.log 2)).comp measurable_fst).prodMk
    ((measurable_inChart_scale (N21_2.seed_r_pos hp) (by norm_num : (2 : ℂ) ≠ 0)
      (-p.b * Real.log 2)).comp measurable_snd)

theorem shift_canonical {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hcanon : ∀ᵐ x ∂J, x.1.canonical) :
    ∀ᵐ x ∂J.map (Prod.map dRay (dField p)), x.1.canonical := by
  let T := Prod.map dRay (dField p)
  let S : PlanePair p → PlanePair p := Prod.map (fun e => e.viewedAt (-Real.log 2))
    (fun h => h.inChart ⊤ (fun z => (2 : ℂ)⁻¹*z) (fun _ => -(-p.b * Real.log 2)))
  have hm : Measurable S :=
    ((measurable_viewedAt _).comp measurable_fst).prodMk
      ((measurable_inChart_scale (N21_2.seed_r_pos hp) (by norm_num : (2 : ℂ)⁻¹ ≠ 0)
        _).comp measurable_snd)
  have he : (J.map T).map S = J := by
    rw [Measure.map_map hm (shift_measurable hp)]
    have hi : S ∘ T =ᵐ[J] id := by
      filter_upwards [hcanon] with x hx
      exact Prod.ext (undo_viewed hx.1 _) (inChart_scale_inv (N21_2.seed_r_pos hp)
        (by norm_num : (2 : ℂ) ≠ 0) _ _)
    rw [Measure.map_congr hi,Measure.map_id]
  have hn : ∀ᵐ x ∂J.map T, x.1.normalized :=
    (ae_map_iff (shift_measurable hp).aemeasurable (measurable_fst measurableSet_normalized)).2
      (Filter.Eventually.of_forall fun x => normalized_viewed x.1 _)
  have hs : ∀ᵐ x ∂J.map T, (S x).1.canonical :=
    ae_of_ae_map hm.aemeasurable (by rwa [he])
  filter_upwards [hn,hs] with x hx h
  have h' := canonical_viewed h (Real.log 2)
  have hg := undo_viewed hx (-Real.log 2)
  rw [neg_neg] at hg
  exact hg ▸ (show ((x.1.viewedAt (-Real.log 2)).viewedAt (Real.log 2)).canonical from h')

end IGBlueprint.Lib.N24_4
