import IGBlueprint.Lib.N24_4Undo
import IGBlueprint.Lib.N24_4Conjugate

/-! The record at the stopped translated time determines the old
record and conversely. No Borel assumption on stopped histories is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace IGBlueprint.Lib.N24_4
variable {p : Seed} (hp : p.good) (d : ℝ) (J : Measure (PlanePair p))
include hp

theorem fst_view :
    MeasurePreserving (fun e : PlaneRay => e.viewedAt d) (J.map Prod.fst)
      ((J.map (rescale p d)).map Prod.fst) := by
  refine ⟨N24_5.measurable_viewedAt d,?_⟩
  rw [Measure.map_map (N24_5.measurable_viewedAt d) measurable_fst,
    Measure.map_map measurable_fst (rescale_measurable hp d)]
  rfl

theorem records_change (hJ : ∀ᵐ x ∂J, x.1.normalized) (τ : PlaneRay → ℝ) :
    let F := fun x : PlanePair p => x.1.record p.ρ (τ (x.1.viewedAt d)+d)
    let G := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    let Q := J.map (rescale p d)
    Measurable[readSigma J F,readSigma Q G] (rescale p d) ∧
    Measurable[readSigma Q G,readSigma J F] (rescale p (-d)) := by
  intro F G Q
  have hQ : ∀ᵐ y ∂Q, rescale p d (rescale p (-d) y) = y := rescale_undo hp d J
  constructor
  · exact read_change (rescale_preserving hp d J) F G (changeRecord d)
      (measurable_changeRecord d) (.of_forall fun x => record_view x.1 d _ _)
  · have hn : ∀ᵐ y ∂Q, F (rescale p (-d) y) = changeRecord (-d) (G y) := by
      filter_upwards [hQ] with y hy
      have he : (y.1.viewedAt (-d)).viewedAt d = y.1 := congrArg Prod.fst hy
      dsimp only [F,G,rescale]
      rw [he,record_view,add_neg_cancel_right]
    have hS := rescale_back hp d hJ
    exact read_change hS G F (changeRecord (-d)) (measurable_changeRecord (-d)) hn

end IGBlueprint.Lib.N24_4
