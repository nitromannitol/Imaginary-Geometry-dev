import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_SlotField

/-! The law of the slot field is dominated by the opening law (Node 27.4, card 185). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_dominated {k x θ : ℝ} {N : Nest} (hN : N.valid)
    (hk : 0 < k) (h41 : N4_6.Launch41 k) {w : Word} (hw : w.ready)
    {X : Launch} (hX : X.valid N) (hmatch : (N4_6.idLaunch w).matchesOn N k X)
    {G : Fld N.middle.inside → Curve} (hm : Measurable G)
    (hg : (N4_6.idLaunch w).agreement N k G)
    {W : Window} {μ : Measure (Fld W)}
    (hs : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W)
    (hlaw : μ.map (slotField W N x θ k) = openingLaw k N (N4_6.idLaunch w))
    {Q : Measure HField} {T : HField → Fld W} (ht : AEMeasurable T Q) (hac : Q.map T ≪ μ) :
    X.agreement N k G ∧ AEMeasurable (slotField W N x θ k ∘ T) Q ∧
      Q.map (slotField W N x θ k ∘ T) ≪ openingLaw k N X := by
  have hA := N4_6.idLaunch_valid hN hw
  have hE := (h41 N (N4_6.idLaunch w) X hN hA hX hmatch).1
  have hAm := N4_1.experiment_aemeasurable hN hA hk
  have hXm := N4_1.experiment_aemeasurable hN hX hk
  have hsl : Measurable (slotField W N x θ k) := by
    have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := W) (V := N.middle.inside)
      (fun _ z => z + (x : ℂ)) (fun _ _ => θ * chi k)
      (fun _ => (differentiable_id.add_const _).differentiableOn)
      (fun _ a _ b _ h => add_right_cancel h) (fun _ z hz => hs ⟨z, hz, rfl⟩)
      (fun _ _ => measurable_const) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
    exact h1.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Fld W => ()))
  refine ⟨N4_1.agreement_transfer hm hE hAm hXm hg, hsl.comp_aemeasurable ht, ?_⟩
  have h1 : (Q.map T).map (slotField W N x θ k) ≪ μ.map (slotField W N x θ k) := hac.map hsl
  rw [hlaw, AEMeasurable.map_map_of_aemeasurable hsl.aemeasurable ht] at h1
  have h2 : ((N4_6.idLaunch w).experiment N k).map Prod.snd ≪ (X.experiment N k).map Prod.snd :=
    hE.1.map measurable_snd
  unfold Launch.experiment at h2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hAm,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXm] at h2
  exact h1.trans h2

end IGBlueprint.Lib.N27_4
