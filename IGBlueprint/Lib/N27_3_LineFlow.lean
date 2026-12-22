import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N6_3Line
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N61_1F
import InteractingSLE.Spec.Sec7.Lemma75Bridge
import InteractingSLE.Spec.Seal.Final
import IGBlueprint.Lib.N25_2GffLaw

/-! Node 27.3: every boundary line of a fixed gate pair is a flow line of IG I. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The graph reading of the field, translated back to its root, is almost surely the completed
trace of an IG I flow line. No legality and no freeness of the root is used. -/
theorem ae_line_flow {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    ∃ (η : HField → ℝ≥0 → ℂ) (ζ : HField → ℝ≥0∞),
      IsFlowLine k b.value b.changes x θ b.law id η ζ ∧
      ∀ᵐ h ∂b.law, b.line k x θ h = completedTrace (η h) (ζ h) := by
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  obtain ⟨η, ζ, hF⟩ := InteractingSLE.Seal.Final.exists_isFlowLine (κ := k) (x := x) (θ := θ)
    (hκ := hk.1) (hκ4 := hk.2) (b := b.value) (jumps := b.changes) (hb := hb)
    (P := b.law) (h := id) (hh := hB)
  refine ⟨η, ζ, hF, ?_⟩
  have hA : BoundaryLine k b x θ b.law id (fun h => completedTrace (η h) (ζ h)) :=
    ⟨N6_3Line.aemeasurable_completed hk.1 hF, η, ζ, hF, ae_of_all _ fun _ => rfl⟩
  obtain ⟨h', hT, hP⟩ := N5_2.pathOf_boundary_all hk.1 hA
  have hG := (N5_4.fieldGraph_graphPath hk.1 (N5_2.word_ordered b k x θ)).2
  unfold PathOf HasLawOn at hP
  have hae := ae_of_ae_map hP.1 (hP.2 ▸ hG)
  filter_upwards [hae] with h hh
  have e : h' h = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h := by
    rw [N42_1Translation.pullAdd_translate x (θ * chi k) h]
    exact InteractingSLE.Lemma75Bridge.eq_flowField_of_isTranslateAddConst (hT h)
  change (graphPath k (b.word k x θ)
    (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)).map (translate x) = _
  change graphPath k (b.word k x θ) (h' h) = _ at hh
  rw [← e, hh, N61_1.map_comp_curve (N5_2.continuous_translate _) (N5_2.continuous_translate _)]
  have he : translate (x : ℂ) ∘ translate (-(x : ℂ)) = id := by
    funext z
    cases z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt (z + (-(x : ℂ)) + (x : ℂ)) = pt z
      congr 1
      ring
  rw [he, N61_1.map_id_curve]

end IGBlueprint.Lib.N27_3
