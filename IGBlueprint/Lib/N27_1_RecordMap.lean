import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_MarkFactor

/-! Node 27.1, piece 13c: the stopped record is a measurable function of the receiver ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}

-- 13c
theorem recordMap (hv : d.valid k) :
    ∃ ρ : Ray → Rc, Measurable ρ ∧ ∀ᵐ x ∂d.P, ρ (d.γ x 0) = d.rc x := by
  set V := around d.b.U (d.z 0) with hV
  have hc : ∀ᵐ x ∂d.P, ∀ m, d.γ x 0 m ∈ N20_0.planeCont := by
    filter_upwards [(LabelRegular hv.1 0).1] with x hx m
    exact (hx m).1
  obtain ⟨τ, hτ, hT⟩ := StopFactor (V := V) (X := fun x => d.γ x 0) hc hv.2.1
  obtain ⟨g, hg, hsi⟩ := MarkFactor (V := V) (X := fun x => d.γ x 0) hc hv.2.1 hv.2.2
  have hp : Measurable fun r : Ray => (r, τ r) := measurable_id.prodMk hτ
  refine ⟨fun r => ((τ r, historyReadW V (r, τ r)), historyShift V (r, τ r), (g r).1, (g r).2),
    ?_, ?_⟩
  · exact (hτ.prodMk ((measurable_historyReadW V).comp hp)).prodMk
      (((measurable_historyShift V).comp hp).prodMk
        ((measurable_fst.comp hg).prodMk (measurable_snd.comp hg)))
  · filter_upwards [hc, hT, hsi] with x hx hTx hsix
    have hj : historyShift V (d.γ x 0, d.T x) =
        if V = ⊤ then (d.γ x 0 0).index (min (d.T x) (Ray.endTime V (d.γ x 0) 0)) else 0 := by
      unfold historyShift
      split_ifs
      · simp only [N22_1.historyIndex, planeContinuous_eq_of_mem (hx 0), Ray.endTime]
      · rfl
    have hh := history_eq_historyReadW V hx (d.T x)
    rw [← hTx, ← hsix, ← hh, hj]
    rfl

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025
