import MoT.Sk09JoinD
import MoT.Sk09JoinE
import MoT.Sk08Join

/-!
# Section 9, the join: Theorem 9.1 from the pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

open Anc Anc6 Anc7 Anc8

theorem measurable_one_bead (γ : ℝ) : Measurable fun B : Bead γ => Chain.mk (RawChain.single B) :=
  Chain.measurable_mk.comp RawChain.measurable_single

theorem plainBeads_single (γ : ℝ) (h : HField) : plainBeads γ (RawChain.single h) = Chain.mk (RawChain.single (Bead.of γ h)) := by
  unfold plainBeads
  congr 1
  funext n
  by_cases hn : n = 0 <;> simp [RawChain.map, RawChain.single, hn]

/-- **Theorem 9.1 (The inward cut)**, all `w > 0`. -/
theorem join_9_1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    HasLawOn ((coneField γ w).prod (oneCurve (zipperOrientedLaw γ w))) (coneCut γ) (wedge γ w) := by
  obtain ⟨hthick, hthin⟩ := MoT.S09H.final_form hγ hw
  have hmeas : AEMeasurable (coneCut γ) ((coneField γ w).prod (oneCurve (zipperOrientedLaw γ w))) := (Sk08.n8_S1 hγ hw true).2
  obtain ⟨hJ, hJl⟩ := map_inwardCurve hγ hw
  refine ⟨hmeas, ?_⟩
  rw [← hJl] at hmeas ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hmeas hJ]
  rcases le_or_gt (γ ^ 2 / 2) w with h | h
  · obtain ⟨hm, hl⟩ := n9d hγ h
    have e : (coneCut γ ∘ fun p : PlaneField × PlaneRay => (p.1, fun _ : Fin 1 => inwardCurve p.2)) =ᵐ[coneRay γ w]
        (fun B : Bead γ => Chain.mk (RawChain.single B)) ∘ fun p => Bead.of γ (slitField γ p.2 p.1) := by
      filter_upwards [hthick h] with p hp
      exact hp.trans (plainBeads_single γ _)
    rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable (measurable_one_bead γ).aemeasurable hm, hl,
      Measure.map_map (measurable_one_bead γ) (Bead.measurable_of γ)]
    unfold wedge rawWedge
    rw [ite_eq_left h, Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single]
    exact congrArg (fun F => (thickField γ w).map F) (funext fun k => (plainBeads_single γ k).symm)
  · obtain ⟨C, ⟨_, hC⟩, hch⟩ := n9g hγ hw h
    rw [← hC]
    refine Measure.map_congr ?_
    filter_upwards [hthin h, hch] with p hp hc
    exact hp _ (hc.2 _ fun g => Classical.epsilon_spec (hc.1 g))

end MoT.Sk09
