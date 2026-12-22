import IGBlueprint.Targets
import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N35_3BaseRead
import IGBlueprint.Lib.N35_3BuildRead
import IGBlueprint.Lib.N35_3Lower
import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.N35_3DiskPush
import IGBlueprint.Lib.N35_3Transfer
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N35_2ClusterConvergence

/-!
# Node 35.3: every interior target of a branching word is an interior graph

* `jointDisk_spec`: the chosen joint reading of all disk kernels is a measurable version of each.
* `interiorGraph_of_branching`: for a branching word and any point of the half-plane the branch
  to that point is an interior graph.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

/-- The chosen joint reading is measurable and reads every disk kernel of a legal word. -/
theorem jointDisk_spec (K : ℝ) (hK : 0 < K) :
    Measurable (jointDisk K 0) ∧ ∀ (C : ℝ) (a : CircleWord), a.legal →
      DiskVersion K 0 C a (fun h => jointDisk K 0 ((C,a),h)) := by
  obtain ⟨G, hG, hb⟩ := baseRead35 K hK
  exact Classical.epsilon_spec
    (p := fun G : (ℝ × CircleWord) × DiskField → Radial => Measurable G ∧
      ∀ (C : ℝ) (a : CircleWord), a.legal → DiskVersion K 0 C a (fun h => G ((C,a),h)))
    (buildRead35 K G hG hb fun C a ha => lower35 K hK C a ha)

/-- The branch to any point of the half-plane is an interior graph when the word branches. -/
theorem interiorGraph_of_branching {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.branching K)
    {u : ℂ} (hu : u ∈ H) : interiorGraph K w u := by
  have hK0 : 0 < K := by linarith
  have ha := circular35 K w hK hw u hu
  have hv := (jointDisk_spec K hK0).2 (w.diskConstant K u) (w.circular K u) ha.1
  have hl := diskPush35 K hK0 _ ha.1 _ _ hv (w.field K) (diskTargetField K u)
    (diskField35 K w hK hw u hu ha)
  refine ⟨ha.1, ha.2.1, ha.2.2, ?_, hl, ?_⟩
  · exact Classical.epsilon_spec
      (p := DiskVersion K 0 (w.diskConstant K u) (w.circular K u)) ⟨_, hv⟩
  · have ht : -2 < (w.circular K u).total := by rw [ha.2.1]; linarith
    have hr : ∀ᵐ r ∂radial K (0/Real.sqrt K) (w.circular K u),
        r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) := by
      filter_upwards [N35_2.legal_radial_global (μ := 0/Real.sqrt K) hK0 ha.1,
        N35_2.ae_allword_tip_convergence (μ := 0/Real.sqrt K) hK0 ha.1 ht] with r h1 h2
      exact ⟨h1.1, h1.2, h2⟩
    rw [← diskK_fst K hK0 _ ha.1 (w.diskConstant K u)] at hr
    have h2 := ae_of_ae_map measurable_fst.aemeasurable hr
    rw [← hl.2] at h2
    exact ae_of_ae_map hl.1 h2

end IGBlueprint.Lib.N35_3
