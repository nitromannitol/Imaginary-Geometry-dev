import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-! # Piece 15.O1: the dimension of the whole-plane trace -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O1

/-- "Dimension at most `d`" is a measurable set of curves, also for the whole finite trace. -/
theorem measurableSet_dim_plane (d : ℝ) : MeasurableSet {c : Curve | dimH c.finiteTrace ≤ ENNReal.ofReal d} := by
  have hK : ∀ m : ℕ, IsCompact (Metric.closedBall (0 : ℂ) m) := fun m => isCompact_closedBall _ _
  have e : {c : Curve | dimH c.finiteTrace ≤ ENNReal.ofReal d} =
      ⋂ m : ℕ, ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ),
        {c : Curve | Metric.closedBall (0 : ℂ) m ∩ c.finiteTrace ⊆ Lib.N4_7Meas.cover t} ∩
          {_c : Curve | Lib.N4_7Meas.Small q n t} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    have h1 : c.finiteTrace = ⋃ m : ℕ, Metric.closedBall (0 : ℂ) m ∩ c.finiteTrace := by
      rw [← iUnion_inter, Metric.iUnion_closedBall_nat, univ_inter]
    rw [h1, dimH_iUnion, iSup_le_iff, ← h1]
    exact forall_congr' fun m => Lib.N4_7Meas.dimH_le_iff ((hK m).inter_right (Lib.N4_7Meas.isClosed_finiteTrace c)) d
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => ?_
  exact (Lib.N4_7Meas.measurableSet_sub (hK m) (Lib.N4_7Meas.isOpen_cover t)).inter (MeasurableSet.const _)

/-- The finite trace of the path of a ray is the ray and the start. -/
theorem finiteTrace_path {b : Prop} {e : PlaneRay} (he : Lib.N73_1Fin.Good b e) : e.path.finiteTrace ⊆ insert 0 (range e.η) := by
  intro z hz
  have hz' : pt z ∈ e.path.trace := hz
  rw [Lib.N24_5Ray.path_eq_ofRaw he.gen he.trans, Lib.N15_3G1Cut.trace_ofRaw] at hz'
  obtain ⟨u, hu⟩ := hz'
  change Lib.N24_5Ray.pathFun e u = pt z at hu
  unfold Lib.N24_5Ray.pathFun at hu
  split_ifs at hu with h1 h2
  · exact Or.inl (OnePoint.coe_injective hu).symm
  · exact Or.inr ⟨_, OnePoint.coe_injective hu⟩
  · exact absurd hu.symm (OnePoint.coe_ne_infty z)

/-- **The whole-plane trace has dimension at most `1 + k/8`**, the start included. -/
theorem ae_dim_plane {k ρ : ℝ} (μ : ℝ) (hk : flowing k) (hρ : -2 < ρ) :
    ∀ᵐ c ∂wpTrace k ρ μ, dimH c.finiteTrace ≤ ENNReal.ofReal (1 + k / 8) := by
  have hg := Lib.N73_1Fin.wp_ae_good (μ := μ) hk hρ
  refine (ae_map_iff (Lib.N73_1Fin.aemeasurable_path hg) (measurableSet_dim_plane _)).2 ?_
  have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
  have h1 := Lib.N28_4Fin.ae_dimH_range (p := ⟨k, ρ, -μ * Real.sqrt k⟩) ⟨hk.1, hρ⟩ hk.2
  have e : Seed.rayLaw ⟨k, ρ, -μ * Real.sqrt k⟩ = wpLaw k ρ μ := by
    unfold Seed.rayLaw Seed.μ
    congr 1
    field_simp
  rw [e] at h1
  filter_upwards [hg, h1] with r hr hd
  refine (dimH_mono (finiteTrace_path hr)).trans ?_
  rw [insert_eq, dimH_union, dimH_singleton]
  exact max_le (by positivity) hd

end MoT.S15O1
