import IGBlueprint.Lib.N49_5FinDefs
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N35_4Fin
import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N47_2FinAsm

/-!
# Node 49.5: `PathStep`

The radial paths to `u` and to the labels: from 35.3 (existence, start, agreement up to the split) and 35.4 (`u` is missed).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u v : ℂ}

theorem half_ne (hu : u ∈ H) : pt u ≠ pt 0 ∧ pt u ≠ pole ∧ pt u ∈ half := by
  refine ⟨fun h => ?_, OnePoint.coe_ne_infty u, u, hu, rfl⟩
  have hp : (0 : ℝ) < u.im := hu
  rw [OnePoint.coe_injective h] at hp; simp at hp

theorem target_int (hu : u ∈ H) (g : HField) : targetBranch K w (pt u) g = interiorTarget K w u g := by
  obtain ⟨h1, h2, h3⟩ := half_ne hu
  show N36_2Fin.targetBranch K w (pt u) g = _
  unfold N36_2Fin.targetBranch
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; rfl

theorem whole_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Whole (radialTarget K w u g) ∧ N23_1Fin.AllGen (radialTarget K w u g).W ∧ (radialTarget K w u g).W 0 = 2 * u.arg := by
  filter_upwards [N51_1Fin.Tre.start_ae h35 hK hw hu] with g ⟨h1, h2⟩
  refine ⟨h1.whole, h1.gen, h2.trans ?_⟩
  show 2 * (u - ((0 : ℝ) : ℂ)).arg = _
  simp

theorem path_sub {r : Radial} (h : Whole r) : r.path.trace ⊆ closure disc := by
  rw [N47_2Fin.path_def, N5_2.trace_ofFun h.cont_path]
  rintro _ ⟨x, -, rfl⟩
  unfold N47_2Fin.pathF
  split_ifs
  · exact N47_2Fin.mem_cdisc.2 (h.tip_mem _)
  · exact N47_2Fin.mem_cdisc.2 (by simp)

theorem miss_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hv : v ∈ H) (hne : v ≠ u) :
    ∀ᵐ g ∂w.field K, pt u ∉ (interiorTarget K w v g).trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := ((h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id).2.1 v hv).1
  have hx : N33_1Fin.hd v u ∈ D := mem_ball_zero_iff.2 (N47_2Fin.norm_hd_lt hv hu)
  have huv : u - star v ≠ 0 := N62_7Fin.sub_star_ne hv (le_of_lt hu)
  have hx0 : N33_1Fin.hd v u ≠ 0 := fun h => by
    have h7 := N33_1Fin.dh_hd hv huv
    rw [h] at h7
    refine hne (Eq.trans ?_ h7)
    simp [N33_1Fin.dh]
  have h2 := ((N35_4Fin.n35_4 K hK0 hK.2).2 (w.circular K v) 0 h1.1 (by rw [h1.2.1]; linarith [hK.1])).1 _ hx hx0
  rw [zero_div] at h2
  filter_upwards [N47_2Fin.of_radial hK0 h1 h2, whole_ae h35 hK hw hv] with g h3 h4 h5
  have hc := N59_2Fin.continuous_diskToHalf v hv
  have h6 : (interiorTarget K w v g).trace = diskToHalf v '' (radialTarget K w v g).path.trace :=
    (N59_2Fin.map_facts' (N19_2.isCompact_trace _) subset_rfl hc.continuousOn).2.2
  rw [h6] at h5
  obtain ⟨y, hy, e⟩ := h5
  refine h3 ?_
  have h7 : y ∈ closure disc := N49_5Fin.path_sub h4.1 hy
  have h8 := N47_2Fin.roundIn_dth hv h7
  rw [e, N47_2Fin.roundIn_pt hv (le_of_lt hu)] at h8
  rw [h8]; exact hy

theorem pathStep : PathStep := by
  intro h35 K w hK hw u hu v hv
  have hvH := fun n => (hv n).1
  filter_upwards [whole_ae h35 hK hw hu, ae_all_iff.2 fun n => whole_ae h35 hK hw (hvH n),
    ae_all_iff.2 fun n => miss_ae h35 hK hw hu (hvH n) (hv n).2,
    ae_all_iff.2 fun n => N51_1Fin.Tre.split_ae h35 hK hw (subset_closure (half_ne hu).2.2) (subset_closure (half_ne (hvH n)).2.2)
      (fun h => (hv n).2 (OnePoint.coe_injective h).symm)] with g h1 h2 h3 h4
  refine ⟨h1.1, h1.2.1, h1.2.2, fun n => (h2 n).1, fun n => (h2 n).2.1, fun n => (h2 n).2.2, fun n => ?_, h3⟩
  have h5 := h4 n
  show (interiorTarget K w u g).toSplit half _ _ = (interiorTarget K w (v n) g).toSplit half _ _
  rw [← target_int hu, ← target_int (hvH n)]; exact h5

end IGBlueprint.Lib.N49_5Fin
