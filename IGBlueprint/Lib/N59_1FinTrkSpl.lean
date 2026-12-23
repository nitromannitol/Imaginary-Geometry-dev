import IGBlueprint.Lib.N59_1FinTrkWlk
import IGBlueprint.Lib.N59_1FinTrkLnd
import IGBlueprint.Lib.N59_1FinTrkCln
import IGBlueprint.Lib.N59_1FinTrkLaw
import IGBlueprint.Lib.N47_3FinOff
import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N7_4FinAM
import IGBlueprint.Lib.N13_2FinSD

/-!
# Node 59.1, Step 1: cutting the walk at the end of a stage

`split`: a simple curve which is a join is cut at a time. `path_seg`: the path of a strand of finite life. `wtime_pos`: a line stage has positive
length. `next_line`: after a flow stage which ends there is a line stage. `after_line`: after a line stage the side ahead is free.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)

variable {A B D : Curve} {T' : ℝ}

theorem const_part (A : Curve) (t : ℝ) : A.part t t = Curve.const (A.run t) := by
  unfold Curve.part Curve.const
  exact N17_2Chart.ofFun_congr fun u => by rw [sub_self, zero_mul, add_zero]

/-- **A simple curve which is a join is cut at a time.** -/
theorem split (hA : A.Simple) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (h : A.part 0 T' = B.join D) (hBD : B.finish = D.start)
    (hB : B.Nontrivial → B.Simple) (hD : D.start ≠ D.finish) : ∃ T ∈ Ico 0 T', B = A.part 0 T ∧ D = A.part T T' := by
  have hT0 : 0 < T' := by
    refine h0.lt_of_ne fun e => hD ?_
    have h2 : (A.part 0 T').trace = B.trace ∪ D.trace := by rw [h, N7_3Fin.trace_join hBD]
    rw [← e, const_part, DefectA06.trace_const] at h2
    have h3 : ∀ p ∈ D.trace, p = A.run 0 := fun p hp => mem_singleton_iff.1 (h2 ▸ Or.inr hp)
    rw [h3 _ (N15_8Fin.start_mem D), h3 _ (N15_8Fin.finish_mem D)]
  by_cases hn : B.Nontrivial
  · have hs := arc_simple hA le_rfl hT0 h1
    have h2 : B.start ≠ B.finish := fun e => zero_ne_one (hB hn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)
    rw [h] at hs
    obtain ⟨ϑ, hϑ, h3, h4, h5, h6⟩ := N13_2Fin.parts_of hs hBD h2 hD
    obtain ⟨φ, hφ⟩ := part_param hA le_rfl hT0 h1
    rw [h] at hφ
    have h7 := hφ.part hA hs le_rfl h1 le_rfl hϑ.1 hϑ.2.le
    have h8 := hφ.part hA hs le_rfl h1 hϑ.1.le hϑ.2 le_rfl
    rw [hφ.zero, h3] at h7
    rw [hφ.one, h4] at h8
    refine ⟨φ ϑ, ⟨?_, ?_⟩, h7, h8⟩
    · rw [← hφ.zero]; exact hφ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hϑ.1.le, hϑ.2.le⟩ hϑ.1.le
    · conv_rhs => rw [← hφ.one]
      exact hφ.mono ⟨hϑ.1.le, hϑ.2.le⟩ ⟨zero_le_one, le_rfl⟩ hϑ.2
  · have h2 : B = Curve.const B.start := const_of_trivial (by
      rcases (Set.not_nontrivial_iff.1 (show ¬ B.trace.Nontrivial from hn)).eq_empty_or_singleton with e | ⟨p, e⟩
      · exact absurd (N15_8Fin.start_mem B) (by rw [e]; exact notMem_empty _)
      · have := N15_8Fin.start_mem B
        rw [e] at this ⊢; rw [mem_singleton_iff.1 this])
    have h3 : B.start = D.start := by
      rw [← hBD]
      have := N15_8Fin.finish_mem B
      rw [h2, DefectA06.trace_const] at this
      rw [← h2] at this; exact (mem_singleton_iff.1 this).symm
    have h4 : A.part 0 T' = D := by rw [h, h2, h3]; exact N7_4Fin.const_join_all D
    have h5 : A.run 0 = D.start := by rw [← h4]; exact (N47_3Fin.run_part_zero ..).symm
    exact ⟨0, ⟨le_rfl, hT0⟩, by rw [const_part, h5, ← h3]; exact h2, h4.symm⟩

/-- **The path of a strand of finite life.** -/
theorem path_seg {v : Word} {X : Stage} (hX : Reg v X) (hl : 0 < X.life) (ht : X.life < ⊤) :
    X.path = X.segment X.life.toNNReal := by
  set T := X.life.toNNReal with hT
  have hTl : (T : ℝ≥0∞) = X.life := ENNReal.coe_toNNReal ht.ne
  have hT0 : 0 < T := by rw [← ENNReal.coe_lt_coe, hTl]; exact hl
  have h1 : X.path.trace = (X.segment T).trace := by
    refine Subset.antisymm (fun p hp => ?_) fun p hp => ?_
    · induction p using OnePoint.rec with
      | infty => exact absurd hp (by
          intro hp
          rw [N9_2Path.trace_path hX.gen] at hp
          obtain ⟨u, hu, h2⟩ := hp
          unfold Stage.fromTime at h2
          split_ifs at h2 with h3
          · exact OnePoint.coe_ne_infty _ h2
          · unfold Stage.endPoint at h2
            rw [ite_eq_right ht.ne] at h2
            exact OnePoint.coe_ne_infty _ h2)
      | coe z =>
        obtain ⟨t, ht', rfl⟩ := N62_8Fin.trace_time hX.gen hp
        exact mem_segment hX T (by rwa [← hTl, ENNReal.coe_le_coe] at ht')
    · obtain ⟨u, -, rfl⟩ := segment_pt hX T hp
      exact mem_path hX.gen u
  have hs := reg_simple hX hl
  have hg := hX.geo hT0 hTl.le
  have h2 : (X.segment T).Nontrivial := by
    refine ⟨_, mem_segment hX T (r := 0) bot_le, _, mem_segment hX T (r := T) le_rfl, fun e => ?_⟩
    exact hT0.ne (hX.inj hTl.le (by simp) (OnePoint.coe_injective e).symm).symm
  have h3 := arc_eq hs (hg.simple h2) le_rfl one_pos le_rfl le_rfl one_pos le_rfl
    (show X.path.start = (X.segment T).start from (N4_3Start.path_start hX.gen).trans hg.start.symm) h1
  rwa [N1_1.part_zero_one, N1_1.part_zero_one] at h3

variable {k : ℝ} {c : Outward} {θ : ℝ} {s : Side}

/-- **A line stage has positive length.** -/
theorem wtime_pos : 0 < wtime c k (foreverTurn θ s) := by
  unfold wtime
  refine lt_min (by show (0 : ℝ≥0∞) < ⊤; exact ENNReal.zero_lt_top) ?_
  unfold Outward.lengthToVertex
  set v := c.state.turn k (foreverTurn θ s).θ
  set σ := wside c k (foreverTurn θ s)
  have hfin : (v.sites σ ∩ σ.ray).Finite := (N10_7Fin.sites_finite v σ).inter_of_left _
  rcases (v.sites σ ∩ σ.ray).eq_empty_or_nonempty with e | hne
  · rw [e, image_empty, sInf_empty]; exact ENNReal.zero_lt_top
  · obtain ⟨x, hx, he⟩ := (hne.image (ENNReal.ofReal ∘ abs)).csInf_mem (hfin.image _)
    rw [← he]
    exact ENNReal.ofReal_pos.2 (abs_pos.2 (N7_2Fin.ray_ne hx.2))

end IGBlueprint.Lib.N59_1Fin
