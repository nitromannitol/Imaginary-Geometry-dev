import IGBlueprint.Lib.N17_1FinPiece
import InteractingSLE.Spec.Supplement.GW2aContPass

/-!
# Node 17.1: the path of a driver with finite lifetime, and the first piece of a walk

`drv_trace`: the finite points of the path of a driver with a generating trace. `first_tips`: the first piece
of a boundary walk is contained in the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw InteractingSLE PiecewiseConstantBoundaryData
open QuantumZipper (chiC)

theorem min_real {S : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) ≤ S) : (min (t : ℝ≥0∞) S).toNNReal = t := by
  rw [min_eq_left h, ENNReal.toNNReal_coe]

theorem min_life {S : ℝ≥0∞} (t : ℝ≥0) : ((min (t : ℝ≥0∞) S).toNNReal : ℝ≥0∞) ≤ S := by
  rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
  exact min_le_right _ _

/-- The frozen path of a continuous path which is constant from `S` on. -/
theorem frz_eq {V W : ℝ≥0 → ℝ} {S : ℝ≥0∞} (hV : Continuous V) (h0 : V 0 = 0)
    (he : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → V t = W t) (hc : ∀ t : ℝ≥0, S ≤ t → V t = V S.toNNReal) :
    StageLaw.frzPath 0 S W = V := by
  have hk : StageLaw.kill S W = StageLaw.kill S V := by
    funext t; unfold StageLaw.kill
    split_ifs with h
    · exact (he t h).symm
    · rfl
  have e : StageLaw.frzVal 0 S W = V := by
    rw [← StageLaw.frzVal_kill, hk, StageLaw.frzVal_kill]
    funext t
    unfold StageLaw.frzVal
    split_ifs with h1 h2
    · rw [hc t (by rw [h1]; exact zero_le), h1]; simpa using h0.symm
    · rfl
    · have h3 := not_lt.1 h2
      have h4 : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h3
      have h5 := N2_1.endVal_eq hV (ENNReal.toNNReal_pos h1 h4)
      rw [ENNReal.coe_toNNReal h4] at h5
      rw [h5, hc t h3]
  rw [StageLaw.frzPath_eq (by rw [e]; exact hV), e]

/-- **The path of a regular driver** is inside its trace. -/
theorem drv_trace {W : ℝ≥0 → ℝ} {S : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h0 : W 0 = 0)
    (hW : ContinuousOn W {t | (t : ℝ≥0∞) ≤ S}) (hη : IsGeneratingTrace W S η)
    (hi : S = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) :
    (drvPath W S).finiteTrace ⊆ η '' {t | (t : ℝ≥0∞) ≤ S} := by
  have hc : Continuous fun t : ℝ≥0 => (min (t : ℝ≥0∞) S).toNNReal := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
      ((ENNReal.continuous_coe.min continuous_const).tendsto t)
  set V : ℝ≥0 → ℝ := fun t => W (min (t : ℝ≥0∞) S).toNNReal with hV
  set β : ℝ≥0 → ℂ := fun t => η (min (t : ℝ≥0∞) S).toNNReal with hβ
  have hVc : Continuous V := hW.comp_continuous hc fun t => min_life t
  have hVW : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S → V t = W t := fun t ht => by simp only [hV, min_real ht]
  have hβη : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S → β t = η t := fun t ht => by simp only [hβ, min_real ht]
  have hg : IsGeneratingTrace V S β :=
    Restart.isGeneratingTrace_congr_le (Sec7.IsGeneratingTrace.congr_lt hη fun t ht => hVW t ht.le) hβη
  have hV0 : V 0 = 0 := by rw [hVW 0 (by simp)]; exact h0
  set a : Stage := ⟨⟨V, fun _ _ _ => 0, S⟩, β⟩ with ha
  have hgen : a.generated := by
    refine ⟨hg, fun t ht => StageLaw.im_nonneg_of_isGeneratingTrace hg hVc.continuousOn hV0 ht,
      fun t ht => ?_, fun hS => ?_⟩
    · show η (min (t : ℝ≥0∞) S).toNNReal = η (min ((S.toNNReal : ℝ≥0) : ℝ≥0∞) S).toNNReal
      have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
      rw [min_eq_right ht, ENNReal.coe_toNNReal hS, min_self]
    · have h4 := tendsto_norm_atTop_iff_cobounded.1 (hi hS)
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h4
      refine (OnePoint.tendsto_coe_infty.comp h4).congr fun t => ?_
      show pt (η t) = pt (β t)
      rw [hβη t (by rw [show S = ⊤ from hS]; exact le_top)]
  have hp : drvPath W S = a.path := by
    rw [← N61_1.pathOf_killed ⟨[], []⟩ hgen hVc hV0]
    unfold drvPath N61_1.pathOf
    have h1 : ((StageLaw.mkDrive ⟨[], []⟩ S W (fun _ _ => 0) (fun _ _ => 0)).killed ⟨[], []⟩).W =
        (a.toDrive.killed ⟨[], []⟩).W := by
      have h2 : StageLaw.frzPath 0 S W = V := frz_eq hVc hV0 (fun t ht => hVW t ht.le) fun t ht => by
        have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
        simp only [hV]
        rw [min_eq_right ht, ENNReal.coe_toNNReal hS, min_self]
      funext t
      show (if (t : ℝ≥0∞) < S then StageLaw.frzPath 0 S W t else 0) = if (t : ℝ≥0∞) < S then V t else 0
      rw [h2]
    refine congrArg Curve.ofRaw (N61_1.raw_congr ?_ rfl)
    show StageLaw.ctrace _ = StageLaw.ctrace _
    unfold StageLaw.ctrace
    rw [h1]
    rfl
  rw [hp]
  intro z hz
  have hz' : pt z ∈ a.path.trace := hz
  rw [N9_2Path.trace_path hgen] at hz'
  obtain ⟨u, hu, he⟩ := hz'
  unfold Stage.fromTime Stage.endPoint at he
  split_ifs at he with h1 h2
  · exact ⟨_, min_life _, OnePoint.coe_injective he⟩
  · exact absurd he.symm (OnePoint.coe_ne_infty _)
  · exact ⟨_, min_life _, OnePoint.coe_injective he⟩

/-- **The first piece of a boundary walk lies in the walk.** -/
theorem first_tips {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {r : Bool} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞}
    {η : ℝ≥0 → ℂ} (h0 : (D 0).1 0 = 0) (hW : ContinuousOn (D 0).1 {t | (t : ℝ≥0∞) ≤ (D 0).2})
    (hη : IsGeneratingTrace (D 0).1 (D 0).2 η) :
    η '' {t | (t : ℝ≥0∞) ≤ (D 0).2} ⊆ ExplState.physSet κ b J (boundaryWalkSpec b J θ r) D := by
  have hspec : (boundaryWalkSpec b J θ r).2.2[0]? = some (Sum.inl (θ, ⊤)) := by
    simp [boundaryWalkSpec, List.replicate_succ]
  have hlen : 0 < (boundaryWalkSpec b J θ r).2.2.length := (List.getElem?_eq_some_iff.1 hspec).1
  have hi : Exist.StagedLaw.instrTime (boundaryWalkSpec b J θ r) 0 = ⊤ := by
    unfold Exist.StagedLaw.instrTime; rw [hspec]
  rw [Theorem14.GW2aCont.physSet_eq]
  intro z hz
  refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hlen, ?_⟩))
  unfold Theorem14.GW2aCont.pieceTips
  have hne : (ExplState.run κ b J (boundaryWalkSpec b J θ r) D (0 + 1)).2.2.2.1 0 ≠ none := by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    exact Option.some_ne_none _
  rw [ite_eq_right hne]
  unfold Theorem14.GW2aMulti.stoppedDriver Theorem14.GW2aMulti.pieceStop
  rw [hi, top_inf_eq]
  show z ∈ (Chart.id.recenter 0).tipSet _ _
  rw [Theorem14.CounterflowRange.tipSet_stopped_eq (Theorem14.CounterflowRange.continuous_recenter_id_inv 0) hη hW h0]
  exact ⟨z, hz, by simp [Chart.recenter, Chart.id]⟩

end IGBlueprint.Lib.N17_1Fin
