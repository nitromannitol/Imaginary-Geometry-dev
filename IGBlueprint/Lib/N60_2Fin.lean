import IGBlueprint.Lib.N60_2FinTurn
import IGBlueprint.Lib.N60_2FinSep
import IGBlueprint.Lib.N60_2FinLift
import IGBlueprint.Lib.N49_3FinRun
import IGBlueprint.Lib.N35_3DiskField

/-!
# Node 60.2: one full turn at fusion

The law of the disk field of an interior target is `N35_3.diskField35`. None of 47.2, 58.1, 60.1 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (DiskLaw Run ae_run norm_tip tip_zero)

/-- **The random path with its starting point**: as `N49_3Fin.runStep`, with one more fact of the radial law. -/
theorem pathStep : PathStep := by
  intro hD K w hK hw u hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hc := N35_3.circular35 K w hK.1 hw u hu
  have hl := hD K w hK.1 hw u hu hc
  have hs := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K u) hK0).2 _ hc.1.1).1
  have hv := (jointDisk_spec (b := 0) hK0).2 (w.diskConstant K u) _ hc.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hc.1
  have h1 : ∀ᵐ r ∂radial K 0 (w.circular K u), Run (w.circular K u) r ∧ r.W 0 = 2 * u.arg := by
    filter_upwards [ae_run hK hw hu, N35_2Fin.ae_good (μ := 0) hK0 hε hcl] with r h1 h2
    refine ⟨h1, (congrArg CircleWord.w h2.2).trans ?_⟩
    show 2 * (u - ((0 : ℝ) : ℂ)).arg = _
    rw [Complex.ofReal_zero, sub_zero]
  set F : DiskField → Radial := fun h => IGBlueprint.jointDisk K 0 ((w.diskConstant K u, w.circular K u), h) with hF
  have h2 : (w.field K).map (fun g => F (diskTargetField K u g)) = radial K 0 (w.circular K u) := by
    have e1 := hs.1
    rw [zero_div] at e1
    have e2 : (w.field K).map (diskTargetField K u) = (diskK K 0 (w.diskConstant K u) (w.circular K u)).map Prod.snd :=
      hl.2.trans hs.2.symm
    rw [← e1, ← Measure.map_congr hv.2]
    show Measure.map (F ∘ diskTargetField K u) _ = Measure.map (F ∘ Prod.snd) _
    rw [← AEMeasurable.map_map_of_aemeasurable hv.1.aemeasurable hl.1, e2, Measure.map_map hv.1 measurable_snd]
  rw [← h2] at h1
  exact ae_of_ae_map (hv.1.comp_aemeasurable hl.1) h1

/-- **60.2 from the steps.** -/
theorem statement_of (sT : TurnStep) (sS : SepStep) (sL : LiftStep) (sP : PathStep) : DiskLaw → Statement := by
  intro hD K w u hK hw hu
  filter_upwards [sP hD K w hK hw u hu] with g ⟨hR, h0⟩
  set d := fusedAt K w g u with hd
  obtain ⟨hT, hpre, hend⟩ := sS (w.circular K u) (Fusion.r d) hR
  have hT' : (0 : ℝ) < Fusion.time d := hT
  have hA : N23_1Fin.AllGen (Fusion.r d).W := hR.gen
  have hn : ∀ t, ‖(Fusion.r d).tip t‖ ≤ 1 := norm_tip hA
  have hne : ∀ t, (Fusion.r d).tip t ≠ 0 := fun t e => by
    have h1 : (radialDomain (Fusion.r d).W t).Nonempty :=
      ⟨_, (hA.gen0 t).2.2.1.mapsTo (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)⟩
    rw [(hA.gen0 t).2.2.2.2.2] at h1
    exact (connectedComponentIn_nonempty_iff.1 h1).2 ⟨t, ⟨zero_le, le_rfl⟩, e⟩
  -- the trace on the unit clock
  have himg : ∀ v ∈ Icc (0 : ℝ) 1, (fun t : ℝ => (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) '' Icc 0 v =
      (Fusion.r d).tip '' Icc 0 (Fusion.time d * v.toNNReal) := fun v hv => by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, ⟨zero_le, ?_⟩, rfl⟩
      rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
      exact mul_le_mul_of_nonneg_left hx.2 hT'.le
    · rintro _ ⟨s, hs, rfl⟩
      have h2 := NNReal.coe_le_coe.2 hs.2
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hv.1] at h2
      refine ⟨s / Fusion.time d, ⟨by positivity, by rw [div_le_iff₀ hT', mul_comm]; exact h2⟩, ?_⟩
      show (Fusion.r d).tip ((Fusion.time d : ℝ) * (s / Fusion.time d)).toNNReal = _
      rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]
  refine sL d hu hR.whole ((tip_zero hA).trans (congrArg cis h0)) hn hne fun θ hθ hθ' =>
    sT _ θ hθ hθ' (fun t _ => hn _) (fun v hv => ?_) ?_
  · rw [himg v ⟨hv.1, hv.2.le⟩]
    refine hpre _ ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
    exact mul_lt_of_lt_one_right hT' hv.2
  · rw [himg 1 ⟨zero_le_one, le_rfl⟩, Real.toNNReal_one, mul_one]; exact hend

/-- **60.2, one full turn at fusion.** The law of the disk field is `N35_3.diskField35`. -/
theorem n60_2 : Statement :=
  statement_of turnStep sepStep liftStep pathStep fun K w hK hw u hu ha => N35_3.diskField35 K w hK hw u hu ha

end IGBlueprint.Lib.N60_2Fin
