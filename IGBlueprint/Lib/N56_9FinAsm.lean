import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N43_4FinTrn
import IGBlueprint.Lib.N48_1FinReal
import IGBlueprint.Lib.N9_5FinCpl
import IGBlueprint.Lib.N18_1FinCou

/-!
# Node 56.9: the assembly

`main_of_steps`: the author's statement of 56.9 from the four steps and the inputs 51.3, 67.1 and the part of 66.3 which is used.
One colour of the interior code gives the rays from the seeds `-1/z i` in the outward field, these give the field (`StemStep`), and the
filling and the branches are functions of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec7.StripSysField (returnField measurable_returnField)

variable {K : ℝ} {w : Word}

theorem flowing_dual (hK : 4 < K) : flowing (dual K) := by
  have h : (0 : ℝ) < K := by linarith
  exact ⟨div_pos (by norm_num) h, by unfold dual; rw [div_lt_iff₀ h]; linarith⟩

theorem branching_of (hK : 4 < K) (hw : w.stoppedProfile K) : w.branching K :=
  ⟨hw.1, fun e r hr => (hw.2 e r hr).2.trans (by unfold avoid; linarith)⟩

theorem twoEnded_of (hw : w.stoppedProfile K) : w.twoEnded K := ⟨hw.1, fun e r hr => (hw.2 e r hr).2⟩

theorem meas_out (k : ℝ) : Measurable (centeredOut k) := by
  have e : centeredOut k = fun g => exchangeField k (-g) := funext (N48_1Fin.out_exch k)
  rw [e]
  exact (N43_3Fin.meas_exch k).comp N18_1Fin.meas_neg

/-- The outward field has the law of the outward steps. -/
theorem out_law (K : ℝ) (w : Word) : (w.field K).map (centeredOut (dual K)) = (w.outerSteps K).law := by
  have h := N47_2Fin.out_gff K w
  rw [N47_2Fin.outS_eq] at h
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  exact N47_2Fin.law_of_gff (N47_2Fin.outerSteps_valid K w) h

theorem inv_dense {z : ℕ → ℂ} (hz : denseList hWin z) : denseList hWin fun i => -(z i)⁻¹ := by
  refine N43_4Fin.dense_image (f := fun z => -z⁻¹) (fun z hz => N7_1F.J_mem hz) (fun z hz => ?_) (fun z hz => ?_) hz
  · show -(-z⁻¹)⁻¹ = z
    rw [inv_neg, inv_inv, neg_neg]
  · exact (continuousAt_inv₀ (N7_1F.ne_zero_of_mem hz)).neg.continuousWithinAt

/-- **The interior codes determine the field.** -/
theorem code_field (hS : StemStep) (hK : 4 < K) {z : SeedList} (hz : denseList hWin z)
    {C : HField → ℕ → Side → Curve} (hC : AEMeasurable C (w.field K)) (s : Side)
    (he : ∀ᵐ g ∂w.field K, ∀ i, C g i s = ((outwardArrival K w (z i) (s.θ + π) g).stem).map exchange) :
    Recovers (w.field K) C id := by
  obtain ⟨-, f, hf, hfe⟩ := hS (dual K) s.θ (w.outerSteps K) _ (flowing_dual hK) (N47_2Fin.outerSteps_valid K w) (inv_dense hz)
  rw [← out_law] at hfe
  have h1 := ae_of_ae_map (meas_out (dual K)).aemeasurable hfe
  have hr := measurable_returnField (π * chi (dual K)) (chi (dual K))
  refine ⟨hC, fun c => returnField (π * chi (dual K)) (chi (dual K)) (f fun i => (c i s).map exchange), ?_, ?_⟩
  · refine hr.comp (hf.comp (measurable_pi_iff.2 fun i => ?_))
    exact N12_1Fin.measurable_exch.comp ((measurable_pi_apply s).comp (measurable_pi_apply i))
  · filter_upwards [h1, he] with g h2 h3
    have e : (fun i => (C g i s).map exchange) =
        fun i => halfPath (dual K) s.θ (w.outerSteps K) (-(z i)⁻¹) (centeredOut (dual K) g) := funext fun i => by
      rw [h3 i, N9_5Fin.exch_exch]
      show halfPath (dual K) (s.θ + π - π) _ _ _ = _
      rw [add_sub_cancel_right]
      rfl
    rw [e, h2]
    exact N47_2Fin.ret_out _ g

/-- A function of the field is a function of a code which gives the field. -/
theorem rec_then {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Y} {C : Y → X}
    (h : Recovers P C id) {T : Y → Z} (hT : AEMeasurable T P) : Recovers P C T := by
  obtain ⟨h1, f, hf, hfe⟩ := h
  refine ⟨h1, hT.mk T ∘ f, hT.measurable_mk.comp hf, ?_⟩
  filter_upwards [hfe, hT.ae_eq_mk] with y h2 h3
  show hT.mk T (f (C y)) = T y
  rw [h2, h3]; rfl

/-- **56.9 from the steps.** -/
theorem main_of_steps (hS : StemStep) (hC : CodeStep) (hA : ArmStep) (hT : TargetStep)
    (h51 : Open51_3) (h66 : Used66_3) (h67 : Open67_1) : Main56_9 := by
  intro K w z hK hw hz
  have hK4 := hK.1
  have hb := branching_of hK4 hw
  have hu : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have hlift := fun i => (h66 K w (z i) hK hb (hu i)).1
  have hproper : ∀ i, ∀ᵐ g ∂w.field K, properShape K w (z i) g (geometricBanks K w (z i) g) :=
    fun i => (hlift i).2.2.mono fun g h => h.1
  have hstop : ∀ i, ∀ᵐ g ∂w.field K, stoppingLaw K w (z i) g :=
    fun i => (h67 K w (z i) hK hw (hu i)).2.2.mono fun g h => h.1
  have hmS : AEMeasurable (stoppedCode K w z) (w.field K) :=
    aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun s =>
      hA K w (z i) (hu i) (hlift i).1 (hproper i) (hstop i) s
  have hfr : IsClosed (frontier half) := isClosed_frontier
  have hcut : Measurable fun (c : ℕ → Side → Curve) i s => (c i s).through (frontier half) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun s =>
      (N37_3.measurable_through hfr).comp ((measurable_pi_apply s).comp (measurable_pi_apply i))
  have hmI : AEMeasurable (interiorCode K w z) (w.field K) := hcut.comp_aemeasurable hmS
  have hI : Recovers (w.field K) (interiorCode K w z) id := by
    refine code_field hS hK4 hz.1 hmI .left ?_
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [hproper i, hstop i, (h66 K w (z i) hK hb (hu i)).2] with g h1 h2 h3
    show (stoppedArm K w (z i) g .left).through (frontier half) = _
    rw [hC K w (z i) g (hu i) h1 h2 .left, h3 .left]
  have hG : Measurable (treeFill K w) := (h51 K w hK (twoEnded_of hw)).1.1.1.1
  refine ⟨rec_then hI hG.aemeasurable, ?_, fun v hv => rec_then hI (hG.aemeasurable.prodMk (hT K w v (by linarith) hw.1.1 hv fun u hu => (h66 K w u hK hb hu).1))⟩
  obtain ⟨-, f, hf, hfe⟩ := rec_then hI hG.aemeasurable
  exact ⟨hmS, _, hf.comp hcut, hfe⟩

end IGBlueprint.Lib.N56_9Fin
