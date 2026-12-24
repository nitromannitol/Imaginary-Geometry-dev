import IGBlueprint.Lib.N50_2FinIen
import IGBlueprint.Lib.N50_2FinImn
import IGBlueprint.Lib.N50_2FinCri
import IGBlueprint.Lib.N62_7FinMea

/-!
# Node 50.2, `InnStep`: the driver at the cut

`idr_cap`: the capacity of a random piece. `idr_drv`: the driver of the critical stage at this capacity. `wdr`, `edr`, `fdr`: the driver, the two depths and
the field of the common disk, read from the field with the exchanged colours. All are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N48_2Fin (Env Cut exists_good vp_data AA gG Fh PE edge_meas)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.StrongMarkov (GoodSt ContStage measurableSet_contStage)

section Drv
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Curve}

/-- **The capacity of a random piece.** -/
theorem idr_cap (hA : AEMeasurable A μ) (hc : ∀ᵐ ω ∂μ, Cut (A ω)) : AEMeasurable (fun ω => (A ω).halfCut.cap 1) μ := by
  obtain ⟨B, G, hB, hG, hcG, hae⟩ := exists_good hA hc
  have h1 := (N29_4Fin.measurable_cap hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid)
    (fun s _ => (N48_3Fin.meas_tl s).comp hB)).real_toNNReal
  refine h1.aemeasurable.congr ?_
  filter_upwards [hae] with ω h
  show Real.toNNReal (if ω ∈ G then _ else 0) = _
  rw [ite_eq_left h.1, Real.toNNReal_coe]
  show ((N48_2Fin.vp (B ω)).data 1).1 = _
  rw [vp_data, h.2]; rfl

theorem idr_crit {K : ℝ} (hK : 4 < K) : Measurable (criticalStage K) :=
  (Classical.epsilon_spec (N37_3Stage.exists_stageGraph (by linarith) (N42_4Fin.crit_legal hK).1) :
    Measurable (criticalStage K) ∧ (∀ᵐ a ∂coupled K (criticalPair K), criticalStage K a.2 = a.1)).1

/-- **The driver of a random stage at a random time.** -/
theorem idr_eval {S : Ω → Stage} (hS : AEMeasurable S μ) (hs : ∀ᵐ ω ∂μ, S ω ∈ GoodSt) {T : Ω → ℝ≥0} (hT : AEMeasurable T μ) :
    AEMeasurable (fun ω => (S ω).W (T ω)) μ := by
  let W : ℝ≥0 → Stage → ℝ := fun t a => if a ∈ ContStage then a.W t else 0
  have h1 : Measurable (uncurry W) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun a => ?_) fun t => ?_
    · by_cases h : a ∈ ContStage
      · simp only [W, h, ite_true]; exact h.1
      · simp only [W, h, ite_false]; exact continuous_const
    · exact Measurable.ite measurableSet_contStage (N1_1.measurable_stage_W t) measurable_const
  refine (h1.comp_aemeasurable (hT.prodMk hS)).congr ?_
  filter_upwards [hs] with ω h
  exact ite_eq_left h.2.2.1

theorem nmv_joint {T : Ω → HField} (hT : AEMeasurable T μ) {w : Ω → ℝ} (hw : AEMeasurable w μ) :
    AEMeasurable (fun ω => moveField hWin ((w ω : ℝ) : ℂ) 0 (T ω)) μ :=
  N62_7Fin.meas_moveF.comp_aemeasurable (hT.prodMk hw)

end Drv

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The driver at the cut. -/
def wdr (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℝ :=
  (criticalStage K (gG K b q L R i h)).W ((AA K G b q L R i m h).halfCut.cap 1)

/-- The two depths. -/
def edr (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) (s : Side) : ℝ :=
  (AA K G b q L R i m h).endImage s - wdr K G b q L R i m h

/-- The field of the common disk. -/
def fdr (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : HField :=
  nmv (wdr K G b q L R i m h) (Fh K G b q L R i m h)

variable (E : Env K G F q L R) (b i m : ℕ)
include E

theorem wdr_meas : AEMeasurable (wdr K G b q L R i m) (PE K b q L R i m) := by
  have h1 : ∀ᵐ h ∂PE K b q L R i m, criticalStage K (gG K b q L R i h) ∈ GoodSt :=
    (N48_2Fin.pe_ac b i m).ae_le (E.ae_gG b i ((stg_ae E.nar.1).mono fun g h => h.good))
  exact idr_eval ((idr_crit E.nar.1).comp_aemeasurable ((E.given_gG b i).2.1.mono_ac (N48_2Fin.pe_ac b i m))) h1
    (idr_cap (E.aa_meas b i m) (E.pe_cut b i m))

theorem edr_meas : AEMeasurable (edr K G b q L R i m) (PE K b q L R i m) :=
  aemeasurable_pi_iff.2 fun s => (edge_meas (E.aa_meas b i m) (E.pe_cut b i m) s).sub (wdr_meas E b i m)

variable {i m} in
theorem fdr_meas (hq : Mxd q i m) : AEMeasurable (fdr K G b q L R i m) (PE K b q L R i m) := by
  have h1 : AEMeasurable (Fh K G b q L R i m) (PE K b q L R i m) := (ir_law E hq b).2.1
  have h2 : AEMeasurable (fun h => -Fh K G b q L R i m h) (PE K b q L R i m) := N34_5FinDsk.meas_neg.comp_aemeasurable h1
  exact nmv_joint h2 (wdr_meas E b i m)

end IGBlueprint.Lib.N50_2Fin
