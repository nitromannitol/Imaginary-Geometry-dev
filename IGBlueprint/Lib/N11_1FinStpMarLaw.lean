import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N42_1FinFine

/-! # Node 11.1, `Step`: the law of the restarted stage

* `reword_congr`: the driver up to `t` determines the restarted word.
* `stage_cast`: the restarted stage does not depend on the word.
* `stage_law`: given the stopped past, the restarted stage with its field has the coupled law of the
  restarted word. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpMar

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6RestartGen
open Sec5.Markov Sec7 LocalExt

/-- The driver up to `t` determines the restarted word. -/
theorem reword_congr {w : Word} {a b : Stage} (ha : Continuous a.W) (hb : Continuous b.W) (ha0 : a.W 0 = 0)
    (hb0 : b.W 0 = 0) (hat : a.toDrive.transports w) (hbt : b.toDrive.transports w) {t : ℝ≥0}
    (hta : (t : ℝ≥0∞) < a.life) (htb : (t : ℝ≥0∞) < b.life) (h : ∀ s ≤ t, a.W s = b.W s) :
    a.reword w t = b.reword w t := by
  have hd : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) t → a.W r.toNNReal = b.W r.toNNReal := fun {r} hr =>
    h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  unfold Stage.reword
  congr 2
  · funext i
    rw [N42_1Fin.left_img ha hat hta i, N42_1Fin.left_img hb hbt htb i, h t le_rfl]
    congr 3
    exact Lemma71B.rightImg_congr (hb.comp continuous_real_toNNReal).neg t.coe_nonneg
      (fun r hr => congrArg (fun x : ℝ => -x) (show a.W r.toNNReal = b.W r.toNNReal from hd hr)) _
  · funext i
    rw [N42_1Fin.right_img ha ha0 hat hta i, N42_1Fin.right_img hb hb0 hbt htb i, h t le_rfl]
    congr 2
    exact Lemma71B.rightImg_congr (hb.comp continuous_real_toNNReal) t.coe_nonneg (fun r hr => (show a.W r.toNNReal = b.W r.toNNReal from hd hr)) _

theorem frzPath_start (x y : ℝ) {T : ℝ≥0∞} (hT : T ≠ 0) (f : ℝ≥0 → ℝ) :
    StageLaw.frzPath x T f = StageLaw.frzPath y T f := by
  unfold StageLaw.frzPath
  congr 1
  funext t
  simp only [StageLaw.frzVal, hT, ite_false]

theorem mkV_cast (w v : Word) (hL : v.left.length = w.left.length) (hR : v.right.length = w.right.length)
    {T : ℝ≥0∞} (hT : T ≠ 0) (fL : Fin w.left.length → ℝ≥0 → ℝ) (fR : Fin w.right.length → ℝ≥0 → ℝ) :
    StageLaw.mkV v T (fun i => fL (Fin.cast hL i)) (fun j => fR (Fin.cast hR j)) = StageLaw.mkV w T fL fR := by
  funext s i
  cases s
  · by_cases hi : i < w.left.length
    · have hi' : i < v.left.length := by omega
      simp only [StageLaw.mkV, dite_eq_left hi, dite_eq_left hi']
      exact frzPath_start _ _ hT _
    · have hi' : ¬ i < v.left.length := by omega
      simp only [StageLaw.mkV, dite_eq_right hi, dite_eq_right hi']
  · by_cases hi : i < w.right.length
    · have hi' : i < v.right.length := by omega
      simp only [StageLaw.mkV, dite_eq_left hi, dite_eq_left hi']
      exact frzPath_start _ _ hT _
    · have hi' : ¬ i < v.right.length := by omega
      simp only [StageLaw.mkV, dite_eq_right hi, dite_eq_right hi']

/-- With a positive lifetime a stage does not depend on the word from which it is read. -/
theorem stage_cast {Ω : Type} (w v : Word) (hL : v.left.length = w.left.length)
    (hR : v.right.length = w.right.length) (W : ℝ≥0 → Ω → ℝ) (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ)
    (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) {ω : Ω} (hζ : ζ ω ≠ 0) :
    stageOfC v W (fun i => VL (Fin.cast hL i)) (fun j => VR (Fin.cast hR j)) ζ ω = stageOfC w W VL VR ζ ω := by
  have hD : StageLaw.driveOf v W (fun i => VL (Fin.cast hL i)) (fun j => VR (Fin.cast hR j)) ζ ω =
      StageLaw.driveOf w W VL VR ζ ω := by
    unfold StageLaw.driveOf StageLaw.mkDrive
    rw [mkV_cast w v hL hR hζ (fun i t => VL i t ω) (fun j t => VR j t ω)]
  unfold stageOfC
  rw [hD]

theorem decode_stageOfC {Ω : Type} [MeasurableSpace Ω] (w : Word) (W : ℝ≥0 → Ω → ℝ) (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ)
    (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) :
    decode (code (stageOfC w W VL VR ζ ω)) = stageOfC w W VL VR ζ ω :=
  decode_code ⟨StageLaw.continuous_driveOf ω, StageLaw.continuous_creg _, fun _ _ => rfl⟩

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **The law of the restarted stage given the stopped past.** -/
theorem stage_law (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0))
    (K : Ω → DrivingHist w.left.length w.right.length) (hKm : Measurable[hT.measurableSpace] K)
    (hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) :
    ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞) < ζ ω₀ → (condExpKernel P hT.measurableSpace ω₀).map
        (fun ω => (pvStage w W VL VR ζ T ω, restartField κ (h ω, K ω))) =
      coupled κ ((stageOfC w W VL VR ζ ω₀).reword w (T ω₀)) := by
  set v : Ω → Word := fun ω => wordOf (rwData w (drivingState W VL VR (T ω) ω)) with hv
  have hvL : ∀ ω, (v ω).left.length = w.left.length := fun _ => List.length_ofFn
  have hvR : ∀ ω, (v ω).right.length = w.right.length := fun _ => List.length_ofFn
  have hxL : ∀ ω i, (v ω).xL i = VL (Fin.cast (hvL ω) i) (T ω) ω - W (T ω) ω := fun ω i =>
    congrArg Prod.fst (List.get_ofFn _ i)
  have hxR : ∀ ω j, (v ω).xR j = VR (Fin.cast (hvR ω) j) (T ω) ω - W (T ω) ω := fun ω j =>
    congrArg Prod.fst (List.get_ofFn _ j)
  have hρL : ∀ ω i, (v ω).ρL i = w.ρL (Fin.cast (hvL ω) i) := fun ω i => by
    show ((v ω).left.get i).2 = (w.left.get (Fin.cast (hvL ω) i)).2
    rw [show (v ω).left.get i = _ from List.get_ofFn _ i]
    rfl
  have hρR : ∀ ω j, (v ω).ρR j = w.ρR (Fin.cast (hvR ω) j) := fun ω j => by
    show ((v ω).right.get j).2 = (w.right.get (Fin.cast (hvR ω) j)).2
    rw [show (v ω).right.get j = _ from List.get_ofFn _ j]
    rfl
  have hpath := hC.1.2.2.2.2
  have hF : MeasurableSet[hT.measurableSpace] {ω : Ω | (T ω : ℝ≥0∞) < ζ ω} := measurableSet_lt_life hX hT
  filter_upwards [ae_isCoupledLaw_restart hκ hC hX T hT K hKm hK v hvL hvR hxL hxR hρL hρR,
    ae_good_stageOfC hκ hC,
    Sec7.Aux122Disint.ae_ae_condExpKernel (P := P) hT.measurableSpace_le hpath,
    Sec7.Aux122Disint.ae_ae_condExpKernel_mem (P := P) hT.measurableSpace_le hF] with ω₀ hc hg hcont hlive hlt
  have hrw : (stageOfC w W VL VR ζ ω₀).reword w (T ω₀) = v ω₀ := reword_eq_of_good hg hlt
  have hord : (v ω₀).ordered := hrw ▸ (N15_1M.ready_reword_of_path hg.2.1 hlt).1
  have hμ := hc hlt hord
  have e : coupled κ (v ω₀) = _ := N2_3.isCoupledLaw_unique hκ hord (Classical.epsilon_spec ⟨_, hμ⟩) hμ
  rw [hrw, e]
  refine Measure.map_congr ?_
  filter_upwards [hcont, hlive hlt] with ω hp hω
  refine Prod.ext ?_ rfl
  have hω' : (T ω : ℝ≥0∞) < ζ ω := hω
  have e1 : pvStage w W VL VR ζ T ω = stageOfC w (restartDrv W T)
      (fun i => restartMark (VL i) W T) (fun j => restartMark (VR j) W T) (restartLife ζ T) ω :=
    pvStage_eq_of T w hp.2.2.2.1 (fun i => hp.2.2.2.2.1 i) (fun j => hp.2.2.2.2.2.1 j)
  show pvStage w W VL VR ζ T ω = _
  rw [e1]
  exact (stage_cast w (v ω₀) (hvL ω₀) (hvR ω₀) (restartDrv W T) (fun i => restartMark (VL i) W T)
    (fun j => restartMark (VR j) W T) (restartLife ζ T) (tsub_pos_of_lt hω').ne').symm

end IGBlueprint.Lib.N11_1FinStpMar
