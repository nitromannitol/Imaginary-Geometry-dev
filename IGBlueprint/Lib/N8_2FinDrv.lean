import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N61_1R
import IGBlueprint.Lib.N15_3Restart
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N5_2Ready

/-!
# Node 8.2: the driver of a legal word and its Markov property

`drv K w` is the law of the driver of the stage of `w`. For a legal word the future driver at a
fixed time, given the past, has law `drv` of the restarted word (`markov_drv`), and that law is a
measurable kernel of the state (`Qk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

/-- Driving paths. -/
abbrev Pth := ℝ≥0 → ℝ

theorem measurable_drvOf : Measurable fun a : Stage => a.W :=
  measurable_pi_iff.2 fun t => stW t

/-- The law of the driver. -/
def drv (K : ℝ) (w : Word) : Measure Pth := (stageLaw K w).map fun a => a.W

/-- The path after time `t`, recentred. -/
def shf (t : ℝ≥0) (x : Pth) : Pth := fun s => x (t + s) - x t

theorem measurable_shf (t : ℝ≥0) : Measurable (shf t) :=
  measurable_pi_iff.2 fun s => (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The driver read off a history. -/
def RW (w : Word) (x : HistorySpace w.left.length w.right.length) : Pth := (Ψ w x).W

theorem measurable_dW : Measurable fun d : Drive => d.W := by
  have hD : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  exact measurable_fst.comp hD

theorem measurable_RW (w : Word) : Measurable (RW w) := measurable_dW.comp (measurable_Ψ w)

/-- The kernel of future drivers. -/
def Qk (K : ℝ) (w : Word) (s : St w.left.length w.right.length) : Measure Pth :=
  (histLaw K w.ρL w.ρR s).map (RW w)

theorem measurable_Qk {K : ℝ} (hK : 0 < K) (w : Word) : Measurable (Qk K w) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun s => Qk K w s A) = fun s => histLaw K w.ρL w.ρR s (RW w ⁻¹' A) := by
    funext s
    exact Measure.map_apply (measurable_RW w) hA
  rw [e]
  exact measurable_histLaw_apply hK (measurable_RW w hA)

theorem Qk_univ_le (K : ℝ) (w : Word) (s : St w.left.length w.right.length) :
    Qk K w s univ ≤ 1 := by
  rw [Qk, Measure.map_apply (measurable_RW w) MeasurableSet.univ, preimage_univ]
  exact histLaw_univ_le s

theorem Qk_eq {K : ℝ} (hK : 0 < K) {w : Word} {s : St w.left.length w.right.length}
    (hs : s ∈ GoodStart) (hl : (wd w s).legal) : Qk K w s = drv K (wd w s) := by
  have hw' := ordered_wd hs
  have hSt : IsStageLaw K (wd w s) (stageLaw K (wd w s)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw')
  obtain ⟨e, X, hrun, -, hlaw⟩ := hSt
  have hlife := N6_3.life_eq_top_of_legal hl hrun
  obtain ⟨hXm, ⟨F, B, hEv⟩, -⟩ := hrun
  haveI := hEv.1
  have hE' : InteractingSLE.IsIntegratedSLEEvolution K s.1 s.2 w.ρL w.ρR e.law F
      (fun t ω => (X ω).toDrive.W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (Drive.life ∘ (Stage.toDrive ∘ X)) :=
    evol_reindex (length_left_wd (s := s)).symm (length_right_wd (s := s)).symm
      (fun i => by rw [xL_wd]; rfl) (fun j => by rw [xR_wd]; rfl)
      (fun i => by rw [ρL_wd]; rfl) (fun j => by rw [ρR_wd]; rfl)
      (fun i => by rfl) (fun j => by rfl) hEv.2
  have hk := ae_killed_eq_of hK hE'
  have hm : Measurable (kh w (Stage.toDrive ∘ X)) :=
    measurable_killedHistory
      (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE')
  have hH := histLaw_eq_map hK hs hE'
  rw [Qk, ← hH, drv, ← hlaw, Measure.map_map measurable_drvOf hXm]
  refine (Measure.map_map (measurable_RW w) hm).trans (Measure.map_congr ?_)
  filter_upwards [hk, hlife] with ω h hl
  refine h.1.symm.trans (funext fun t => ?_)
  show (if (t : ℝ≥0∞) < (X ω).life then (X ω).W t else 0) = (X ω).W t
  rw [if_pos (by rw [hl]; exact ENNReal.coe_lt_top)]

theorem isStageLaw_stageLaw {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    IsStageLaw K w (stageLaw K w) :=
  Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)

theorem measurable_stSt (w : Word) (t : ℝ≥0) : Measurable (stSt w t) :=
  (measurable_pi_iff.2 fun (i : Fin w.left.length) => (stV .left i.val t).sub (stW t)).prodMk
    (measurable_pi_iff.2 fun (j : Fin w.right.length) => (stV .right j.val t).sub (stW t))

/-- At a fixed positive time the marks are ordered and separated. -/
theorem ae_state {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, stSt w t a ∈ GoodStart := by
  obtain ⟨e, X, hrun, -, hlaw⟩ := isStageLaw_stageLaw hK hw.1
  have hlife := N6_3.life_eq_top_of_legal hw hrun
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hrun
  rw [← hlaw]
  refine (ae_map_iff hXm.aemeasurable (measurable_stSt w t measurableSet_goodStart)).2 ?_
  filter_upwards [ae_startAt_good hEv.2 ht, hlife] with ω h hl
  exact h (by show (t : ℝ≥0∞) < (X ω).life; rw [hl]; exact ENNReal.coe_lt_top)

/-- **The Markov property of the driver.** -/
theorem markov_drv {K : ℝ} (hK : ordinary K) {w : Word} (hw : w.legal) {t : ℝ≥0} (ht : 0 < t)
    {B : Set Stage} (hB : PastMeasurable w t B) {S : Set Pth} (hS : MeasurableSet S) :
    stageLaw K w {a | a ∈ B ∧ shf t a.W ∈ S} =
      ∫⁻ a in B, Qk K w (stSt w t a) S ∂stageLaw K w := by
  have h := stage_markov_hist hK.1 hw.1 ht hB (measurable_RW w hS)
  have hp := N7_2Fin.ae_facts hK (N5_2.ready_of_legal hw)
  have hlt : ∀ a : Stage, a.life = ⊤ → (t : ℝ≥0∞) < a.life := fun a h => by
    rw [h]; exact ENNReal.coe_lt_top
  have e1 : stageLaw K w {a | a ∈ B ∧ shf t a.W ∈ S} = stageLaw K w
      {a | a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ stSh w t a ∈ RW w ⁻¹' S} := by
    refine measure_congr ?_
    filter_upwards [hp] with a ha
    have hl := ha.2.2.2.2.2 hw
    have e : RW w (stSh w t a) = shf t a.W := N15_3.psi_W hl ha.1.1 ha.1.2.1
    show (a ∈ B ∧ shf t a.W ∈ S) = (a ∈ B ∧ (t : ℝ≥0∞) < a.life ∧ RW w (stSh w t a) ∈ S)
    rw [e]
    simp [hlt a hl]
  have e2 : ({a | a ∈ B ∧ (t : ℝ≥0∞) < a.life} : Set Stage) =ᵐ[stageLaw K w] B := by
    filter_upwards [hp] with a ha
    have hl := ha.2.2.2.2.2 hw
    show (a ∈ B ∧ (t : ℝ≥0∞) < a.life) = (a ∈ B)
    simp [hlt a hl]
  rw [e1, h, Measure.restrict_congr_set e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_state hK.1 hw ht] with a ha
  rw [Qk, Measure.map_apply (measurable_RW w) hS]
  exact (histLaw_eq_stage hK.1 ha (measurable_RW w hS)).symm

end IGBlueprint.Lib.N8_2Fin
