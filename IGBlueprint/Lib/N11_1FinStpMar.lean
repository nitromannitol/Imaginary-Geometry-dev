import IGBlueprint.Lib.N11_1FinStpDefs
import IGBlueprint.Lib.N11_1FinStpMarCond
import IGBlueprint.Lib.N11_1FinStpMarHit
import IGBlueprint.Lib.N11_1FinStpMarLaw
import IGBlueprint.Lib.N4_6RestartFamily

/-! # Node 11.1, `Step`: the Markov property at the first visit of a closed set

`markov : Markov`. The space is the canonical coupling space. The record is read from the stopped driving
history, so it is measurable for the stopped past; it determines the restarted word (`reword_congr`), and so
the conditional law given the past is also the conditional law given the record (`cond_of_record`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinStpMar

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6LandingStop
open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs
open Sec5.Markov Sec7 LocalExt

section Coupled

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

variable [StandardBorelSpace Ω]

theorem ae_nice_stageOfC (hκ : ordinary κ) (hw : w.ready)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∀ᵐ ω ∂P, Nice κ w (stageOfC w W VL VR ζ ω) := by
  have hXm := measurable_stageOfC hC
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hκ.1 hC.1
  have hgen := ae_stageOfC_gen hκ.1 hw.1 hC
  have hR : Runs κ w P (stageOfC w W VL VR ζ) := by
    refine ⟨hXm, ⟨_, B, hEv⟩, ?_⟩
    filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, generated_of_mem h2⟩
  have hinj : ∀ᵐ ω ∂P, InjOn (stageOfC w W VL VR ζ ω).η
      {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (stageOfC w W VL VR ζ ω).life} := by
    rcases lt_or_eq_of_le hκ.2 with hlt | heq
    · exact N2_8.ae_inj_of_runs (e := ⟨Ω, mΩ, P⟩) hκ.1 hlt hw.1 hR
    · subst heq
      exact N2_8Four.injAtFour w ⟨Ω, mΩ, P⟩ _ hR
  filter_upwards [hgen, hfrz, ae_good_stageOfC hκ.1 hC, hinj, hEv.2.2.2.2.2] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, N2_8Transfer.simpleStage_of_mem
    (N2_8Transfer.mem_G8 h2 (generated_of_mem h1) h5.1 h4), _, h3.2.1⟩

/-- **The stop at the first visit of a closed set.** -/
theorem exists_stopped [Nonempty Ω] (hκ : 0 < κ) (hw : w.ready)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {F : Set ℂ} (hF : IsClosed F) (N : ℕ) :
    ∃ T g A, Stopped P κ w (fun ω => (stageOfC w W VL VR ζ ω, h ω)) F N T g A := by
  set X : Ω → Stage := stageOfC w W VL VR ζ with hXdef
  set T : Ω → ℝ≥0 := fun ω => visit F N (X ω) with hTdef
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) :=
    isStoppingTime_visit hκ hw.1 hC hX F N
  have hTN (ω : Ω) : T ω ≤ N := visit_le F N (X ω)
  have hTm : Measurable T := measurable_of_Iic fun t => by
    have e : T ⁻¹' Iic t = {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
      ext ω; exact (WithTop.coe_le_coe (a := t) (b := T ω)).symm
    rw [e]
    exact (drivingFiltration P hX).le t _ (hT t)
  obtain ⟨K, hKm, hK, -⟩ := restart_at hκ hC hX T hT
  have hlive : MeasurableSet[hT.measurableSpace] {ω : Ω | (T ω : ℝ≥0∞) < ζ ω} := measurableSet_lt_life hX hT
  set g : Ω → ℝ≥0 × (ℕ → ℝ) := fun ω =>
    if (T ω : ℝ≥0∞) < ζ ω then (histTime (K ω), fun n => histDrv (K ω) (tq n)) else ((N : ℝ≥0) + 1, 0) with hgdef
  have hgm : Measurable[hT.measurableSpace] g := by
    refine Measurable.ite hlive ?_ measurable_const
    have hq : Measurable fun y : DrivingHist w.left.length w.right.length =>
        (histTime y, fun n => histDrv y (tq n)) :=
      measurable_histTime.prodMk (measurable_pi_iff.2 fun n => measurable_histDrv_apply (tq n))
    exact hq.comp hKm
  set C : Set (ℝ≥0 × (ℕ → ℝ)) := {p | p.1 ≤ N} with hCdef
  have hCm : MeasurableSet C := measurable_fst measurableSet_Iic
  set Z : Ω → Stage × HField := fun ω => (pvStage w W VL VR ζ T ω, restartField κ (h ω, K ω)) with hZ
  have hZm : Measurable Z := (measurable_pvStage hX T hT).prodMk
    ((measurable_restartField κ).comp (hC.2.1.prodMk (hKm.mono hT.measurableSpace_le le_rfl)))
  -- the pathwise statements
  have hgood := ae_good_stageOfC hκ hC
  have hgen := ae_stageOfC_gen hκ hw.1 hC
  have htr := N2_1.ae_reciprocal_transports (StageLaw.evolves_driveOf hκ hC.1).1
  have hpv := ae_pvStage_gen hκ hC hX T hT K hKm hK
  have hlaw := stage_law hκ hC hX T hT K hKm hK
  have hread : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω → g ω = (T ω, fun n => (X ω).W (min (tq n) (T ω))) := by
    filter_upwards [hK, hC.1.2.2.2.2, hgood] with ω h1 h2 h3 hlt
    simp only [hgdef]
    rw [ite_eq_left hlt, h1 hlt, histTime_stoppedHistory (completedState W VL VR ζ) T ω]
    refine Prod.ext rfl (funext fun n => ?_)
    show histDrv _ (tq n) = _
    rw [histDrv_stoppedHistory h2.2.2.2.1 h2.1 hlt]
    exact (h3.2.2 _ ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hlt)).1.symm
  have hall : ∀ᵐ ω ∂P, StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω) (fun i t => VL i t ω)
        (fun j t => VR j t ω) ∧ X ω ∈ Gen ∧ (X ω).toDrive.transports w ∧
      ((T ω : ℝ≥0∞) < ζ ω → pvStage w W VL VR ζ T ω ∈ Gen) ∧
      ((T ω : ℝ≥0∞) < ζ ω → g ω = (T ω, fun n => (X ω).W (min (tq n) (T ω)))) ∧
      ((T ω : ℝ≥0∞) < ζ ω → Z ω = (pvStage w W VL VR ζ T ω, (X ω).active κ (h ω) (T ω))) ∧
      IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) ∧
      ((T ω : ℝ≥0∞) < ζ ω → (condExpKernel P hT.measurableSpace ω).map Z =
        coupled κ ((X ω).reword w (T ω))) := by
    filter_upwards [hgood, hgen, htr, hpv, hread, hK, hC.1.2.2.2.2, hlaw] with ω h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, h2, h3.2, h4, h5, fun hlt => ?_, h7, h8⟩
    refine Prod.ext rfl ?_
    show restartField κ (h ω, K ω) = _
    rw [h6 hlt]
    exact N4_6Active.restartField_eq_active (T := T) (h ω) h7 h1 hlt
  set A : Set Ω := {ω | StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω) (fun i t => VL i t ω)
        (fun j t => VR j t ω) ∧ X ω ∈ Gen ∧ (X ω).toDrive.transports w ∧
      ((T ω : ℝ≥0∞) < ζ ω → pvStage w W VL VR ζ T ω ∈ Gen) ∧
      ((T ω : ℝ≥0∞) < ζ ω → g ω = (T ω, fun n => (X ω).W (min (tq n) (T ω)))) ∧
      ((T ω : ℝ≥0∞) < ζ ω → Z ω = (pvStage w W VL VR ζ T ω, (X ω).active κ (h ω) (T ω))) ∧
      IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) ∧
      ((T ω : ℝ≥0∞) < ζ ω → (condExpKernel P hT.measurableSpace ω).map Z =
        coupled κ ((X ω).reword w (T ω)))} with hAdef
  have hA : ∀ᵐ ω ∂P, ω ∈ A := hall
  have hmem {ω : Ω} (hω : g ω ∈ C) : (T ω : ℝ≥0∞) < ζ ω := by
    by_contra hn
    simp only [hgdef] at hω
    rw [ite_eq_right hn] at hω
    have : (N : ℝ≥0) + 1 ≤ N := hω
    exact absurd this (not_le.2 (lt_add_one _))
  -- the record determines the law
  have hdet : ∀ x ∈ A, ∀ y ∈ A, g x ∈ C → g x = g y →
      (condExpKernel P hT.measurableSpace x).map Z = (condExpKernel P hT.measurableSpace y).map Z := by
    rintro x ⟨-, x2, x3, -, x5, -, -, x8⟩ y ⟨-, y2, y3, -, y5, -, -, y8⟩ hx hxy
    have hx' := hmem hx
    have hy' := hmem (hxy ▸ hx)
    rw [x5 hx', y5 hy'] at hxy
    have hTT : T x = T y := congrArg Prod.fst hxy
    have hWW : ∀ n, (X x).W (min (tq n) (T x)) = (X y).W (min (tq n) (T x)) := fun n => by
      have h1 := congrFun (congrArg Prod.snd hxy) n
      have h2 : (X x).W (min (tq n) (T x)) = (X y).W (min (tq n) (T y)) := h1
      rw [h2, hTT]
    have hs : ∀ s ≤ T x, (X x).W s = (X y).W s := fun s hs => by
      have h1 := congrFun (eq_of_dense (x2.1.1.1.comp (continuous_id.min continuous_const))
        (y2.1.1.1.comp (continuous_id.min continuous_const)) hWW) s
      simpa [min_eq_left hs] using h1
    rw [x8 hx', y8 hy', ← hTT]
    rw [reword_congr x2.1.1.1 y2.1.1.1 x2.1.2.1 y2.1.2.1 x3 y3 hx' (hTT ▸ hy') hs]
  -- the law of the code, on a standard space
  let _ : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  let _ : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let _ : StandardBorelSpace (StageCode × HField) := StandardBorelSpace.prod
  have hen : Measurable (Prod.map code id : Stage × HField → StageCode × HField) :=
    measurable_code.prodMap measurable_id
  have hde : Measurable (Prod.map decode id : StageCode × HField → Stage × HField) :=
    measurable_decode.prodMap measurable_id
  have hZZ : (Prod.map decode id) ∘ ((Prod.map code id) ∘ Z) = Z := funext fun ω =>
    Prod.ext (decode_stageOfC w _ _ _ _ ω) rfl
  have hcond := cond_of_record (P := P) hT.measurableSpace_le hgm hCm hA (hen.comp hZm)
    fun x hx y hy hxC hxy => by
      rw [← Measure.map_map hen hZm, ← Measure.map_map hen hZm, hdet x hx y hy hxC hxy]
  refine ⟨T, g, A, hTm, hTN, hgm.mono hT.measurableSpace_le le_rfl, hA, ?_, fun ω hω => hω.2.2.2.2.1, ?_⟩
  · intro ω _ τ _ hτN hτ hit hbef
    exact visit_eq hF (StageLaw.continuous_creg _) hτ hit hbef hτN
  · filter_upwards [hcond, hA] with ω₀ h1 h2 hlt
    have hC₀ : g ω₀ ∈ C := by
      rw [h2.2.2.2.2.1 hlt]
      exact hTN ω₀
    refine ⟨Z, hZm, ?_, fun ω hω hltω => ?_⟩
    · have h3 := congrArg (Measure.map (Prod.map decode id)) (h1 hC₀)
      rw [Measure.map_map hde (hen.comp hZm), Measure.map_map hde (hen.comp hZm), hZZ] at h3
      rw [h3]
      exact h2.2.2.2.2.2.2.2 hlt
    · refine ⟨⟨hω.2.2.2.1 hltω, rfl, fun s _ => ?_⟩, congrArg Prod.snd (hω.2.2.2.2.2.1 hltω)⟩
      exact congrFun (N4_6RestartActual.pvStage_driver_eq (T := T) hω.2.2.2.2.2.2.1 hω.1 hltω) s

end Coupled

open InteractingSLE.Exist InteractingSLE.Exist.Param12 InteractingSLE.Sec2.Assembly in
/-- **(D)** The Markov property of the coupling at the first visit of a closed set. -/
theorem markov : Markov := by
  intro k w hk hw F hF
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk.1 hw.1
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have hπp : IsProbabilityMeasure π := by unfold π; infer_instance
  have hC := isOptionalHullCoupling_canon (π := π) hk.1 hπ
  have hPp : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  have hSB := standardBorel_lift w.left.length w.right.length
  have hne : Nonempty (ULift.{0} (XCode w.left.length w.right.length) ×
      LQGMetric.DistOn upperHalfPlaneOpens) := nonempty_of_isProbabilityMeasure (liftμ.{0} π)
  have hX := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hμ := isCoupledLaw_of_coupling hk.1 hw.1 hC
  refine ⟨_, _, hSB, liftμ.{0} π, hPp, hne, _, (measurable_stageOfC hC).prodMk hC.2.1,
    N2_3.isCoupledLaw_unique hk.1 hw.1 hμ (Classical.epsilon_spec ⟨_, hμ⟩),
    ae_nice_stageOfC hk hw hC, fun N _ => exists_stopped hk.1 hw hC hX hF N⟩

end IGBlueprint.Lib.N11_1FinStpMar
