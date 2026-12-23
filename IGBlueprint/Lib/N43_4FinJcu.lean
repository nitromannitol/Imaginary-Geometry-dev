import IGBlueprint.Lib.N43_1FinCnd
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N43_2FinChd

/-!
# Node 43.4: a chord cut at a fixed time

`coupled_cut`: a property of the first part of a chord, up to a fixed time `T`, and of the field holds almost surely, if it holds for each
fixed first part and almost every active field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N43_1Fin
open Sec2.Assembly Exist.Param12 Sec7

/-- **A chord cut at a fixed time.** -/
theorem coupled_cut {k : ℝ} (hkf : flowing k) {u : Word} (hu : u.ready) {T : ℝ≥0} (hT : 0 < T) {E : Set (Curve × HField)}
    (hE : MeasurableSet E) {N : Stage → HField → Prop} (hN : ∀ᵐ p ∂coupled k u, N p.1 p.2)
    (hF : ∀ (a₀ b₀ : Stage) (B : ℝ≥0 → ℝ), Rst a₀ b₀ T →
      IsIntegratedSLEPath k u.xL u.xR u.ρL u.ρR a₀.W (fun i => a₀.toDrive.left u i) (fun j => a₀.toDrive.right u j) B a₀.life →
      (a₀.reword u T).ready → (∃ h₀, N a₀ h₀) → ∀ᵐ g ∂(a₀.reword u T).field k, ∀ (a b : Stage) (h : HField), Rst a b T → N a h →
        a.unzip T = a₀.unzip T → a.segment T = a₀.segment T →
        g = pullAdd hWin (a₀.unzip T) (fun z => -chi k * -N37_3.logTerm a₀.toDrive.realDriver T z) h → (a₀.segment T, h) ∈ E) :
    ∀ᵐ p ∂coupled k u, (T : ℝ≥0∞) < p.1.life → (p.1.segment T, p.2) ∈ E := by
  have hk : 0 < k := hkf.1
  have hko : ordinary k := ⟨hkf.1, hkf.2.le⟩
  obtain ⟨ν,hpc⟩ := exists_canonCond (ρL := u.ρL) (ρR := u.ρR) hk hu.1
  let ϖ : Measure (XCode u.left.length u.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure ϖ := by unfold ϖ; infer_instance
  let P := liftμ.{0} ϖ
  let Ω := ULift.{0} (XCode u.left.length u.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : StandardBorelSpace Ω := standardBorel_lift _ _
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin u.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin u.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A := stageOfC u W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hpc
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let c : Ω → Stage × HField := fun ω => (A ω, h ω)
  have hcm : Measurable c := (measurable_stageOfC hC).prodMk hC.2.1
  have hcl : P.map c = coupled k u := by
    have h1 := isCoupledLaw_of_coupling hk hu.1 hC
    exact N2_3.isCoupledLaw_unique hk hu.1 h1 (Classical.epsilon_spec ⟨_, h1⟩)
  -- the first part as a measurable function of the stage
  let S : Stage → Curve := fun a => StrongMarkov.dseg T (N6_3.kpath a)
  have hSm : Measurable S := (StrongMarkov.measurable_dseg_past u (le_refl T)).mono (N6_3.past_le u T) le_rfl
  have hlife : Measurable fun a : Stage => a.life := PathMeasurable.measurable_life
  have hE' : MeasurableSet {p : Stage × HField | (T : ℝ≥0∞) < p.1.life → (S p.1, p.2) ∈ E} :=
    (measurableSet_lt measurable_const (hlife.comp measurable_fst)).imp (((hSm.comp measurable_fst).prodMk measurable_snd) hE)
  have hGen := ae_stageOfC_gen hk hu.1 hC
  have hSe : ∀ᵐ ω ∂P, (T : ℝ≥0∞) < (A ω).life → S (A ω) = (A ω).segment T := by
    filter_upwards [hGen] with ω h1 h2
    exact N4_6PrefixRead.dseg_eq_before (generated_of_mem h1) h1.1.1.1 h1.1.2.1 hT h2
  suffices hs : ∀ᵐ ω ∂P, (T : ℝ≥0∞) < (A ω).life → (S (A ω), h ω) ∈ E by
    have h1 : ∀ᵐ p ∂coupled k u, (T : ℝ≥0∞) < p.1.life → (S p.1, p.2) ∈ E := by
      rw [← hcl]; exact (ae_map_iff hcm.aemeasurable hE').2 hs
    have h2 := N40_1Fin.ae_reg hkf hu
    rw [← N15_6.coupled_fst hk hu.1] at h2
    filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with p h3 ⟨h4, _⟩ h5
    have h6 := h3 h5
    rwa [show S p.1 = p.1.segment T from N4_6PrefixRead.dseg_eq_before h4.gen h4.fr.1 h4.zero hT h5] at h6
  have hinj : ∀ᵐ ω ∂P, InjOn (A ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (A ω).life} := by
    have h1 := N42_1Fin.ae_inj hkf hu
    rw [← N15_6.coupled_fst hk hu.1, ← hcl] at h1
    exact ae_of_ae_map hcm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h1)
  have hN' : ∀ᵐ ω ∂P, N (A ω) (h ω) := by
    rw [← hcl] at hN; exact ae_of_ae_map hcm.aemeasurable hN
  have hst : IsStoppingTime (drivingFiltration P hX) fun _ : Ω => (T : WithTop ℝ≥0) := isStoppingTime_const _ _
  obtain ⟨K, hKm, R, hR⟩ := restart_identified_with_history hk hu.1 hC hX (fun _ => T) hst
  have hGood := ae_good_stageOfC hk hC
  let D := pvStage u W VL VR ζ (fun _ => T)
  have hfac : ∀ᵐ ω ∂P, (T : ℝ≥0∞) < ζ ω → Rst (A ω) (D ω) T ∧ ω ∈ R.F ∧ R.u ω = (A ω).reword u T ∧
      (R.Y ω).2 = (A ω).active k (h ω) T ∧
      InteractingSLE.IsIntegratedSLEPath k u.xL u.xR u.ρL u.ρR (A ω).W (fun i => (A ω).toDrive.left u i)
        (fun j => (A ω).toDrive.right u j) (fun t => B t ω) (A ω).life ∧
      LocalExt.histChart (K ω) = N37_3.lchart (A ω).toDrive.realDriver T ∧ N4_6HistoryRead.histPrefix (K ω) = (A ω).segment T := by
    filter_upwards [hR, hGen, hGood, hinj, hC.1.2.2.2.2] with ω h1 h2 h3 h4 h5 ht
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1 hT ht
    have hR' : Rst (A ω) (D ω) T := ⟨generated_of_mem h2, a2, h2.1.1.1, a3, h2.1.2.1, a4, hT, ht, a5, a6,
      h4.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le⟩
    refine ⟨hR', a7, a8, by rw [a9], h3.2.1, ?_, ?_⟩
    · rw [a1]
      exact N4_6Active.histChart_eq_stage (k := k) (B := B) (T := fun _ => T) h5 h3 ht
    · rw [a1]
      exact N4_6HistoryRead.histPrefix_eq (κ := k) (B := B) (T := fun _ => T) (generated_of_mem h2) h5 h3 hT ht
  have : StandardBorelSpace (WithTop ℝ≥0) := (inferInstance : StandardBorelSpace ℝ≥0∞)
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := hst.measurableSpace) (hE'.compl.preimage hcm).nullMeasurableSet ?_
  have hlt := measurableSet_lt_life (P := P) hX (T := fun _ => T) hst
  filter_upwards [hfac, CondKernelAe.ae_ae_condExpKernel (m := hst.measurableSpace) hfac,
    ae_ae_eq (P := P) hKm R.le, CondKernelAe.ae_ae_mem_iff hlt (R.le _ hlt), R.law,
    CondKernelAe.ae_ae_condExpKernel (m := hst.measurableSpace) hN', CondKernelAe.ae_ae_condExpKernel (m := hst.measurableSpace) hSe, hN']
    with ω₀ g1 g2 g3 g4 g5 g6 g7 g8
  by_cases hl₀ : (T : ℝ≥0∞) < ζ ω₀
  swap
  · filter_upwards [g4] with ω h1 h2
    exact absurd (h1.1 h2) hl₀
  obtain ⟨b1, b2, b3, -, b5, b6, b7⟩ := g1 hl₀
  have hr := N15_1M.ready_reword_of_path b5 b1.lt
  have h1 := hF _ _ _ b1 b5 hr ⟨_, g8⟩
  have h2 := g5 b2 (b3 ▸ hr.1)
  rw [b3] at h2
  have h3 : (paired k ((A ω₀).reword u T)).map Prod.snd = ((A ω₀).reword u T).field k := N4_1.paired_snd' hk hr.1
  rw [← h3, ← h2] at h1
  filter_upwards [g2, g3, ae_of_ae_map R.mY.aemeasurable (ae_of_ae_map measurable_snd.aemeasurable h1), g6, g7] with ω e1 e2 e3 e4 e5 e6
  obtain ⟨a1, -, -, a4, -, a6, a7⟩ := e1 e6
  have e7 : N37_3.lchart (A ω).toDrive.realDriver T = N37_3.lchart (A ω₀).toDrive.realDriver T := by rw [← a6, ← b6, e2]
  have e8 : (A ω).segment T = (A ω₀).segment T := by rw [← a7, ← b7, e2]
  obtain ⟨f1, f2⟩ := active_of_chart e7 k (h ω)
  rw [e5 e6, e8]
  exact e3 (A ω) (D ω) (h ω) a1 e4 f1 e8 (a4.trans f2)

end IGBlueprint.Lib.N43_4Fin
