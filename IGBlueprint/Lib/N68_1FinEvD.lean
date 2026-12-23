import IGBlueprint.Lib.N68_1FinEvC
import IGBlueprint.Lib.N64_2FinMsD
import IGBlueprint.Lib.N21_2FinRec
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-!
# Node 68.1: the event of the cell is null-measurable

`ev_null`: for random paths. `disc_ae`: the radial path of the cell is in the closed disc and starts at the root. `cel_null`: the event for the paths of the
cell. `cel_pick`: the clauses `Cel` for a measurable choice of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_2Fin (Picks Occ)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- The clauses for one side, with some times and points. -/
def Ev (s : Side) (R : Rd) : Prop := ∃ a β v t p q, Cnd s R a β v t p q

/-- The projection of a Borel set. -/
theorem null_proj {Ω Θ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Θ] [StandardBorelSpace Θ] {S : Set (Ω × Θ)} (hS : MeasurableSet S)
    (ν : Measure Ω) [IsFiniteMeasure ν] : NullMeasurableSet (Prod.fst '' S) ν := by
  let _ := upgradeStandardBorel Ω
  exact InteractingSLE.analyticSet_nullMeasurableSet (hS.analyticSet_image measurable_fst) ν

/-- **The clauses are null-measurable** for random paths. -/
theorem ev_null {ν : Measure HField} [IsFiniteMeasure ν] {Φ : HField → Rd} (s : Side) (h1 : ∀ i, ∀ ρ : ℚ, AEMeasurable (fun g => (Φ g).P i ρ) ν)
    (h2 : AEMeasurable (fun g => (Φ g).x₀) ν) (h3 : AEMeasurable (fun g => (Φ g).b) ν) :
    ∃ T : Set HField, NullMeasurableSet T ν ∧ ∀ᵐ g ∂ν, (∀ i, i ≠ 5 → ContinuousOn ((Φ g).P i) I) → (g ∈ T ↔ Ev s (Φ g)) := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm : AEMeasurable (fun g => (Φ g).dt) ν :=
    (aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun ρ => h1 i ρ).prodMk (h2.prodMk h3)
  obtain ⟨S, hS, h⟩ := cnd_meas s
  set ψ := hm.mk _ with hψ
  have hψm : Measurable ψ := hm.measurable_mk
  set S' : Set (HField × Th) := {y | (ψ y.1, y.2) ∈ S} with hS'
  have mS' : MeasurableSet S' := (hψm.comp measurable_fst).prodMk measurable_snd hS
  refine ⟨Prod.fst '' S', ?_, ?_⟩
  · exact null_proj mS' ν
  · filter_upwards [hm.ae_eq_mk] with g hg hc
    constructor
    · rintro ⟨⟨g', ⟨⟨a, β, v, t⟩, ⟨p, q⟩⟩⟩, h4, rfl⟩
      refine ⟨a, β, v, t, p, q, (h _ a β v t p q hc).1 ?_⟩
      rw [hg]; exact h4
    · rintro ⟨a, β, v, t, p, q, h4⟩
      refine ⟨(g, ((a, β, v, t), (p, q))), ?_, rfl⟩
      show (ψ g, _) ∈ S
      rw [hψ, ← hg]; exact (h _ a β v t p q hc).2 h4

/-- The cover of the disc is measurable. -/
theorem meas_cin {u : ℂ} (hu : u ∈ H) : Measurable (coverIn u) := by
  have h1 : Measurable (coverDisk u) := by
    unfold coverDisk coverTurn
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact OnePoint.continuous_coe.measurable.comp ((Complex.measurable_exp.comp (measurable_const.div N1_1.measurable_value)).const_mul _)
  exact (N59_2Fin.continuous_diskToHalf u hu).measurable.comp h1

section Cell

variable {K : ℝ} {w : Word} {e : Sph} {u : ℂ} {D₀ : HField → RoundCell}

/-- The disc from the start of the driving term. -/
theorem disc_rad {b : Word} {q : ℂ} (hq : q ∈ H) {h : HField} (h1 : N47_2Fin.Whole (radialTarget K b q h)) (h2 : N23_1Fin.AllGen (radialTarget K b q h).W)
    (h3 : (radialTarget K b q h).W 0 = 2 * q.arg) :
    (N56_9Fin.radialPath K b q h).trace ⊆ closure disc ∧ (N56_9Fin.radialPath K b q h).start = cpt (2 * q.arg) := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6⟩, -⟩ := N57_2Fin.lift_ok h1 h2 q h3
  refine ⟨?_, l1⟩
  show (radialTarget K b q h).path.trace ⊆ _
  rw [← l6, N54_1Fin.trace_map_on l5]
  rintro _ ⟨x, hx, rfl⟩
  exact dcl q (l3 hx)

theorem circ_w (b : Word) (q : ℂ) : (b.circular K q).w = 2 * q.arg := by
  show 2 * (q - ((0 : ℝ) : ℂ)).arg = _
  simp

/-- **The disc in the cell.** -/
theorem disc_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H) (hP : Picks K w e u D₀) :
    ∀ᵐ g ∂w.field K, (∃ C, (TargetFrame.mk K w e g).surrounds C u) → DiscOK (TargetFrame.mk K w e g) (D₀ g) u := by
  have hK0 : 0 < K := by linarith [hK.1]
  set b := fun g => (D₀ g).b.innerWord K
  set q := fun g => (TargetFrame.mk K w e g).relative (D₀ g) u
  set f := fun g => (TargetFrame.mk K w e g).gapField (D₀ g)
  have mR : AEMeasurable (fun g => N64_2Fin.radj K ((b g, q g), f g)) (w.field K) := (N64_2Fin.meas_radj hK0).comp_aemeasurable ((hP.word.prodMk hP.place).prodMk hP.fld)
  have hT1 := N64_2Fin.null_evT hK0 hP.word hP.place hP.fld
  have hT2 : NullMeasurableSet {g | (N64_2Fin.radj K ((b g, q g), f g)).W 0 = 2 * (q g).arg} (w.field K) :=
    nullMeasurableSet_eq_fun ((N21_2Fin.measurable_radW 0).comp_aemeasurable mR) ((Complex.measurable_arg.comp_aemeasurable hP.place).const_mul 2)
  have key := hP.cond (fun b q h => N64_2Fin.radj K ((b, q), h) ∈ N64_2Fin.RunEv (N64_2Fin.aN (b.circular K q).data.length) ∧
      (N64_2Fin.radj K ((b, q), h)).W 0 = 2 * q.arg) _ (fun b q hb hq => by
      filter_upwards [N64_2Fin.runEv_ae h35 hK (N49_4Fin.filling_branching hK hb) hq, N51_1Fin.Tre.start_ae h35 hK (N49_4Fin.filling_branching hK hb) hq] with h h1 h2
      rw [N64_2Fin.radj_eq hq]; exact ⟨h1, h2.2.trans (circ_w b q)⟩) (hT1.inter hT2) (ae_of_all _ fun g _ h => h)
  have h3 := (ae_restrict_iff'₀ hP.occ).1 (N64_2Fin.rel_mem hK hw he h0 hu hP)
  filter_upwards [key, h3] with g h1 h2 hC
  obtain ⟨h4, h5⟩ := h1 hC
  have hq : q g ∈ H := h2 hC
  have h6 := N64_2Fin.run_of_mem h4
  rw [N64_2Fin.radj_eq hq] at h6
  have h5' : (N64_2Fin.radj K ((b g, q g), f g)).W 0 = 2 * (q g).arg := h5
  rw [N64_2Fin.radj_eq hq] at h5'
  exact disc_rad hq h6.whole h6.gen h5'

/-- **The event of the cell is null-measurable.** -/
theorem cel_null (h35 : Open35_3) (hG : N56_9Fin.Used66_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H)
    (hP : Picks K w e u D₀) (s : Side) : ∃ T : Set HField, NullMeasurableSet T (w.field K) ∧
      ∀ᵐ g ∂w.field K, (∃ C, (TargetFrame.mk K w e g).surrounds C u) →
        (∀ i, i ≠ 5 → ContinuousOn ((rd (TargetFrame.mk K w e g) (D₀ g) u s).P i) I) → (g ∈ T ↔ Ev s (rd (TargetFrame.mk K w e g) (D₀ g) u s)) := by
  have hPr : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨⟨g1, g2, -⟩, -⟩ := hG K w u hK hw hu
  have hF := N64_2Fin.fuM_inn h35 hK hw he h0 hu hP
  have mL : ∀ ρ : ℚ, AEMeasurable (fun g => (fullLift K w u g).run ρ) (w.field K) := fun ρ => (N1_1.measurable_run ρ).comp_aemeasurable g2
  have mZ : ∀ ρ : ℚ, AEMeasurable (fun g => (geometricBanks K w u g s).run ρ) (w.field K) := fun ρ =>
    (N1_1.measurable_run ρ).comp_aemeasurable ((measurable_pi_apply s).comp_aemeasurable g1)
  obtain ⟨T, hT, h⟩ := ev_null (ν := (w.field K).restrict (Occ K w e u)) (Φ := fun g => rd (TargetFrame.mk K w e g) (D₀ g) u s) s (fun i ρ => by
    fin_cases i
    · exact (mL ρ).restrict
    · exact ((meas_cin hu).comp_aemeasurable (mL ρ)).restrict
    · exact (mZ ρ).restrict
    · exact ((meas_cin hu).comp_aemeasurable (mZ ρ)).restrict
    · exact (N1_1.measurable_run ρ).comp_aemeasurable hF.path
    · exact (hP.chart _ (N47_2Fin.real_cl _)).restrict) (hP.chart _ N64_2Fin.zero_cl).restrict hP.word.restrict
  refine ⟨T ∩ Occ K w e u, (nullMeasurableSet_restrict hP.occ).1 hT, ?_⟩
  filter_upwards [(ae_restrict_iff'₀ hP.occ).1 h] with g h1 hC hc
  exact ⟨fun h2 => (h1 hC hc).1 h2.1, fun h2 => ⟨(h1 hC hc).2 h2, hC⟩⟩

end Cell

end IGBlueprint.Lib.N68_1Fin
