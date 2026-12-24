import IGBlueprint.Lib.N78_KmeGph
import IGBlueprint.Lib.N78_KmvOff
import IGBlueprint.Lib.N78_MvpFin
import IGBlueprint.Lib.N11_4GateFin

/-!
# Node 78.1, `VanishStep`, 3: one stage of the line with all its properties

`ae_run`: almost every stage of the law of a word is a run of the word (`IsRunOf`). `ae_good`: almost every field has a stage which traces the line of the
word and has all almost sure properties at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Myr

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.StrongMarkov (GoodSt)

variable {q : ℝ} {w : Word}

/-- The stages of a law of a word are runs. -/
theorem ae_run (hq : 0 < q) (hq4 : q ≤ 4) (hw : w.ready) : ∀ᵐ a ∂stageLaw q w, IsRunOf w a.path a := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) :=
    Classical.epsilon_spec (n2_3.1 q hq w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hF : ∀ᵐ ω ∂e.law, Facts w (X ω) := (ae_facts ⟨hq, hq4⟩ hw hC hXm hfg).mono fun _ h => h.1
  have hcod : Measurable cod := N2_3.measurable_code.prodMk
    ((N2_3.measurable_enc_comp fun t => Complex.measurable_re.comp (PathMeasurable.measurable_eta_at t)).prodMk
      (N2_3.measurable_enc_comp fun t => Complex.measurable_im.comp (PathMeasurable.measurable_eta_at t)))
  have hM : MeasurableSet {a : Stage | (w, cod a) ∈ runs} := (measurable_const.prodMk hcod) runs_meas
  have h1 : ∀ᵐ ω ∂e.law, X ω ∈ {a : Stage | (w, cod a) ∈ runs} := by
    filter_upwards [hF, hC.2.1.1.2.2.2.2] with ω a b
    have r : IsRun w (X ω) := (isRunOf_iff.1 (run_of a b)).1
    exact ⟨by show IsRun w (dcd (cod (X ω))); rwa [cod_run r], by show cod (X ω) = cod (dcd (cod (X ω))); rw [cod_run r]⟩
  have h2 := (ae_map_iff hXm.aemeasurable hM).2 h1
  rw [N4_5ZN.map_stageLaw hq hw.1 hC hXm hfg] at h2
  filter_upwards [h2, N7_2Fin.ae_facts ⟨hq, hq4⟩ hw] with a b c
  have hc : dcd (cod a) = a := dcd_cod c.1.1 c.1.2.1 (N4_3Start.eta_continuous c.2.1)
  have b1 : IsRun w (dcd (cod a)) := b.1
  rw [hc] at b1
  exact isRunOf_iff.2 ⟨b1, rfl⟩

/-- **A stage of the line of the field.** -/
theorem ae_good (hq : flowing q) (hl : w.legal) : ∀ᵐ h ∂w.field q, ∃ a : Stage, a.path = graphPath q w h ∧ Facts w a ∧ N42_1Fin.Reg w a ∧ 0 < a.life ∧
    N11_4Gate.Rat w a ∧ a ∈ GoodSt ∧ IsRunOf w a.path a := by
  have hw : w.ready := N5_2.ready_of_legal hl
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec (k := q) ⟨hq.1, hq.2.le⟩ hw
  have h4 : ∀ᵐ a ∂stageLaw q w, (N42_1Fin.Reg w a ∧ 0 < a.life) ∧ N11_4Gate.Rat w a ∧ a ∈ GoodSt ∧ IsRunOf w a.path a := by
    filter_upwards [N40_1Fin.ae_reg hq hw, N11_4Gate.ae_rat hq.1 hw.1, N6_5.ae_goodSt_legal hq.1 hl, ae_run hq.1 hq.2.le hw] with a a1 a2 a3 a4
      using ⟨a1, a2, a3, a4⟩
  rw [← h2] at h4
  have h5 : ∀ᵐ c ∂chordal q w, ∃ a : Stage, a.path = c ∧ Facts w a ∧ N42_1Fin.Reg w a ∧ 0 < a.life ∧ N11_4Gate.Rat w a ∧ a ∈ GoodSt ∧ IsRunOf w a.path a := by
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c a b using ⟨_, a.1, a.2, b.1.1, b.1.2, b.2⟩
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  rw [← N78_Mae.graph_law hq.1 hw.1] at h5
  exact ae_of_ae_map hG.1.aemeasurable h5

end IGBlueprint.Lib.N78_Myr
