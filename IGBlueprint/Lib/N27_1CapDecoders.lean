import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.CurveBorel

/-! Node 27.1, fixed cap decoders (board draft).

For a countable family of ready words, the proven 4.1 graph (`N4_1.agreement_graph_L3`) gives one
measurable decoder per word that recovers the identity-launch segment from its local field. A
measurable choice of the index makes the decoder jointly measurable in the conditioning data. The
same fixed decoder recovers the segment of every valid launch matching the identity launch
(`N4_1.agreement_common`, `N4_1.experiment_equiv_actual_record`). This is the chordal side of the
corridor step, from proven 4.1 only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- One measurable graph decoder per ready word. -/
theorem exists_cap_decoders {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) (w : ℕ → Word)
    (hw : ∀ i, (w i).ready) :
    ∃ D : ℕ → Fld N.middle.inside → Curve, (∀ i, Measurable (D i)) ∧
      ∀ i, ∀ᵐ c ∂paired k (w i),
        D i ((N4_6.idLaunch (w i)).localField N k c.2) = (N4_6.idLaunch (w i)).segment N c.1 := by
  choose D hD hDa using fun i => N4_1.agreement_graph_L3 hk hN (N4_6.idLaunch_valid hN (hw i))
  exact ⟨D, hD, hDa⟩

/-- A measurably chosen decoder is jointly measurable. -/
theorem measurable_decoder_choice {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {ι : X → ℕ} (hι : Measurable ι) {D : ℕ → W → Curve} (hD : ∀ i, Measurable (D i)) :
    Measurable fun z : X × W => D (ι z.1) z.2 := by
  have hH : Measurable fun q : W × ℕ => D q.2 q.1 :=
    measurable_from_prod_countable_left fun i => hD i
  exact hH.comp (measurable_snd.prodMk (hι.comp measurable_fst))

/-- **The fixed decoder decodes every matching launch.** If `D` recovers the identity-launch
segment paired-a.s., then it recovers the segment of every valid launch matching the identity
launch on the outer cap, paired-a.s. under that launch's word. -/
theorem chordal_decoder_eq {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {w : Word}
    (hw : w.ready) {B : Launch} (hB : B.valid N) (hm : (N4_6.idLaunch w).matchesOn N k B)
    {D : Fld N.middle.inside → Curve} (hD : Measurable D)
    (hDmod : ∀ᵐ c ∂paired k w,
      D ((N4_6.idLaunch w).localField N k c.2) = (N4_6.idLaunch w).segment N c.1) :
    ∀ᵐ c ∂paired k B.word, D (B.localField N k c.2) = B.segment N c.1 := by
  have hA := N4_6.idLaunch_valid hN hw
  have hE := N4_1.experiment_equiv_actual_record hk hN hA hB hm
  obtain ⟨G, hG, hGA, hGB⟩ := N4_1.agreement_common hk hN hA hB hE
  have hS : MeasurableSet {p : Curve × Fld N.middle.inside | G p.2 = D p.2} :=
    measurableSet_eq_fun (hG.comp measurable_snd) (hD.comp measurable_snd)
  have hEA : ∀ᵐ p ∂(N4_6.idLaunch w).experiment N k, G p.2 = D p.2 := by
    rw [Launch.experiment, ae_map_iff (N4_1.experiment_aemeasurable hN hA hk) hS]
    filter_upwards [hGA.1, hDmod] with x h1 h2
    exact h1.trans h2.symm
  have hEB : ∀ᵐ p ∂B.experiment N k, G p.2 = D p.2 := hE.2.ae_le hEA
  rw [Launch.experiment, ae_map_iff (N4_1.experiment_aemeasurable hN hB hk) hS] at hEB
  filter_upwards [hGB.1, hEB] with x h1 h2
  exact h2.symm.trans h1

end IGBlueprint.Lib.N27_1
