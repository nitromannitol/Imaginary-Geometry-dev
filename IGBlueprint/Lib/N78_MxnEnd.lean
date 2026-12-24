import IGBlueprint.Lib.N78_MxnAna
import IGBlueprint.Lib.N78_MufWrd
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_MxfTgt

/-!
# Node 78.1, `cross_exists`: `cx_term`

The draw in the terminal chamber exists (`terminalWord_exists`), it is unique (`last_same`, `terminal_law`), and its graph is a projection of a Borel set
(`draw_ana`). So it is measurable up to a null set for every finite law of cuts and held lines (`Ana.graph`). `term_ok` says this for every finite measure on
the trials; `cx_term` is the text of the other group (commit f88381655872, `CxTerm.lean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxn
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {j : Bool} {w : AnnularCut × Curve}

theorem held_of (h : CutHeld p j w) : HeldPath w.1 w.2 (!j) := by
  obtain ⟨-, -, -, ⟨B, hB, e⟩, -⟩ := h
  cases j
  · exact ⟨B.2, by rw [← e]; exact hB.1⟩
  · exact ⟨B.1, by rw [← e]; exact hB.1⟩

/-- The chosen draw is a draw. -/
theorem term_draw (hp : p.good) (h : CutHeld p j w) : TermDraw p j w (cxTerm p j w) := by
  have o := held_of h
  obtain ⟨hI, -, -, -, D, hD, hE⟩ := h
  obtain ⟨v, hv, -⟩ := terminalWord_exists p hp w.1 hI w.2 (!j) o D hD hE
  exact Classical.epsilon_spec (p := TermDraw p j w) ⟨(D.enter, (inChart D.chart (chordal p.q v)).map (fun B => B.through w.1.oneEdge)), D, hD, hE, rfl, v, hv, rfl⟩

/-- **The draw is measurable**, for every finite law. -/
theorem term_meas (hp : p.good) (j : Bool) (ρ : Measure (AnnularCut × Curve)) [IsFiniteMeasure ρ] (h : ∀ᵐ w ∂ρ, CutHeld p j w) :
    AEMeasurable (fun w => (cxTerm p j w).1) ρ ∧ AEMeasurable (fun w => (cxTerm p j w).2) ρ := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace (ProbabilityMeasure Curve) := InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  let R : (AnnularCut × Curve) × (Sph × ProbabilityMeasure Curve) → Prop := fun z =>
    (z.1.1.marked ∧ HeldPath z.1.1 z.1.2 (!j)) ∧ Draw p (!j) z.1.1 z.1.2 z.2.1 (z.2.2 : Measure Curve)
  let t₀ : Sph × ProbabilityMeasure Curve := (pole, ⟨Measure.dirac (Curve.const pole), inferInstance⟩)
  let T : AnnularCut × Curve → Sph × ProbabilityMeasure Curve := fun w => if h : ∃ t, R (w, t) then h.choose else t₀
  have hT : ∀ w t, R (w, t) → T w = t := fun w t ht => by
    have h : ∃ t, R (w, t) := ⟨t, ht⟩
    have e : T w = h.choose := dite_eq_left h
    obtain ⟨e1, e2⟩ := draw_unique hp ht.1.1 ht.1.2 h.choose_spec.2 ht.2
    rw [e]; exact Prod.ext e1 (Subtype.ext e2)
  have hm : AEMeasurable T ρ := (draw_ana hp (!j)).graph hT (fun w hw => dite_eq_right hw) ρ
  have he : ∀ᵐ w ∂ρ, (cxTerm p j w).1 = (T w).1 ∧ (cxTerm p j w).2 = ((T w).2 : Measure Curve) := by
    filter_upwards [h] with w hw
    have o := held_of hw
    have d : Draw p (!j) w.1 w.2 (cxTerm p j w).1 (cxTerm p j w).2 := term_draw hp hw
    have e := hT w ((cxTerm p j w).1, ⟨(cxTerm p j w).2, (draw_start hp hw.1 o d).1⟩) ⟨⟨hw.1, o⟩, d⟩
    rw [e]; exact ⟨rfl, rfl⟩
  exact ⟨hm.fst.congr (he.mono fun w hw => hw.1.symm), (measurable_subtype_coe.comp_aemeasurable hm.snd).congr (he.mono fun w hw => hw.2.symm)⟩

/-- **`cx_term` for every finite measure on the trials.** -/
theorem term_ok (hp : p.good) (j : Bool) (σ : Measure OuterTrial) [IsFiniteMeasure σ] (hH : CxHeldOK p j σ) : CxTermOK p j σ := by
  have h : ∀ᵐ w ∂σ.map (cxW j), CutHeld p j w := hH.mono fun _ h => h.1
  obtain ⟨m1, m2⟩ := term_meas hp j (σ.map (cxW j)) h
  refine ⟨m1, m2, h.mono fun w hw => ?_⟩
  have d := term_draw hp hw
  exact ⟨d, draw_start hp hw.1 (held_of hw) d⟩

end IGBlueprint.Lib.N78_Mxn

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_term (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) :
    CxTermOK p j (onSuccess (S.R δ u D)) :=
  Lib.N78_Mxn.term_ok hp j _ hH

end IGBlueprint.E3
