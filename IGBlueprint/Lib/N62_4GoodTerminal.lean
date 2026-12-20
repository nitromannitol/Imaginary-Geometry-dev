import IGBlueprint.Lib.N62_4HeldProbe
import IGBlueprint.Lib.N4_5I

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace IGBlueprint.Lib.N62_4

/-- An infinite ordinary stage has the full simple chord and real
record-order geometry, without any restriction on the earlier
separated cumulative weights. -/
theorem ae_good_terminal_chord (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ c ∂chordal k w,c.finish=pole → N4_5I.Good c := by
  have hS := N2_6.isStageLaw_stageLaw hk.1 hw.1
  obtain ⟨e,X,⟨-,⟨F,B,hE⟩,hae⟩,hXa,hlaw⟩ := hS
  haveI := hE.1
  have hsimple : ∀ᵐ ω ∂e.law,SimpleStage (X ω) := by
    have h := n2_8 k w hk hw
    rw [←hlaw] at h
    exact ae_of_ae_map hXa h
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]
    exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hch : chordal k w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hlaw,AEMeasurable.map_map_of_aemeasurable hp hXa]
  have hm : MeasurableSet {c : Curve | c.finish=pole → N4_5I.Good c} := by
    have he : {c : Curve | c.finish=pole → N4_5I.Good c} = {c : Curve | c.finish=pole}ᶜ ∪ {c : Curve | N4_5I.Good c} := by
      ext c
      simp [imp_iff_not_or]
    rw [he]
    exact N15_3.measurableSet_finish_pole.compl.union N4_5I.measurableSet_good
  rw [hch,ae_map_iff (hp.comp_aemeasurable hXa) hm]
  filter_upwards [hsimple,hae] with ω hs hg hfin
  have htop : (X ω).life=⊤ := by
    by_contra hne
    change (X ω).path.finish=pole at hfin
    rw [finish_eq_endpoint hg.2,Stage.endPoint,if_neg hne] at hfin
    exact OnePoint.coe_ne_infty _ hfin
  exact N4_5I.path_good hg.2 hs htop

/-- The full terminal record-order event transfers through the separate
held conditional law. The event is measured on the Borel raw path. -/
theorem ae_held_good_terminal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : ordinary k) {w : Ω→Word} {probes : Ω→ℕ→ℝ} {X : Ω→Stage} {f : Ω→HField}
    (hD : Conditional P (fun x => (w x,probes x)) (fun x => (X x,f x))
      (fun b J => b.1.ready ∧ J ≪ coupled k b.1)) :
    ∀ᵐ x ∂P,(X x).life=⊤ → N4_5I.Good (X x).path := by
  let E : Set Curve := {c | c.finish=pole → N4_5I.Good c}
  have hE : MeasurableSet E := by
    have he : E={c : Curve | c.finish=pole}ᶜ ∪ {c : Curve | N4_5I.Good c} := by ext c; simp [E,imp_iff_not_or]
    rw [he]
    exact N15_3.measurableSet_finish_pole.compl.union N4_5I.measurableSet_good
  have htest : ∀ᵐ x ∂P, Curve.ofRaw (PathMeasurable.raw (X x))∈E := by
    apply N1_1.ae_of_conditional hD (show MeasurableSet {p : (Word × (ℕ→ℝ)) × (Stage × HField) | Curve.ofRaw (PathMeasurable.raw p.2.1)∈E} from
      (PathMeasurable.measurable_path'.comp measurable_snd.fst) hE)
    intro b J hJ
    have ha := ae_good_terminal_chord k b.1 hk hJ.1
    rw [←coupled_raw_path k hk.1 b.1 hJ.1.1] at ha
    exact hJ.2.ae_le (ae_of_ae_map (PathMeasurable.measurable_path'.comp measurable_fst).aemeasurable ha)
  have hgood : ∀ᵐ x ∂P,X x∈PathMeasurable.good := by
    apply N1_1.ae_of_conditional hD (show MeasurableSet {p : (Word × (ℕ→ℝ)) × (Stage × HField) | p.2.1∈PathMeasurable.good} from measurable_snd.fst PathMeasurable.measurableSet_good)
    intro b J hJ
    have hh := N3_2.ae_good (N2_6.isStageLaw_stageLaw hk.1 hJ.1.1)
    rw [←N15_6.coupled_fst hk.1 hJ.1.1] at hh
    exact hJ.2.ae_le (ae_of_ae_map measurable_fst.aemeasurable hh)
  filter_upwards [htest,hgood] with x ht hg htop
  have hend : (Curve.ofRaw (PathMeasurable.raw (X x))).finish=pole := by
    rw [N4_3Rep.finish_ofRaw,PathMeasurable.raw_apply,if_pos hg]
    simp [Stage.fromTime,Stage.endPoint,htop]
  rw [PathMeasurable.path_eq_raw hg]
  exact ht hend

end IGBlueprint.Lib.N62_4
