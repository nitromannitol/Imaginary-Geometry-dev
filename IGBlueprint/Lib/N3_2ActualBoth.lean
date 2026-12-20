import IGBlueprint.Lib.N3_2ActualLeft
import IGBlueprint.Lib.N3_2ActualRight
import IGBlueprint.Lib.N3_2ActualBranchPath

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N5_3

/-- Actual paired field laws have their precise chordal marginal. -/
theorem chordal_of_actual_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) {H : Ω→HField} {C : Ω→Curve}
    (h : PathOf k w P H C) : HasLawOn P C (chordal k w) := by
  refine ⟨measurable_fst.comp_aemeasurable h.1,?_⟩
  rw [←N4_5ZT.paired_fst hk hw,←h.2,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
  rfl

/-- The actual adjacent pair comes with both physical paste relations and
both genuine conditional pocket-field laws. -/
theorem adjacent_actual_both_pastes {k a b : ℝ} (hk : flowing k) (ha : -2<a) (hb : -2<b) :
    let w := Word.adjacent a (b+2)
    let v := Word.adjacent (a+b+2) 0
    let d := (b+2)*lam k
    let P := w.field k
    ∃ L R : HField→Curve,
      PathOf k w P id L ∧ PathOf k v P (fun H=>shift H (-d)) R ∧
      Conditional P L id (PocketFields k w) ∧
      Conditional P R (fun H=>shift H (-d)) (PocketFields k v) ∧
      (∀ᵐ H ∂P,Pasted (L H) (R H) .right ∧ Pasted (R H) (L H) .left) := by
  intro w v d P
  let D := N5_2.wordSteps k w
  let θ := -d/chi k
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (b+2))
    rw [←N4_1.paired_snd' hk.1 (ordered_adj a (b+2))]
    infer_instance
  have hlegal (l r : ℝ) (hl : -2<l) (hr : -2<r) : (Word.adjacent l r).legal := by
    refine ⟨ordered_adj _ _,fun s t ht=>?_⟩
    rw [cum_adjacent_side _ _ _ ht]
    cases s
    · exact hl
    · exact hr
  have hw : w.legal := hlegal a (b+2) ha (by linarith)
  have hv : v.legal := hlegal (a+b+2) 0 (by linarith) (by norm_num)
  obtain ⟨ηL,ηR,ζL,ζR,hL,hR,hTop,hOrd,hPL,hPR,hCL,hCR⟩ := adjacent_actual_fields hk ha hb
  obtain ⟨hwordL,hwordR,-,-⟩ := adjacent_pair_words (a:=a) hk hb
  let L := fun H=>completedTrace (ηL H) (ζL H)
  let R := fun H=>completedTrace (ηR H) (ζR H)
  have hpreL : ∀ᵐ H ∂P,∀ t : ℝ≥0,∃ γ,IsProperCompletion (ηL H) t γ := by
    filter_upwards [hOrd] with H h t
    obtain ⟨R',L',hR',hL',-⟩ := h 0 t
    exact ⟨L',hL'⟩
  have hpreR : ∀ᵐ H ∂P,∀ t : ℝ≥0,∃ γ,IsProperCompletion (ηR H) t γ := by
    filter_upwards [hOrd] with H h t
    obtain ⟨R',L',hR',hL',-⟩ := h t 0
    exact ⟨R',hR'⟩
  have hproperL := ae_proper_of_complete_prefixes hk (show (D.word k 0 0).legal from hwordL ▸ hw) hL hpreL
  have hproperR := ae_proper_of_complete_prefixes hk (show (D.word k 0 θ).legal from hwordR ▸ hv) hR hpreR
  have hproper : ∀ᵐ H ∂P,IsProperCurve (ηL H) ∧ ηL H 0=0 ∧ IsProperCurve (ηR H) ∧ ηR H 0=0 := by
    filter_upwards [hproperL,hproperR] with H hL hR
    exact ⟨hL.1,hL.2,hR.1,hR.2⟩
  have hLawL : HasLawOn P L (adjLaw k a (b+2)) := chordal_of_actual_path hk.1 hw.1 hPL
  have hLawR : HasLawOn P R (adjLaw k (a+b+2) 0) := chordal_of_actual_path hk.1 hv.1 hPR
  have hRP := ae_actual_right_pasted hk ha hb hTop hproper hOrd hLawL hLawR
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  have hfree := free_adj ho ha (show 0≤b+2 by linarith)
  have hthin := ae_ordinary_holder ho hw .left
  change (∀ᵐ c ∂adjLaw k a (b+2),(c.Simple ∧ halfChord c) ∧ SideThin .left c) at hthin
  rw [←hLawL.2] at hfree hthin
  refine ⟨L,R,hPL,hPR,hCL,hCR,?_⟩
  filter_upwards [hRP,hTop,hproper,hOrd,ae_of_ae_map hLawL.1 hfree,ae_of_ae_map hLawL.1 hthin] with H hRP hTop hPr hO hf ht
  refine ⟨hRP,?_⟩
  obtain ⟨hL,hL0,hR,hR0⟩ := hPr
  change Pasted (completedTrace (ηR H) (ζR H)) (completedTrace (ηL H) (ζL H)) .left
  change Free (completedTrace (ηL H) (ζL H)) at hf
  change (_ ∧ _) ∧ SideThin .left (completedTrace (ηL H) (ζL H)) at ht
  rw [hTop.1] at hf ht ⊢
  rw [hTop.2]
  exact actual_left_pasted hL hR hL0 hR0 (complete_order_of_prefixes hL hR hL0 hR0 hO) hf.2.2 ht.2

end IGBlueprint.Lib.N3_2
