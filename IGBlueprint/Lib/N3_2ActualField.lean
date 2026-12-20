import IGBlueprint.Lib.N3_2ActualPair
import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N5_3FullLawReduction

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE

/-- A height change at the same opening is the frozen constant shift on tests. -/
theorem translate_zero_height {c : ℝ} {H H' : HField}
    (h : IsTranslateAddConst 0 c H H') : H'=shift H c := by
  ext φ
  have hφ := h φ φ (fun z=>by simp)
  rw [hφ,N25_2Pin.shift_apply]
  rfl

/-- Both completed actual curves have the joint field law for their own
word, and the restriction fields conditioned on either curve are the
independent GFFs of its eligible pockets. -/
theorem adjacent_actual_fields {k a b : ℝ} (hk : flowing k) (ha : -2<a) (hb : -2<b) :
    let w := Word.adjacent a (b+2)
    let v := Word.adjacent (a+b+2) 0
    let D := N5_2.wordSteps k w
    let d := (b+2)*lam k
    let θ := -d/chi k
    let P := w.field k
    ∃ ηL ηR : HField→ℝ≥0→ℂ, ∃ ζL ζR : HField→ℝ≥0∞,
      IsFlowLine k D.value D.changes 0 0 P id ηL ζL ∧
      IsFlowLine k D.value D.changes 0 θ P id ηR ζR ∧
      (∀ᵐ H ∂P, ζL H=⊤ ∧ ζR H=⊤) ∧
      (∀ᵐ H ∂P,∀ u t : ℝ≥0,HasOrderedProperCompletions (ηR H) u (ηL H) t) ∧
      let L := fun H=>completedTrace (ηL H) (ζL H)
      let R := fun H=>completedTrace (ηR H) (ζR H)
      PathOf k w P id L ∧ PathOf k v P (fun H=>shift H (-d)) R ∧
      Conditional P L id (PocketFields k w) ∧
      Conditional P R (fun H=>shift H (-d)) (PocketFields k v) := by
  intro w v D d θ P
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (b+2))
    rw [←N4_1.paired_snd' hk.1 (ordered_adj a (b+2))]
    infer_instance
  obtain ⟨hwordL,hwordR,hθ,hθd⟩ := adjacent_pair_words (a:=a) hk hb
  obtain ⟨ηL,ηR,ζL,ζR,hL,hR,hmapL,hmapR,hTop,hOrd⟩ := exists_adjacent_actual_pair hk ha hb
  have hlegal (l r : ℝ) (hl : -2<l) (hr : -2<r) : (Word.adjacent l r).legal := by
    refine ⟨ordered_adj _ _,fun s t ht=>?_⟩
    rw [cum_adjacent_side _ _ _ ht]
    cases s
    · exact hl
    · exact hr
  have hw : w.legal := hlegal a (b+2) ha (by linarith)
  have hv : v.legal := hlegal (a+b+2) 0 (by linarith) (by norm_num)
  let L := fun H=>completedTrace (ηL H) (ζL H)
  let R := fun H=>completedTrace (ηR H) (ζR H)
  have hpath {η : HField→ℝ≥0→ℂ} {ζ : HField→ℝ≥0∞} {α : ℝ}
      (hf : IsFlowLine k D.value D.changes 0 α P id η ζ)
      (hleg : (D.word k 0 α).legal) :
      PathOf k (D.word k 0 α) P (fun H=>shift H (α*chi k)) (fun H=>completedTrace (η H) (ζ H)) := by
    have hm := N7_1L.aemeasurable_ct hk.1 hleg hf
    simp only [N7_1L.map_translate_zero] at hm
    have hB : BoundaryLine k D 0 α P id (fun H=>completedTrace (η H) (ζ H)) :=
      ⟨hm,η,ζ,hf,Eventually.of_forall fun _=>rfl⟩
    obtain ⟨H',hH',hp⟩ := N5_2.pathOf_boundary' hk.1 hleg hB
    have he : H'=fun H=>shift H (α*chi k) := funext fun H=>translate_zero_height (hH' H)
    rw [he] at hp
    unfold PathOf at hp ⊢
    simpa only [N7_1L.map_translate_zero] using hp
  have hpL := hpath hL (show (D.word k 0 0).legal from hwordL ▸ hw)
  have hpR := hpath hR (show (D.word k 0 θ).legal from hwordR ▸ hv)
  change PathOf k (D.word k 0 0) P (fun H=>shift H (0*chi k)) L at hpL
  change PathOf k (D.word k 0 θ) P (fun H=>shift H (θ*chi k)) R at hpR
  rw [hwordL,zero_mul] at hpL
  simp only [N25_2Pin.shift_zero] at hpL
  rw [hwordR,hθd] at hpR
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  refine ⟨ηL,ηR,ζL,ζR,hL,hR,hTop,hOrd,hpL,hpR,?_,?_⟩
  · haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
    refine N5_3.conditional_of_joint_eq (Q:=paired k w) (C:=Prod.fst) (D:=Prod.snd)
      (A:=L) (B:=id) hpL.1.fst hpL.1.snd ?_ (N4_5ConditionalAll.C2 ho (N5_2.ready_of_legal hw))
    rw [show (fun z : Curve × HField => (z.1,z.2))=id from rfl,Measure.map_id]
    exact hpL.2
  · haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
    refine N5_3.conditional_of_joint_eq (Q:=paired k v) (C:=Prod.fst) (D:=Prod.snd)
      (A:=R) (B:=fun H=>shift H (-d)) hpR.1.fst hpR.1.snd ?_ (N4_5ConditionalAll.C2 ho (N5_2.ready_of_legal hv))
    rw [show (fun z : Curve × HField => (z.1,z.2))=id from rfl,Measure.map_id]
    exact hpR.2

end IGBlueprint.Lib.N3_2
