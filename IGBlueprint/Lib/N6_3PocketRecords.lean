import IGBlueprint.Lib.N5_2ConditionalBank
import IGBlueprint.Lib.N5_2ConditionalPocket

/-!
# Node 6.3: the local chord records from the pocket field law alone

`N5_2.conditional_local_records` uses the eligibility of the pocket and `PocketFields` only to
obtain the boundary field law of the pocket (`N5_2.gff_eligible_pocket`). This is the same
statement and proof with that law as the hypothesis, for any pocket of the chord, so that it also
applies to a pocket whose field law is known by another route (the terminal pocket of a completed
chord, IG.tex 1729-1739 and 2392-2398).

* `local_records_of_gff`: the records from the pocket field law;
* `pocket_gff_of_eligible`: the law for an eligible pocket under `PocketFields` (node 4.5);
* `CompletedPocketLaw`: the universal proposition of the additive lemma approved in advisor answer
  Q010 (`IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket`, lead lane), used here only
  as an explicit premise;
* `ae_condKernel_of_conditional`: a conditional law of the paired field given the chord holds for
  its canonical kernel (the argument of `N5_2.conditional_holder`);
* `pocket_gff_of_heights`: the field law with the pocket heights, in the word-steps form (the
  conversion of `N5_2.eligible_pocket_field_law` and `N5_2.gff_eligible_pocket`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex ProbabilityTheory

namespace IGBlueprint.Lib.N6_3PocketRecords
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3
  IGBlueprint.Lib.N5_2

/-- **The local chord records from the pocket field law.** -/
theorem local_records_of_gff {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    (G : (N : Fset) → Fld N.val.val.middle.inside → Curve)
    (hG : ∀ N : Fset,∀ B : Launch,B.valid N.val.val → (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N.val.val k B →
      ∀ᵐ H ∂B.word.field k,G N (B.localField N.val.val k H)=B.segment N.val.val (graphPath k B.word H))
    {c : Curve} {p : Pocket} (hp : p.ofChord c)
    {x : ℝ} (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt (v-u))
    (hw : ((wordSteps k (pocketWord p (b.word k u θ) (-2))).word k x 0).ready)
    {Q : Measure HField} [IsProbabilityMeasure Q]
    (hg : InteractingSLE.IsGFFWithBoundaryData Q (p.inPocket k)
      (wordSteps k (pocketWord p (b.word k u θ) (-2))).value
      (wordSteps k (pocketWord p (b.word k u θ) (-2))).changes)
    (hAmbient : ∀ᵐ H ∂Q,
      let H' := pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H
      let C := graphPath k (b.word k v θ) H'
      C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple ∧
      ∀ N : Fset,G N ((⟨b.word k v θ,id,fun _=>0⟩ : Launch).localField N.val.val k H')=
        (⟨b.word k v θ,id,fun _=>0⟩ : Launch).segment N.val.val C) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    let L := fun H : HField=>graphPath k w (pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H))
    HasLawOn Q L (chordal k w) ∧ ∀ᵐ H ∂Q,
      let C := graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H)
      C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple ∧
      ∀ N∈Fset,MapsTo (translate ((v-u:ℝ):ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) →
        (⟨b.word k v θ,id,fun _=>0⟩ : Launch).segment N.val C =
        (⟨w,embedAt (InverseOn p.chart (closure half)) (v-u) x,
          fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+(v-u:ℝ)))⟩ : Launch).segment N.val (L H) := by
  intro d w L
  let Hloc := fun H : HField=>pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H)
  have hloc : HasLawOn Q Hloc (w.field k) := by
    simpa only [Hloc,w,d,zero_mul] using law_recentered_field hk (wordSteps_valid k (pocketWord p (b.word k u θ) (-2))) hg x 0
  have hL : HasLawOn Q L (chordal k w) := by
    have h := N5_4.hasLawOn_graphPath hk.1 hw.1
    have hm := (N5_4.fieldGraph_graphPath hk.1 hw.1).1
    refine ⟨hm.comp_aemeasurable hloc.1,?_⟩
    change Q.map (graphPath k w ∘ Hloc)=_
    rw [←AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hloc.1,hloc.2,h.2]
  letI : Countable Fset := hFc.to_subtype
  let B : Launch := ⟨w,embedAt (InverseOn p.chart (closure half)) (v-u) x,
    fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+(v-u:ℝ)))⟩
  have hRec : ∀ᵐ H ∂Q,∀ N : Fset,MapsTo (translate ((v-u:ℝ):ℂ)) (closure (onSphere N.val.val.outer.inside)) (onSphere p.dom∪p.base) →
      G N (B.localField N.val.val k (Hloc H))=B.segment N.val.val (L H) := by
    rw [ae_all_iff]
    intro N
    by_cases hs : MapsTo (translate ((v-u:ℝ):ℂ)) (closure (onSphere N.val.val.outer.inside)) (onSphere p.dom∪p.base)
    · obtain ⟨hB,hmatch,_⟩ := safe_comparison hk.1 hb hp N.val.property hx h0 hs hw
      have he := hG N B hB hmatch
      rw [←hloc.2] at he
      filter_upwards [MeasureTheory.ae_of_ae_map hloc.1 he] with H h _
      exact h
    · exact Eventually.of_forall fun H h=> (hs h).elim
  refine ⟨hL,?_⟩
  filter_upwards [hAmbient,hRec] with H hA hR
  obtain ⟨hstart,htrace,hSimple,hArec⟩ := hA
  refine ⟨hstart,htrace,hSimple,?_⟩
  intro N hN hs
  let n : Fset := ⟨N,hN⟩
  obtain ⟨_,_,he⟩ := safe_comparison hk.1 hb hp N.property hx h0 hs hw
  exact (hArec n).symm.trans ((congrArg (G n) (he H).symm).trans (hR n hs))

/-- **The pocket field law of an eligible pocket** (node 4.5, through `PocketFields`). -/
theorem pocket_gff_of_eligible {k u θ : ℝ} (hk : 0 < k) {b : Steps} {c : Curve} {p : Pocket}
    (hp : p.eligible (b.word k u θ) c) {Q : Measure HField} [IsProbabilityMeasure Q]
    (hQ : PocketFields k (b.word k u θ) c Q) :
    InteractingSLE.IsGFFWithBoundaryData Q (p.inPocket k)
      (wordSteps k (pocketWord p (b.word k u θ) (-2))).value
      (wordSteps k (pocketWord p (b.word k u θ) (-2))).changes :=
  gff_eligible_pocket hk (word_ordered b k u θ) hp hQ

/-- **The completed-pocket field law** (advisor answer Q010; the lead's
`IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket`). Given a chord that reaches the
target, every pocket of the chord carries the boundary field law with its pocket heights. Used
here only as an explicit premise. -/
def CompletedPocketLaw : Prop :=
  ∀ (k : ℝ) (w : Word), ordinary k → w.ready →
    Conditional (paired k w) Prod.fst Prod.snd (fun c Q =>
      c.finish = pole → ∀ p : Pocket, p.ofChord c →
        InteractingSLE.IsGFFWithBoundaryData Q (p.inPocket k)
          (p.pocketHeights w k) (p.changes w))

/-- **A conditional law given the chord holds for the canonical kernel** of the paired law. -/
theorem ae_condKernel_of_conditional {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    [IsProbabilityMeasure (paired k w)] {R : Curve → Measure HField → Prop} (hC : Conditional (paired k w) Prod.fst Prod.snd R) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, R c ((paired k w).condKernel c) := by
  let P := paired k w
  haveI : IsProbabilityMeasure P := N4_5K.isProb_paired hk hw
  obtain ⟨K, hK, hR⟩ := hC
  obtain ⟨κ, hκ, hκK, hκlaw⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have he : P = P.fst ⊗ₘ κ := by
    have he' : (fun z : Curve × HField => (z.1, z.2)) = id := by funext z; rfl
    rw [he', Measure.map_id] at hκlaw
    exact hκlaw
  have hκeq := eq_condKernel_of_measure_eq_compProd κ he
  filter_upwards [hκK, hκeq, hR] with c hKc hκc hRc
  exact (hKc.symm.trans hκc) ▸ hRc

/-- The pocket field law with the pocket heights is the law of the pocket word's field. -/
theorem pocket_law_of_heights {k : ℝ} {c : Curve} {p : Pocket} {w : Word}
    (hw : w.ordered) (hp : p.ofChord c) {P : Measure HField} [IsProbabilityMeasure P]
    (hg : InteractingSLE.IsGFFWithBoundaryData P (p.inPocket k) (p.pocketHeights w k)
      (p.changes w)) :
    HasLawOn P (p.inPocket k) ((pocketWord p w (-2)).field k) := by
  let u := pocketWord p w (-2)
  have hmark : u.marks ⊆ p.changes w := N5_3.pocketWord_marks hp hw _
  have hE := N5_2.pocketWord_heights_eqOn (k := k) hw hp
  have hm := N4_1.mean_spec' k u
  have hm' : InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w)
      (u.mean k) :=
    ⟨hm.1, hm.2.1, fun x hx => by rw [← hE hx]; exact hm.2.2 x (fun hz => hx (hmark hz))⟩
  exact ⟨hg.1.aemeasurable,
    N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k u) ⟨inferInstance, hg.1, hg.2 _ hm'⟩⟩

/-- **The pocket field law in the word-steps form.** -/
theorem pocket_gff_of_heights {k : ℝ} (hk : 0 < k) {c : Curve} {p : Pocket} {w : Word}
    (hw : w.ordered) (hp : p.ofChord c) {P : Measure HField} [IsProbabilityMeasure P]
    (hg : InteractingSLE.IsGFFWithBoundaryData P (p.inPocket k) (p.pocketHeights w k)
      (p.changes w)) :
    InteractingSLE.IsGFFWithBoundaryData P (p.inPocket k)
      (wordSteps k (pocketWord p w (-2))).value (wordSteps k (pocketWord p w (-2))).changes :=
  N5_2.gff_wordSteps hk (N5_3.pocketWord_ordered hp (N5_3.pocket_atReal_strictMono hp) w (-2))
    hg.1 (pocket_law_of_heights hw hp hg).2

/-- **Completed chords: every pocket of almost every completed chord carries its field law under
the canonical kernel**, in the word-steps form (from the completed-pocket premise). -/
theorem ae_completed_pocket_gff (hC : CompletedPocketLaw) {k : ℝ} (hk : ordinary k) {w : Word}
    (hw : w.ready) [IsProbabilityMeasure (paired k w)] :
    ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole → ∀ p : Pocket, p.ofChord c →
      InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c) (p.inPocket k)
        (wordSteps k (pocketWord p w (-2))).value (wordSteps k (pocketWord p w (-2))).changes := by
  filter_upwards [ae_condKernel_of_conditional hk hw (hC k w hk hw)] with c hc hcf p hp
  exact pocket_gff_of_heights hk.1 hw.1 hp (hc hcf p hp)

end IGBlueprint.Lib.N6_3PocketRecords
