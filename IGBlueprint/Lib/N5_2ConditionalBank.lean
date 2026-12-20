import IGBlueprint.Lib.N5_2BankTransfer
import IGBlueprint.Lib.N5_2BaseReady
import IGBlueprint.Lib.N5_2LocalBankLaw
import IGBlueprint.Lib.N5_2SafeComparison
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_4GraphLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3

/-- Conditional comparison simultaneously identifies all selected local
records of the actual ambient graph with the graph in its pocket. -/
theorem conditional_local_records {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    (G : (N : Fset) → Fld N.val.val.middle.inside → Curve)
    (hG : ∀ N : Fset,∀ B : Launch,B.valid N.val.val → (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N.val.val k B →
      ∀ᵐ H ∂B.word.field k,G N (B.localField N.val.val k H)=B.segment N.val.val (graphPath k B.word H))
    {c : Curve} {p : Pocket} (hp : p.eligible (b.word k u θ) c)
    {x : ℝ} (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt (v-u))
    (hw : ((wordSteps k (pocketWord p (b.word k u θ) (-2))).word k x 0).ready)
    {Q : Measure HField} [IsProbabilityMeasure Q] (hQ : PocketFields k (b.word k u θ) c Q)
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
    have hg := gff_eligible_pocket hk.1 (word_ordered b k u θ) hp hQ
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
    · obtain ⟨hB,hmatch,_⟩ := safe_comparison hk.1 hb hp.1 N.val.property hx h0 hs hw
      have he := hG N B hB hmatch
      rw [←hloc.2] at he
      filter_upwards [ae_of_ae_map hloc.1 he] with H h _
      exact h
    · exact Eventually.of_forall fun H h=> (hs h).elim
  refine ⟨hL,?_⟩
  filter_upwards [hAmbient,hRec] with H hA hR
  obtain ⟨hstart,htrace,hSimple,hArec⟩ := hA
  refine ⟨hstart,htrace,hSimple,?_⟩
  intro N hN hs
  let n : Fset := ⟨N,hN⟩
  obtain ⟨_,_,he⟩ := safe_comparison hk.1 hb hp.1 N.property hx h0 hs hw
  exact (hArec n).symm.trans ((congrArg (G n) (he H).symm).trans (hR n hs))

/-- In the conditional holder field, the local continuation first
arrives at a genuine open bank of the pocket, while the actual ambient
second graph has stayed in the pocket up to that arrival. -/
theorem conditional_bank {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    (G : (N : Fset) → Fld N.val.val.middle.inside → Curve)
    (hG : ∀ N : Fset,∀ B : Launch,B.valid N.val.val → (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N.val.val k B →
      ∀ᵐ H ∂B.word.field k,G N (B.localField N.val.val k H)=B.segment N.val.val (graphPath k B.word H))
    {c : Curve} {p : Pocket} (hp : p.eligible (b.word k u θ) c)
    (hxB : realPt (v-u)∈p.base)
    (hstrict : ∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum s |z|)
    {Q : Measure HField} [IsProbabilityMeasure Q] (hQ : PocketFields k (b.word k u θ) c Q)
    (hAmbient : ∀ᵐ H ∂Q,
      let H' := pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H
      let C := graphPath k (b.word k v θ) H'
      C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple ∧
      ∀ N : Fset,G N ((⟨b.word k v θ,id,fun _=>0⟩ : Launch).localField N.val.val k H')=
        (⟨b.word k v θ,id,fun _=>0⟩ : Launch).segment N.val.val C) :
    ∀ᵐ H ∂Q,
      let C := graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H)
      ∃ s∈unitInterval,translate ((v-u:ℝ):ℂ) (C.run s)∈bank p.chart p.side.opp ∧
        ∀ r∈Ico 0 s,translate ((v-u:ℝ):ℂ) (C.run r)∈onSphere p.dom∪p.base := by
  obtain ⟨_,⟨x,hx,rfl⟩,h0⟩ := hxB
  let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
  let w := d.word k x 0
  let Hloc := fun H : HField=>pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H)
  let L := fun H=>graphPath k w (Hloc H)
  have hreadyB := ready_of_strict_base (word_ordered b k v θ) hp.1 (show realPt (v-u)∈p.base from ⟨realPt x,⟨x,hx,rfl⟩,h0⟩) hstrict
  obtain ⟨hw,hbank⟩ := local_bank_law hk hb hp.1 hx h0 hstrict
  obtain ⟨hL,hRec⟩ := conditional_local_records hk hb hFc hF G hG hp hx h0 hw hQ hAmbient
  have hbank' : ∀ᵐ H ∂Q,(L H).start=pt 0 ∧ (L H).trace⊆closure half ∧ pole∉(L H).trace ∧
      ∃ t∈Ioc (0:ℝ) 1,translate (x:ℂ) ((L H).run t)∈p.side.opp.physicalRay ∧
        ∀ r∈Ico 0 t,translate (x:ℂ) ((L H).run r)∈half∪p.side.physicalRay := by
    rw [←hL.2] at hbank
    exact ae_of_ae_map hL.1 hbank
  filter_upwards [hbank',hRec] with H hL hA
  obtain ⟨hstart,htrace,hSimple,hArec⟩ := hA
  obtain ⟨hLstart,hLtrace,hLfin,t,ht,htbank,hbefore⟩ := hL
  exact bank_transfer hF hp.1 hx h0 hreadyB hw hstart htrace hSimple hLstart hLtrace hLfin hArec ht htbank hbefore

end IGBlueprint.Lib.N5_2
