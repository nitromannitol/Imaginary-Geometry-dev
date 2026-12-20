import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N5_2PhysicalCapFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2

/-- The fixed countable physical family simultaneously compares the actual
ambient field graph with the local chart graph under its conditional law. -/
theorem conditional_records {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    {k : ℝ} (hk : 0<k) {w v : Word} (hv : v.ready)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (G : (N : Fset)→Fld N.val.val.middle.inside→Curve)
    (hG : ∀ N : Fset,∀ A : Launch,A.valid N.val.val → (⟨w,id,fun _=>0⟩ : Launch).matchesOn N.val.val k A →
      ∀ᵐ H ∂A.word.field k,G N (A.localField N.val.val k H)=A.segment N.val.val (graphPath k A.word H))
    {H₀ Hloc : Ω→HField} (hloc : HasLawOn Q Hloc (v.field k)) {C : Ω→Curve}
    (hAmbient : ∀ᵐ ω ∂Q,∀ N : Fset,G N ((⟨w,id,fun _=>0⟩ : Launch).localField N.val.val k (H₀ ω))=
      (⟨w,id,fun _=>0⟩ : Launch).segment N.val.val (C ω))
    (safe : Fset→Prop) (A : Fset→Launch) (hwA : ∀ N,(A N).word=v)
    (hA : ∀ N,safe N → (A N).valid N.val.val ∧ (⟨w,id,fun _=>0⟩ : Launch).matchesOn N.val.val k (A N) ∧
      ∀ ω,(A N).localField N.val.val k (Hloc ω)=(⟨w,id,fun _=>0⟩ : Launch).localField N.val.val k (H₀ ω)) :
    let L := fun ω=>graphPath k v (Hloc ω)
    HasLawOn Q L (chordal k v) ∧ ∀ᵐ ω ∂Q,∀ N : Fset,safe N →
      (⟨w,id,fun _=>0⟩ : Launch).segment N.val.val (C ω)=(A N).segment N.val.val (L ω) := by
  intro L
  have hL : HasLawOn Q L (chordal k v) := by
    have h := N5_4.hasLawOn_graphPath hk hv.1
    have hm := (N5_4.fieldGraph_graphPath hk hv.1).1
    refine ⟨hm.comp_aemeasurable hloc.1,?_⟩
    change Q.map (graphPath k v ∘ Hloc)=_
    rw [←AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hloc.1,hloc.2,h.2]
  letI : Countable Fset := hFc.to_subtype
  have hRec (N : Fset) : ∀ᵐ ω ∂Q,safe N → G N ((A N).localField N.val.val k (Hloc ω))=(A N).segment N.val.val (L ω) := by
    by_cases hs : safe N
    · obtain ⟨hvalid,hmatch,-⟩ := hA N hs
      have h := hG N (A N) hvalid hmatch
      rw [hwA N,←hloc.2] at h
      exact (ae_of_ae_map hloc.1 h).mono fun ω hω _=>hω
    · exact Eventually.of_forall fun ω hs'=>False.elim (hs hs')
  refine ⟨hL,?_⟩
  filter_upwards [hAmbient,ae_all_iff.mpr hRec] with ω hamb hrec N hs
  exact (hamb N).symm.trans ((congrArg (G N) ((hA N hs).2.2 ω)).symm.trans (hrec N hs))

end IGBlueprint.Lib.N15_4
