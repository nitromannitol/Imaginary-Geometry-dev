import IGBlueprint.Lib.N5_2ConditionalBank
import IGBlueprint.Lib.N5_2ClosingExclusion
import IGBlueprint.Lib.N5_2FiniteLocalLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3

/-- The conditional closing exclusion needs only the legal far genuine
total and the actual available seed. Earlier inadmissible readings
are allowed. -/
theorem conditional_closing {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    (G : (N : Fset) → Fld N.val.val.middle.inside → Curve)
    (hG : ∀ N : Fset,∀ B : Launch,B.valid N.val.val → (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N.val.val k B →
      ∀ᵐ H ∂B.word.field k,G N (B.localField N.val.val k H)=B.segment N.val.val (graphPath k B.word H))
    {c : Curve} {p : Pocket} (hp : p.eligible (b.word k u θ) c)
    (hxB : realPt (v-u)∈p.base)
    (hv : (b.word k v θ).ready) {e : ℝ} (he : p.exit=realPt e) (heJ : e+u∉b.changes)
    (hheight : -lam k<p.side.sign*(b.value (e+u)+θ*QuantumZipper.chiC k))
    {Q : Measure HField} [IsProbabilityMeasure Q] (hQ : PocketFields k (b.word k u θ) c Q)
    (hAmbient : ∀ᵐ H ∂Q,
      let H' := pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H
      let C := graphPath k (b.word k v θ) H'
      C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple ∧
      ∀ N : Fset,G N ((⟨b.word k v θ,id,fun _=>0⟩ : Launch).localField N.val.val k H')=
        (⟨b.word k v θ,id,fun _=>0⟩ : Launch).segment N.val.val C) :
    ∀ᵐ H ∂Q,
      let C := graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H)
      ¬ ∃ s∈unitInterval,translate ((v-u:ℝ):ℂ) (C.run s)=p.exit ∧
        ∀ r∈Ico 0 s,translate ((v-u:ℝ):ℂ) (C.run r)∉c.trace := by
  obtain ⟨_,⟨x,hx,rfl⟩,h0⟩ := hxB
  let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
  let w := d.word k x 0
  let L := fun H : HField=>graphPath k w (pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H))
  have hw := pocket_ready_of_ambient hk.1 hb hp.1 hx h0 hv
  obtain ⟨htot,hlegal⟩ := pocket_totals hk.1 hb hp.1 hx he heJ hheight
  obtain ⟨hL,hRec⟩ := conditional_local_records hk hb hFc hF G hG hp hx h0 hw hQ hAmbient
  have hNo : ∀ᵐ l ∂chordal k w,pole∉l.trace := by
    cases hs : p.side with
    | left => exact ae_noPole_of_right_total hk.1 hw (by simpa [hs,Side.opp] using htot) (by simpa [hs] using hlegal)
    | right => exact ae_noPole_of_left_total hk.1 hw (by simpa [hs,Side.opp] using htot) (by simpa [hs] using hlegal)
  have hlocal : ∀ᵐ l ∂chordal k w,l.start=pt 0 ∧ l.trace⊆closure half ∧ pole∉l.trace := by
    filter_upwards [N15_1.ae_start_ready hk.1 hw,N3_2.ae_trace hk.1 hw.1,hNo] with l h1 h2 h3
    exact ⟨h1,h2,h3⟩
  rw [←hL.2] at hlocal
  filter_upwards [ae_of_ae_map hL.1 hlocal,hRec] with H hloc hC
  exact closing_excluded_from_records hF hp.1 hx h0 hv hw hC.1 hC.2.1 hC.2.2.1 hloc.1 hloc.2.1 hloc.2.2 hC.2.2.2

end IGBlueprint.Lib.N5_2
