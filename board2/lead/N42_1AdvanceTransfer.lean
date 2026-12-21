import IGBlueprint.Lib.N42_1AdvanceMix

/-! The fiberwise active conditional law descends to the actual
original probability space. The old live branch is restricted before
disintegration; the new live branch is restricted after the genuine
step. This preserves the same full newly disclosed record. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N42_1AdvanceTransfer

open N42_1OutwardCode N42_1RecordUpdate N42_1RecordReplay
open N42_1AdvanceMix N42_1AdvanceFiber

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- The old live conditional law and the actual ordered new record
give the new live conditional law. Replay and the next word order are
read on the actual preceding record; the only new branch is the real
finite step, not an independent launch. -/
theorem given_next_active {k : ℝ} (hk : ordinary k) (b : Steps) (u : BoundaryPlan)
    (hu : u.valid) {R : Ω→RecordCode} {G : Ω→HField} (hR : Measurable R) (hG : Measurable G)
    (hOld : Given P R G (fun r=>(decodeWord r.2.2.2.2.1).field k))
    (hLive : ∀ᵐ ω∂P,(R ω).2.2.2.2.2.1=false)
    (hReplay : ∀ᵐ r∂P.map R,r=replayList k b (N42_1ListCode.decode r.1))
    (hOrder : ∀ᵐ r∂P.map R,∀ i,u[r.2.1]?=some i→(N42_1EventRead.turnWord k i r).ordered)
    (hNextOrder : ∀ᵐ ω∂P,(newRecord k u (R ω,G ω)).2.2.2.2.2.1=false →
      (decodeWord (newRecord k u (R ω,G ω)).2.2.2.2.1).ordered) :
    let C := fun ω=>newRecord k u (R ω,G ω)
    let Q := P.restrict {ω | (C ω).2.2.2.2.2.1=false}
    Given Q C (fun ω=>newActive k u (R ω,G ω))
      (fun r=>(decodeWord r.2.2.2.2.1).field k) := by
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  let Z : Ω→RecordCode×HField := fun ω=>(R ω,G ω)
  let C := newRecord k u
  let A := newActive k u
  let S := {x : RecordCode×HField | (C x).2.2.2.2.2.1=false}
  have hZ : Measurable Z := hR.prodMk hG
  have hC : Measurable C := measurable_newRecord k u hu
  have hA : Measurable A := measurable_newActive k u hu
  have hS : MeasurableSet S := hC.snd.snd.snd.snd.snd.fst (measurableSet_singleton false)
  have hOrderS : MeasurableSet {x : RecordCode×HField |
      x∈S → (decodeWord (C x).2.2.2.2.1).ordered} := by
    have hOrd : MeasurableSet {x | (decodeWord (C x).2.2.2.2.1).ordered} :=
      (measurable_decodeWord.comp hC.snd.snd.snd.snd.fst) measurableSet_word_ordered
    have he : {x : RecordCode×HField | x∈S→(decodeWord (C x).2.2.2.2.1).ordered} =
        Sᶜ∪{x | (decodeWord (C x).2.2.2.2.1).ordered} := by ext x; simp;tauto
    rw [he]
    exact hS.compl.union hOrd
  obtain ⟨κ,hκ,hKe,hpair⟩ := N1_1.map_pair_eq_compProd hOld
  letI := hκ
  let μ := P.map R
  have hPair : P.map Z=μ ⊗ₘ κ := hpair
  have hOL : ∀ᵐ r∂μ,r.2.2.2.2.2.1=false :=
    (ae_map_iff hR.aemeasurable (measurable_snd.snd.snd.snd.snd.fst
      (measurableSet_singleton false))).2 hLive
  have hN : ∀ᵐ x∂μ ⊗ₘ κ,x∈S →
      (decodeWord (C x).2.2.2.2.1).ordered := by
    rw [←hPair]
    exact (ae_map_iff hZ.aemeasurable hOrderS).2 hNextOrder
  have hNF := (Measure.ae_compProd_iff hOrderS).1 hN
  obtain ⟨K,hK,hKlaw⟩ := exists_record_kernel k hk.1
  letI := hK
  have hmixed : Given ((μ ⊗ₘ κ).restrict S) C A K := by
    apply N42_1RestrictedMix.given_branch_mix hS hC hA K
    filter_upwards [hKe,hReplay,hOrder,hOL,hNF] with r hκr hr hw hl hn
    have hF := advance_fiber hk b u hu r hr hw hl
    change Given (((previous r).2.1.field k).restrict (Prod.mk r ⁻¹' S))
      (fun g=>C (r,g)) (fun g=>A (r,g)) _ at hF
    have hκeq : κ r=(previous r).2.1.field k := hκr
    rw [hκeq]
    apply N20_0.given_kernel_congr hF
    have hn' : ∀ᵐ g∂((previous r).2.1.field k).restrict (Prod.mk r ⁻¹' S),
        (decodeWord (C (r,g)).2.2.2.2.1).ordered := by
      rw [←hκeq]
      exact (ae_restrict_iff' (measurable_prodMk_left hS)).2 hn
    have hmap := (ae_map_iff (hC.comp measurable_prodMk_left).aemeasurable
      ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst) measurableSet_word_ordered)).2 hn'
    exact hmap.mono fun q hq=>(hKlaw q hq).symm
  let Q := P.restrict (Z ⁻¹' S)
  have hQ : Q.map Z=(μ ⊗ₘ κ).restrict S := by
    rw [←Measure.restrict_map hZ hS,hPair]
  rw [←hQ] at hmixed
  have hnew := N21_2.given_pullback hZ.aemeasurable K hmixed
  apply N20_0.given_kernel_congr hnew
  have hNQ : ∀ᵐ ω∂Q,(decodeWord (C (Z ω)).2.2.2.2.1).ordered :=
    (ae_restrict_iff' (hZ hS)).2 hNextOrder
  have hNmap := (ae_map_iff (hC.comp hZ).aemeasurable
    ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst) measurableSet_word_ordered)).2 hNQ
  exact hNmap.mono hKlaw

end IGBlueprint.Lib.N42_1AdvanceTransfer

#print axioms IGBlueprint.Lib.N42_1AdvanceTransfer.given_next_active
