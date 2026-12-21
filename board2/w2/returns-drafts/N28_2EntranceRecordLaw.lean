import IGBlueprint.Lib.N28_2EntranceRegularFibers
import IGBlueprint.Lib.N28_3EntranceBank
import IGBlueprint.S27Order

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1 N28_3

/-- The original 24.1 conditional statement, at any finite actual
record stop, gives the countable rational-reference absolute
continuity of the jointly Borel actual cap observation. The target
and the reference label are chosen from the original marked past. -/
theorem entrance_variable_record_law {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    (z : ExteriorRecord→ℂ) (hz : Measurable z) (hzim : ∀ a,8<(z a).im)
    (x : ℝ) (label : ExteriorRecord→Side×ℚ) (hlabel : Measurable label)
    {D : Set ExteriorRecord} (hD : MeasurableSet D)
    (hReady : ∀ᵐ a∂(entrance p).map (fun x=>x.1.record p.ρ (τ x.1)),a∈D →
      let o := PlaneTurn.before a.2.2.w (RMk.headV a.2.2) p.ρ (z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ) :
    ∃ T : ExteriorRecord×(Radial×ModField punctured p.r)→Curve×Fld (hCap (2*1)),Measurable T ∧
      (∀ i : Side×ℚ,
        let R := fun x : PlanePair p=>x.1.record p.ρ (τ x.1)
        let Y := fun x : PlanePair p=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2)
        let P' := (entrance p).restrict {ω | R ω∈D ∧ label (R ω)=i}
        let O := fun ω=>PlaneTurn.before (R ω).2.2.w (RMk.headV (R ω).2.2) p.ρ (z (R ω)) 1 x
        let A := fun ω=>((O ω).cut (Y ω).1,(O ω).anchored p (Y ω).2)
        let L := (paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
          (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2))
        P'.map A≪L ∧ AEMeasurable A P' ∧ A=ᵐ[P'] (fun ω=>T (R ω,Y ω))) ∧
      ∀ B : Set (ExteriorRecord×(Curve×Fld (hCap (2*1)))), MeasurableSet B →
        (∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ (τ ω.1)),a∈D →
          ∀ᵐ y∂(paired p.q (Word.one (label a).1 ((label a).2:ℝ) p.ρ)).map
            (fun y=>(y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),(a,y)∈B) →
        ∀ᵐ ω∂entrance p,
          let a := ω.1.record p.ρ (τ ω.1)
          a∈D → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (z a) 1 x
          (a,(o.cut (ω.1.inward (τ ω.1)),o.anchored p (ω.1.rechart p (τ ω.1) ω.2)))∈B := by
  let P := entrance p
  let R := fun x : PlanePair p=>x.1.record p.ρ (τ x.1)
  let Y := fun x : PlanePair p=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2)
  haveI : IsProbabilityMeasure P := N24_5.isProb_entrance hp
  obtain ⟨Q,hQ,hgraph⟩ := n24_1.1 p hp τ hτ
  have hreg := entrance_regular_fibers hp hτ hQ
  have hword : ∀ᵐ a∂P.map R,a.2.2 ∈ reciprocalRecordSet p.ρ := by
    have hm : MeasurableSet {a : ExteriorRecord | a.2.2∈reciprocalRecordSet p.ρ} :=
      (measurableSet_reciprocalRecordSet p.ρ).preimage measurable_snd.snd
    apply (ae_map_iff hQ.1 hm).2
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with ω hω
    exact initial_mem_reciprocalRecordSet (fun t=>(hω.2 t).1) p.ρ (τ ω.1)
  have hG : ∀ᵐ a∂P.map R,a∈D →
      let o := PlaneTurn.before a.2.2.w (RMk.headV a.2.2) p.ρ (z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.planeGraph p (Q a) ∧
      ∀ᵐ y∂Q a,y.1.valid ∧ y.1.life=⊤ ∧ Continuous y.1.W ∧ y.1.tip 0=cis a.2.2.w := by
    filter_upwards [hReady,hword,hreg,hgraph] with a ha hw hr hg hd
    obtain ⟨hv,hu,hi,hl⟩ := ha hd
    exact ⟨hv,hu,hi,hl,hg _ (reciprocalRecordSet_word hw).symm hv hu,hr⟩
  have hActual : ∀ᵐ ω∂P,(Y ω).1.valid ∧ (Y ω).1.life=⊤ ∧ Continuous (Y ω).1.W ∧
      (Y ω).1.tip 0=cis (R ω).2.2.w := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸
      (N24_5.planeLaw_rayLaw hp).2.1)] with ω hw
    exact (inward_record_regular hw.1 hw.2.1 (τ ω.1)).2
  obtain ⟨T,hT,hAC⟩ := variable_record_reference hp hQ
    (fun a=>a.2.2.w) (fun a=>RMk.headV a.2.2) z x
    (RMk.measurable_cw.comp measurable_snd.snd) hz hzim label hlabel hD hActual hG
  exact ⟨T,hT,hAC⟩

end IGBlueprint.Lib.N28_2
