import IGBlueprint.Lib.N28_2EntranceRecordLaw
import IGBlueprint.Lib.N28_2RationalRecordLabels

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N29_1 N28_3

local instance : MeasurableSingletonClass Side := ⟨fun _=>trivial⟩
local instance : Countable Side := Function.Injective.countable
  (f:=fun s : Side=>match s with | .left=>false | .right=>true)
  (by intro s t h;cases s <;> cases t <;> simp_all)

/-- A single full-measure carrier tests every rationalized actual
opening at the given record stop. The predicates may be arbitrary
full-reference predicates, including continuation carriers whose
receiving charts are universally quantified. -/
theorem ae_entrance_rational_records {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    (z : ℂ) (hz : 8<z.im) (x : ℝ) (hx : |x|∈Ioo (3*(1:ℝ)/2) (2*1))
    (B : Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hB : ∀ i,(Word.one i.1 (i.2:ℝ) p.ρ).ready →
      ∀ᵐ y∂(paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),B i y) :
    ∃ c : ℕ→ExteriorRecord→ℝ, (∀ n,Measurable (c n)) ∧
      ∃ q : ℕ→ExteriorRecord→ℚ, (∀ n,Measurable (q n)) ∧
      ∃ D : ℕ→Set ExteriorRecord, (∀ n,MeasurableSet (D n)) ∧
        (∀ a,Tendsto (fun n=>c n a) atTop (𝓝 1)) ∧
        (∀ n a,0<c n a ∧ 8<((c n a:ℂ)*z).im) ∧
        ∀ᵐ ω∂entrance p,
          let a := ω.1.record p.ρ (τ ω.1)
          let r := ω.1.inward (τ ω.1)
          let h := ω.1.rechart p (τ ω.1) ω.2
          (∀ n,a∈D n →
            let O := before a.2.2.w (RMk.headV a.2.2) p.ρ ((c n a:ℂ)*z) 1 x
            let i : Side×ℚ := (if x<0 then .right else .left,q n a)
            O.valid ∧ O.unforced ∧ O.word=Word.one i.1 (i.2:ℝ) p.ρ ∧
              O.word.ready ∧ B i (O.cut r,O.anchored p h)) ∧
          (let o := before a.2.2.w (RMk.headV a.2.2) p.ρ z 1 x
           o.valid → o.unforced → |o.location (0:Fin 1)|∉Icc (3*(1:ℝ)/2) (2*1) →
           ∀ᶠ n in atTop,a∈D n) := by
  let P := entrance p
  let R := fun ω : PlanePair p=>ω.1.record p.ρ (τ ω.1)
  let Y := fun ω : PlanePair p=>(ω.1.inward (τ ω.1),ω.1.rechart p (τ ω.1) ω.2)
  let w := fun a : ExteriorRecord=>a.2.2.w
  let v := fun a : ExteriorRecord=>RMk.headV a.2.2
  have hw : Measurable w := RMk.measurable_cw.comp measurable_snd.snd
  have hv : Measurable v := RMk.measurable_headV.comp measurable_snd.snd
  obtain ⟨c,hc,q,hq,D,hD,hlim,hZ,hSite,hReady,hCover⟩ := rational_record_labels p hp w v hw hv z hz x hx
  let label := fun n a=>(if x<0 then Side.right else Side.left,q n a)
  have hlabel (n : ℕ) : Measurable (label n) := measurable_const.prodMk (hq n)
  let Z := fun n a=>(c n a:ℂ)*z
  have hZm (n : ℕ) : Measurable (Z n) := (Complex.continuous_ofReal.measurable.comp (hc n)).mul_const z
  obtain ⟨Q,hQ,hG⟩ := n24_1.1 p hp τ hτ
  have hword : ∀ᵐ a∂P.map R,a.2.2∈reciprocalRecordSet p.ρ := by
    have hm : MeasurableSet {a : ExteriorRecord|a.2.2∈reciprocalRecordSet p.ρ} :=
      (measurableSet_reciprocalRecordSet p.ρ).preimage measurable_snd.snd
    apply (ae_map_iff hQ.1 hm).2
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with ω hω
    exact initial_mem_reciprocalRecordSet (fun t=>(hω.2 t).1) p.ρ (τ ω.1)
  have hAll (n : ℕ) : ∀ᵐ ω∂P,R ω∈D n →
      let O := before (w (R ω)) (v (R ω)) p.ρ (Z n (R ω)) 1 x
      O.valid ∧ O.unforced ∧ O.word=Word.one (label n (R ω)).1 ((label n (R ω)).2:ℝ) p.ρ ∧
        O.word.ready ∧ B (label n (R ω)) (O.cut (Y ω).1,O.anchored p (Y ω).2) := by
    have hR := hword.mono fun a ha hd=>hReady n a hd (legal_reciprocalRecord hp.2 ha)
    obtain ⟨T,hT,hAC⟩ := entrance_variable_record_law hp hτ (Z n) (hZm n) (fun a=>(hZ n a).2)
      x (label n) (hlabel n) (hD n) (hR.mono fun a ha hd=>let h:=ha hd;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
    have hTest (i : Side×ℚ) : ∀ᵐ ω∂P,R ω∈D n → label n (R ω)=i →
        B i ((before (w (R ω)) (v (R ω)) p.ρ (Z n (R ω)) 1 x).cut (Y ω).1,
          (before (w (R ω)) (v (R ω)) p.ρ (Z n (R ω)) 1 x).anchored p (Y ω).2) := by
      by_cases hready : (Word.one i.1 (i.2:ℝ) p.ρ).ready
      · have hm : NullMeasurableSet {ω | R ω∈D n ∧ label n (R ω)=i} P :=
          hQ.1.nullMeasurableSet_preimage ((hD n).inter (hlabel n (measurableSet_singleton i)))
        have h := hAC.1 i
        have he := (ae_restrict_iff'₀ hm).1 (ae_of_ae_map h.2.1 (h.1.ae_le (hB i hready)))
        exact he.mono fun ω h hd hi=>h ⟨hd,hi⟩
      · filter_upwards [ae_of_ae_map hQ.1 hR] with ω h hd hi
        have hh := h hd
        exact False.elim (hready (by rw [←hi,←hh.2.2.2.1];exact hh.2.2.2.2))
    filter_upwards [ae_of_ae_map hQ.1 hR,ae_all_iff.2 hTest] with ω h ht hd
    obtain ⟨hh,hu,_,hw',hr⟩ := h hd
    exact ⟨hh,hu,hw',hr,ht (label n (R ω)) hd rfl⟩
  refine ⟨c,hc,q,hq,D,hD,hlim,hZ,?_⟩
  filter_upwards [ae_all_iff.2 hAll] with ω hω
  exact ⟨hω,hCover (R ω)⟩

end IGBlueprint.Lib.N28_2
