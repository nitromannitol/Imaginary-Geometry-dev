import IGBlueprint.Lib.N28_2VariableOpeningRead
import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N4_6ChartCode
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1 N21_3 PlaneTurn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The chart arising from a normalized stopped record is Borel in
that record, including a compact image code for every interior
observation. The trace part of the original record determines the
reciprocal inverse, without retaining the integer turn. -/
theorem exists_record_physical_chart {p : Seed} (s : ℝ)
    (Z : ExteriorRecord→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im) (x : ℝ) :
    ∃ F : ExteriorRecord→ℂ→ℂ, ∃ b : ExteriorRecord→ℂ→ℝ,
      Measurable F ∧ Measurable b ∧
      ∀ e : PlaneRay,e.generated →
        let a := e.record p.ρ s
        let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
        EqOn (F a) (localCoord (e.inv s)∘o.f) (points (hCap (2*1))) ∧
        EqOn (b a) (fun z=>o.correction p.q p.b z-e.chartTerm p s ((localCoord (e.inv s)∘o.f) z))
          (points (hCap (2*1))) := by
  obtain ⟨F₀,B₀,hF₀,hB₀,hcausal,hEq⟩ := N29_2.exists_measurable_exteriorCorrection_from_trace p s
  let S := {a : ExteriorRecord // ∃ e : PlaneRay,e.generated ∧ a=e.record p.ρ s}
  let η (a : S) : ℝ→ℂ := fun t=>(a.1.2.1 t).2.2
  have hη : Measurable η := Measurable.of_eval fun t=>measurable_snd.snd.comp
    ((measurable_pi_apply t).comp (measurable_snd.fst.comp measurable_subtype_coe))
  have hTrace (a : S) {e : PlaneRay} (he : a.1=e.record p.ρ s) : EqOn (η a) e.η (Iic s) := by
    intro t ht
    simp [η,he,PlaneRay.record,PlaneRay.past,min_eq_left ht]
  let P := points punctured
  have hData (a : S) : ContinuousOn (F₀ (η a)) P ∧ ContinuousOn (B₀ (η a)) P := by
    obtain ⟨e,he,ha⟩ := a.2
    have h := hcausal (η a) e.η (hTrace a ha)
    obtain ⟨hF,hB⟩ := hEq e he
    rw [h.1,h.2]
    have hf := (N24_5Ray.atTip_of_generated he s).1
    have hg := isConformalBijection_chart hf
    have hCon := hg.1.continuousOn
    have hm : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
      rw [points_punctured,←exterior_eq hf]
      exact fun u hu=>⟨u,hu,rfl⟩
    rw [←points_punctured] at hCon
    exact ⟨hCon.congr hF,((continuousOn_chartTerm hf p).comp hCon hm).neg.congr hB⟩
  have hFm : Measurable (fun y : P×S=>F₀ (η y.2) y.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a=>continuousOn_iff_continuous_restrict.1 (hData a).1)
      (fun u=>(measurable_pi_apply (u:ℂ)).comp (hF₀.comp hη))
  have hBm : Measurable (fun y : P×S=>B₀ (η y.2) y.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a=>continuousOn_iff_continuous_restrict.1 (hData a).2)
      (fun u=>(measurable_pi_apply (u:ℂ)).comp (hB₀.comp hη))
  let o := fun a : S=>before a.1.2.2.w (RMk.headV a.1.2.2) p.ρ (Z a.1) 1 x
  let V := points (hCap (2*1))
  have hO (a : S) := opening_chart a.1.2.2.w (RMk.headV a.1.2.2) p.ρ (Z a.1) 1 x one_pos (by simpa using hZim a.1)
  have hw : Measurable fun a : S=>a.1.2.2.w := RMk.measurable_cw.comp (measurable_snd.snd.comp measurable_subtype_coe)
  have hZ' := hZ.comp (measurable_subtype_coe : Measurable (Subtype.val : S→ExteriorRecord))
  obtain ⟨hof,hob⟩ := measurable_variable_opening_evaluations p
    (fun a : S=>a.1.2.2.w) (fun a=>RMk.headV a.1.2.2) (Z∘Subtype.val) x hw hZ' (fun a=>hZim a.1)
  let f (u : V) (a : S) : P := ⟨(o a).f u,(hO a).2.2 u.2⟩
  let F (a : S) (u : V) := F₀ (η a) (f u a)
  let b (a : S) (u : V) := (o a).correction p.q p.b u+B₀ (η a) (f u a)
  have hF : Measurable F := Measurable.of_eval fun u=>hFm.comp ((hof u u.2).subtype_mk.prodMk measurable_id)
  have hb : Measurable b := Measurable.of_eval fun u=>(hob u u.2).add (hBm.comp ((hof u u.2).subtype_mk.prodMk measurable_id))
  choose F' hF' hFext using fun u : V=>((measurable_pi_apply u).comp hF).exists_eq_measurable_comp
    (f:=(Subtype.val : S→ExteriorRecord))
  choose b' hb' hbext using fun u : V=>((measurable_pi_apply u).comp hb).exists_eq_measurable_comp
    (f:=(Subtype.val : S→ExteriorRecord))
  let F'' (a : ExteriorRecord) (u : ℂ) := if hu : u∈V then F' ⟨u,hu⟩ a else 0
  let b'' (a : ExteriorRecord) (u : ℂ) := if hu : u∈V then b' ⟨u,hu⟩ a else 0
  have hF'' : Measurable F'' := Measurable.of_eval fun u=>by
    by_cases hu : u∈V
    · simpa [F'',hu] using hF' (⟨u,hu⟩ : V)
    · simpa [F'',hu] using (measurable_const : Measurable fun _ : ExteriorRecord=>(0:ℂ))
  have hb'' : Measurable b'' := Measurable.of_eval fun u=>by
    by_cases hu : u∈V
    · simpa [b'',hu] using hb' (⟨u,hu⟩ : V)
    · simpa [b'',hu] using (measurable_const : Measurable fun _ : ExteriorRecord=>(0:ℝ))
  refine ⟨F'',b'',hF'',hb'',fun e he=>?_⟩
  let a : S := ⟨e.record p.ρ s,⟨e,he,rfl⟩⟩
  have h := hcausal (η a) e.η (hTrace a rfl)
  obtain ⟨hFe,hBe⟩ := hEq e he
  constructor
  · intro u hu
    change F'' a.1 u=_
    simp only [F'',dif_pos hu]
    rw [←congrFun (hFext ⟨u,hu⟩) a]
    change F₀ (η a) ((o a).f u)=_
    rw [h.1,hFe ((hO a).2.2 hu)]
    rfl
  · intro u hu
    change b'' a.1 u=_
    simp only [b'',dif_pos hu]
    rw [←congrFun (hbext ⟨u,hu⟩) a]
    change (o a).correction p.q p.b u+B₀ (η a) ((o a).f u)=_
    rw [h.2,hBe ((hO a).2.2 hu)]
    rfl

/-- A compact interior part of the actual cap curve has a Borel
physical image. This read uses only the selected chart code and
the original normalized path, with exact directed parametrization. -/
theorem exists_interior_curve_read {X : Type*} [MeasurableSpace X]
    (F : X→ℂ→ℂ) (hF : Measurable F) {K : Set Sph} (hK : IsCompact K) (a₀ : K)
    (hfinite : pole∉K) :
    ∃ R : X×Curve→Curve,Measurable R ∧ ∀ a c,
      ContinuousOn (F a) (value '' K) → c.trace⊆K →
      R (a,c)=c.map (pt∘F a∘value) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  letI : Nonempty K := ⟨a₀⟩
  obtain ⟨G,hG,hGe⟩ := N4_6ChartCode.exists_continuous_code
    (F:=fun a (z : K)=>pt (F a (value z))) fun z=>
      OnePoint.continuous_coe.measurable.comp ((measurable_pi_apply (value z)).comp hF)
  let R := fun y : X×Curve=>Curve.ofRaw (N4_6RandomMap.rawImage (G y.1) y.2)
  have hR : Measurable R := CurveBorel.continuous_ofRaw.measurable.comp
    ((N4_6RandomMap.measurable_rawImage hK a₀).comp ((hG.comp measurable_fst).prodMk measurable_snd))
  refine ⟨R,hR,fun a c hcont hsub=>?_⟩
  have hv : ContinuousOn value K := fun z hz=>(N4_5.continuousAt_value (fun h=>hfinite (h ▸ hz))).continuousWithinAt
  have hchart : ContinuousOn (pt∘F a∘value) K := OnePoint.continuous_coe.continuousOn.comp
    (hcont.comp hv (fun z hz=>mem_image_of_mem _ hz)) (fun _ _=>mem_univ _)
  exact N4_6RandomMap.rawImage_eq hK hchart (hGe a (continuousOn_iff_continuous_restrict.1 hchart)) hsub

end IGBlueprint.Lib.N28_2
