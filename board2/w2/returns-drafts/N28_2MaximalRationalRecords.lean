import IGBlueprint.Lib.N28_2MaximalRecordCarrier
import IGBlueprint.Lib.N28_2RationalRecordLabels

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal N25Bank
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N29_1 PlaneTurn N28_3

/-- The countable rationalizations may be chosen before sampling
any maximal ray, and the same family applies at all compact exits
and rational times. A fixed countable collection of optical targets
and either eligible anchor is enough. -/
theorem ae_maximal_rational_records {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hUnique : ∀ V, exitWindow V U →
      ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (z : ℕ→ℂ) (hz : ∀ j,8<(z j).im) (x : ℕ→ℝ)
    (hx : ∀ j,|x j|∈Ioo (3*(1:ℝ)/2) (2*1))
    (B : Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hB : ∀ i,(Word.one i.1 (i.2:ℝ) p.ρ).ready →
      ∀ᵐ y∂(paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),B i y) :
    ∃ c : ℕ→ℕ→ExteriorRecord→ℝ, (∀ j k,Measurable (c j k)) ∧
      ∃ q : ℕ→ℕ→ExteriorRecord→ℚ, (∀ j k,Measurable (q j k)) ∧
      ∃ D : ℕ→ℕ→Set ExteriorRecord, (∀ j k,MeasurableSet (D j k)) ∧
        (∀ j a,Tendsto (fun k=>c j k a) atTop (𝓝 1)) ∧
        (∀ j k a,0<c j k a ∧ 8<((c j k a:ℂ)*z j).im) ∧
        (∀ j a,a.2.2∈reciprocalRecordSet p.ρ →
          let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (z j) 1 (x j)
          o.valid → o.unforced → |o.location (0:Fin 1)|∉Icc (3*(1:ℝ)/2) (2*1) →
          ∀ᶠ k in atTop,a∈D j k) ∧
        ∃ G : ∀ n : ℕ,ExitSeamSetup U (exhauster U (n+1)) (closure (points (exhauster U n))),
          ∀ᵐ y∂maximal p U m,∀ (n : ℕ) (s : ℚ) (j k : ℕ),
            let e := y.1 n
            let a := e.record p.ρ s
            let Z := (c j k a:ℂ)*z j
            let o := before a.2.2.w (RMk.headV a.2.2) p.ρ Z 1 (x j)
            let O := before (-e.U s) (-e.V s) p.ρ Z 1 (x j)
            let i : Side×ℚ := (if x j<0 then .right else .left,q j k a)
            (s:ℝ)≤e.exitTime (exhauster U n) → a∈D j k →
            (s:ℝ)+(o.time (e.inward s):ℝ)≤e.exitTime (exhauster U n) →
            1≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ →
            MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points (G n).A) →
            o.valid ∧ o.unforced ∧ o.word=Word.one i.1 (i.2:ℝ) p.ρ ∧ o.word.ready ∧
              B i (o.cut (e.inward s),recordCapRead p e s O (restrictDist (G n).A y.2)) := by
  let w := fun a : ExteriorRecord=>a.2.2.w
  let v := fun a : ExteriorRecord=>RMk.headV a.2.2
  have hw : Measurable w := RMk.measurable_cw.comp measurable_snd.snd
  have hv : Measurable v := RMk.measurable_headV.comp measurable_snd.snd
  choose c hc q hq E hE hlim hZ hSite hReady hCover using fun j=>
    rational_record_labels p hp w v hw hv (z j) (hz j) (x j) (hx j)
  let D := fun j k=>E j k∩{a : ExteriorRecord|a.2.2∈reciprocalRecordSet p.ρ}
  have hD (j k : ℕ) : MeasurableSet (D j k) := (hE j k).inter
    ((measurableSet_reciprocalRecordSet p.ρ).preimage measurable_snd.snd)
  let Z := fun (i : ℕ×ℕ) a=>(c i.1 i.2 a:ℂ)*z i.1
  let label := fun (i : ℕ×ℕ) a=>(if x i.1<0 then Side.right else Side.left,q i.1 i.2 a)
  have hZm (i : ℕ×ℕ) : Measurable (Z i) := (Complex.continuous_ofReal.measurable.comp (hc i.1 i.2)).mul_const _
  have hl (i : ℕ×ℕ) : Measurable (label i) := measurable_const.prodMk (hq i.1 i.2)
  have hR (i : ℕ×ℕ) (a : ExteriorRecord) (ha : a∈D i.1 i.2) :=
    hReady i.1 i.2 a ha.1 (legal_reciprocalRecord hp.2 ha.2)
  obtain ⟨G,hG⟩ := ae_maximal_fixed_record_tests hh hp hU hUnique Z hZm
    (fun i a=>(hZ i.1 i.2 a).2) (fun i=>x i.1) label hl (fun i=>D i.1 i.2)
    (fun i=>hD i.1 i.2) hR (fun _=>B) (fun _=>hB)
  refine ⟨c,hc,q,hq,D,hD,hlim,hZ,?_,G,?_⟩
  · intro j a ha hv hu hroom
    exact (hCover j a hv hu hroom).mono fun k hk=>⟨hk,ha⟩
  · filter_upwards [hG] with y hy n s j k hs hd ht hhitmap hmap
    obtain ⟨hv,hu,_,hw,hr⟩ := hR (j,k) _ hd
    exact ⟨hv,hu,hw,hr,hy n s (j,k) hs hd ht hhitmap hmap⟩

end IGBlueprint.Lib.N28_2
