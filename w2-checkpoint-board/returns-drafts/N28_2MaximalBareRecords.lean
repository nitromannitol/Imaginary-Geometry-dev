import IGBlueprint.Lib.N28_2MaximalRecordCarrier
import IGBlueprint.Lib.N28_2SeparatedRecordLabels

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal N25Bank
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N29_1 PlaneTurn N28_3

/-- Fix the record-label rationalizations first. Every Borel test
that is full for the bare pair in each stopped record, even if it
uses the selected chart and transported physical seed list, then
holds on the actual maximal path-field observations simultaneously. -/
theorem maximal_bare_record_family {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good) (hk : flowing p.q)
    (h41 : N4_6.Launch41 p.q) {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hUnique : ∀ V, exitWindow V U →
      ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (z : ℕ→ℂ) (hz : ∀ j,8<(z j).im) (x : ℕ→ℝ)
    (hx : ∀ j,|x j|∈Ioo (3*(1:ℝ)/2) (2*1)) :
    ∃ c : ℕ→ℕ→ExteriorRecord→ℝ, (∀ j k,Measurable (c j k)) ∧
      ∃ q : ℕ→ℕ→ExteriorRecord→ℚ, (∀ j k,Measurable (q j k)) ∧
      ∃ D : ℕ→ℕ→Set ExteriorRecord, (∀ j k,MeasurableSet (D j k)) ∧
        (∀ j a,Tendsto (fun k=>c j k a) atTop (𝓝 1)) ∧
        (∀ j k a,0<c j k a ∧ 8<((c j k a:ℂ)*z j).im) ∧
        (∀ j a,a.2.2∈reciprocalRecordSet p.ρ →
          let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (z j) 1 (x j)
          o.valid → o.unforced → 3<|o.location (0:Fin 1)| → ∀ᶠ k in atTop,a∈D j k) ∧
        (∀ j k a,a∈D j k →
          let o := before a.2.2.w (RMk.headV a.2.2) p.ρ ((c j k a:ℂ)*z j) 1 (x j)
          o.valid ∧ o.unforced ∧ o.word.ready) ∧
        ∀ (B : ℚ→ℕ→ℕ→Set (ExteriorRecord×(Curve×Fld (hCap (2*1))))),
          (∀ s j k,MeasurableSet (B s j k)) →
          (∀ s j k a,a∈D j k → ∀ᵐ y∂unitRecordReference p.q .bare,(a,y)∈B s j k) →
          ∃ G : ∀ n : ℕ,ExitSeamSetup U (exhauster U (n+1)) (closure (points (exhauster U n))),
            ∀ᵐ y∂maximal p U m,∀ (n : ℕ) (s : ℚ) (j k : ℕ),
              let e := y.1 n
              let a := e.record p.ρ s
              let Z := (c j k a:ℂ)*z j
              let o := before a.2.2.w (RMk.headV a.2.2) p.ρ Z 1 (x j)
              let O := before (-e.U s) (-e.V s) p.ρ Z 1 (x j)
              (s:ℝ)≤e.exitTime (exhauster U n) → a∈D j k →
              (s:ℝ)+(o.time (e.inward s):ℝ)≤e.exitTime (exhauster U n) →
              1≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ →
              MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points (G n).A) →
              (a,(o.cut (e.inward s),recordCapRead p e s O (restrictDist (G n).A y.2)))∈B s j k := by
  choose c hc q hq D hD hlim hZ hReady hCover using fun j=>
    separated_record_labels p hp hk h41 (z j) (hz j) (x j) (hx j)
  refine ⟨c,hc,q,hq,D,hD,hlim,hZ,hCover,?_,?_⟩
  · intro j k a ha
    have h := hReady j k a ha
    exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩
  · intro B hB hFull
    let Z := fun (i : ℕ×ℕ) a=>(c i.1 i.2 a:ℂ)*z i.1
    let label := fun (i : ℕ×ℕ) a=>(if x i.1<0 then Side.right else Side.left,q i.1 i.2 a)
    have hZm (i : ℕ×ℕ) : Measurable (Z i) := (Complex.continuous_ofReal.measurable.comp (hc i.1 i.2)).mul_const _
    have hl (i : ℕ×ℕ) : Measurable (label i) := measurable_const.prodMk (hq i.1 i.2)
    have hR (i : ℕ×ℕ) (a : ExteriorRecord) (ha : a∈D i.1 i.2) :
        let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i.1)
        o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i.1) ∧
        o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ ∧ o.word.ready := by
      obtain ⟨hv,hu,hi,hw,hr,_⟩ := hReady i.1 i.2 a ha
      exact ⟨hv,hu,hi,hw,hr⟩
    have hFull' (s : ℚ) (i : ℕ×ℕ) : ∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D i.1 i.2 →
        ∀ᵐ y∂unitRecordReference p.q (Word.one (label i a).1 ((label i a).2:ℝ) p.ρ),(a,y)∈B s i.1 i.2 := by
      apply ae_of_all
      intro a ha
      obtain ⟨_,_,_,hw,_,he⟩ := hReady i.1 i.2 a ha
      rw [hw] at he
      exact he.1.ae_le (hFull s i.1 i.2 a ha)
    obtain ⟨G,hG⟩ := ae_maximal_varying_record_tests hh hp hU hUnique Z hZm (fun i a=>(hZ i.1 i.2 a).2)
      (fun i=>x i.1) label hl (fun i=>D i.1 i.2) (fun i=>hD i.1 i.2) hR
      (fun s i=>B s i.1 i.2) (fun s i=>hB s i.1 i.2) hFull'
    refine ⟨G,?_⟩
    filter_upwards [hG] with y hy n s j k hs hd hcap hhit hmap
    exact hy n s (j,k) hs hd hcap hhit hmap

end IGBlueprint.Lib.N28_2
