import IGBlueprint.Lib.N62_4ChartUniform
import IGBlueprint.Lib.N62_4HeldFarCarrier
import IGBlueprint.S62TerminalData

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw

/-- Choose the chart tests and both actual held far families simultaneously,
before any side, terminal weights, or comparison chart is selected. -/
theorem exists_held_chart_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    {A B : Ω→HeldStage} (ha : heldLaw k P A) (hb : heldLaw k P B) :
    ∃ G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve,
    ∃ S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve,
    ∃ E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside,
    ∃ U : Set (Word × (Curve × HField)),MeasurableSet U ∧
      (∀ p∈U,p.1.ready) ∧
      (∀ w,w.ready → ∀ᵐ z ∂paired k w,(w,z)∈U) ∧
      (∀ p∈U,∀ᵐ x ∂gauss,∀ i,(p.1,x)∈diskCodeValid ChartCodeGood primCode i →
        G i (openingWord p.1,E i (x,p.2.2))=S i (x,p.2.1)) ∧
      (∀ i x (L : Launch),L.valid (diskRadiiNest i) →
        EqOn (primCode x) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
        EqOn (fun z=>(logCode x z).im) L.arg (points (diskRadiiNest i).middle.inside) →
        (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
          Tendsto (fun u=>pt (primCode x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
        (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (x,c)=L.segment (diskRadiiNest i) c) ∧
          ∀ h,E i (x,h)=L.localField (diskRadiiNest i) k h) ∧
      (∀ᵐ ω ∂P,
        ((A ω).w.ready ∧ (A ω).X∈PathMeasurable.good ∧
          ((A ω).X.life=⊤ → N4_5I.Good (A ω).X.path) ∧
          FarProbeFamily k U (A ω).w (A ω).probes (A ω).X (A ω).h) ∧
        ((B ω).w.ready ∧ (B ω).X∈PathMeasurable.good ∧
          ((B ω).X.life=⊤ → N4_5I.Good (B ω).X.path) ∧
          FarProbeFamily k U (B ω).w (B ω).probes (B ω).X (B ω).h)) := by
  obtain ⟨G,S,E,U,hU,hReady,hFull,hTest,hCode⟩ := exists_chart_uniform hk.1 h41
  exact ⟨G,S,E,U,hU,hReady,hFull,hTest,hCode,
    (ae_held_far_carrier hk h41 ha hU hFull).and (ae_held_far_carrier hk h41 hb hU hFull)⟩

end IGBlueprint.Lib.N62_4
