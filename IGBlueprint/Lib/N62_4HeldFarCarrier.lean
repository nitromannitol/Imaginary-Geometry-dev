import IGBlueprint.Lib.N62_4FarFamilyLaw
import IGBlueprint.Lib.N62_4GoodTerminal
import IGBlueprint.Lib.N62_4ReadyCarrier

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

/-- The separately held conditional experiment supplies its ready word,
the raw path identification and all far probe tests on one common event. -/
theorem ae_held_far_carrier {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    {w : Ω→Word} {xs : Ω→ℕ→ℝ} {a : Ω→Stage} {h : Ω→HField}
    (hD : Conditional P (fun x=>(w x,xs x)) (fun x=>(a x,h x))
      (fun b J=>b.1.ready ∧ J≪coupled k b.1))
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z ∂paired k u,(u,z)∈E) :
    ∀ᵐ x ∂P,(w x).ready ∧ a x∈PathMeasurable.good ∧
      ((a x).life=⊤ → N4_5I.Good (a x).path) ∧
      FarProbeFamily k E (w x) (xs x) (a x) (h x) := by
  have hready : ∀ᵐ x ∂P,(w x).ready := by
    apply N1_1.ae_of_conditional hD (show MeasurableSet {p : (Word × (ℕ→ℝ)) × (Stage × HField) | p.1.1.ready} from
      measurable_fst.fst measurableSet_ready_word)
    intro b J hJ
    exact ae_of_all _ fun _=>hJ.1
  have hgood : ∀ᵐ x ∂P,a x∈PathMeasurable.good := by
    apply N1_1.ae_of_conditional hD (show MeasurableSet {p : (Word × (ℕ→ℝ)) × (Stage × HField) | p.2.1∈PathMeasurable.good} from
      measurable_snd.fst PathMeasurable.measurableSet_good)
    intro b J hJ
    exact hJ.2.ae_le ((N4_1.ae_good2 hk.1 hJ.1.1).mono fun z hz=>hz.1)
  filter_upwards [hready,hgood,ae_held_good_terminal ⟨hk.1,hk.2.le⟩ hD,
    ae_held_far_family hk h41 hD hE hfull] with x hw hg hG hF
  exact ⟨hw,hg,hG,hF⟩

end IGBlueprint.Lib.N62_4
