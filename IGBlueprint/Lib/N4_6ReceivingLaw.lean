import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N4_6Receiving

/-! A countable family of randomly selected receiving charts admits the
same reference field graph at actual stopped-law samples. The candidate
charts are read from the stopped sigma algebra, and correctness is imposed
only on the genuine geometrically valid launches. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6ReceivingLaw

open IGBlueprint IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving
open IGBlueprint.Lib.N4_6ReceivingCode IGBlueprint.Lib.N4_1
open QuantumZipper (H Hbar)

/-- Exact conditional receiving graph agreement, simultaneously for a
countable collection of past-readable chart families. -/
theorem ae_receiving_code_agreement {k : ℝ} (hk : 0 < k) {nL nR : ℕ}
    {Ω Y ι : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Countable ι]
    [TopologicalSpace Y] [SecondCountableTopology Y] [T1Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {m : ι → MeasurableSpace Ω} (R : ∀ i, Restart k nL nR (m i) P)
    (d : ι → Ω → Y) (hd : ∀ i, Measurable[m i] (d i))
    (N : ι → Nest) (hN : ∀ i, (N i).valid) (A : ι → Launch)
    (G : ∀ i, Fld (N i).middle.inside → Curve)
    (hGm : ∀ i, Measurable (G i))
    (hG : ∀ i (L : Launch), L.valid (N i) → (A i).matchesOn (N i) k L →
      ∀ᵐ z ∂paired k L.word, G i (L.localField (N i) k z.2) = L.segment (N i) z.1)
    (F : ι → Y → ℂ → ℂ) (arg : ι → Y → ℂ → ℝ)
    (hF : ∀ i, Measurable fun p : Y × ℂ => F i p.1 p.2)
    (harg : ∀ i, Measurable fun p : Y × ℂ => arg i p.1 p.2) :
    ∀ᵐ ω ∂P, ∀ i (L : Launch), ω ∈ (R i).F → L.word = (R i).u ω →
      L.valid (N i) → (A i).matchesOn (N i) k L →
      EqOn (F i (d i ω)) (localCoord L.embed) (points (N i).middle.inside) →
      EqOn (arg i (d i ω)) L.arg (points (N i).middle.inside) →
      (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ Hbar ∧
        Tendsto (fun w => pt (F i (d i ω) w)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      G i (L.localField (N i) k ((R i).Y ω).2) = L.segment (N i) ((R i).Y ω).1 := by
  choose S E hSm hEm hE using fun i => exists_receiving_code (hN i) k (hF i) (harg i)
  let D (i : ι) : Set (Y × (Curve × HField)) := {p |
    p.2.1.start = pt 0 ∧ p.2.1.trace ⊆ closure half ∧
      G i (E i (p.1,p.2.2)) = S i (p.1,p.2.1)}
  have hD (i : ι) : MeasurableSet (D i) := by
    have hgeom : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
      (N4_3Start.measurableSet_start (pt 0)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have heq : MeasurableSet {p : Y × (Curve × HField) | G i (E i (p.1,p.2.2)) = S i (p.1,p.2.1)} :=
      measurableSet_eq_fun ((hGm i).comp ((hEm i).comp (measurable_fst.prodMk measurable_snd.snd)))
        ((hSm i).comp (measurable_fst.prodMk measurable_snd.fst))
    simpa only [D,preimage_setOf_eq,← setOf_and,and_assoc] using (measurable_snd.fst hgeom).inter heq
  filter_upwards [ae_receiving_tests R d hd D hD] with ω hω
  intro i L hstop hword hL hmatch hF' harg' hlim
  obtain ⟨hSeg,hField⟩ := hE i (d i ω) L hL hF' harg' hlim
  have hfull : ∀ᵐ z ∂paired k ((R i).u ω), (d i ω,z) ∈ D i := by
    rw [← hword]
    filter_upwards [ae_paired_geom hk hL.1.1,hG i L hL hmatch] with z hz hgz
    refine ⟨hz.1,hz.2,?_⟩
    rw [hSeg z.1 hz.1 hz.2,hField z.2]
    exact hgz
  have hu : ((R i).u ω).ordered := hword ▸ hL.1.1
  obtain ⟨hc,ht,heq⟩ := hω i hstop hu hfull
  rw [← hField ((R i).Y ω).2,← hSeg ((R i).Y ω).1 hc ht]
  exact heq

end IGBlueprint.Lib.N4_6ReceivingLaw
