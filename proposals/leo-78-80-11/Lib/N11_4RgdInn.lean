import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.AeFactor

/-! # Node 11.4: the path back of a gate is simple

`gate_inner`: at the first hit of a gate the chosen path back is almost surely simple (`Inner`); it is the cut of the chordal path. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Gate
open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N8_2Fin (Pre)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

attribute [local instance] PathMeasurable.sph_borel

theorem gate_inner {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) {Z : Set Sph} (hZ : IsClosed Z) (h0 : d.launch ∉ Z) :
    ∀ᵐ u ∂(((d.law k).restrict {c | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c}).map fun c => c.through Z), gateBack k d Z u ∈ Inner := by
  have hr := hd.1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hf : ContinuousOn d.f (closure half) := hd.2.1.2
  set K := closure half ∩ d.f ⁻¹' Z with hKd
  have hKc : IsClosed K := hf.preimage_isClosed_of_isClosed isClosed_closure hZ
  set S := setStop K with hSd
  have hS : S.Valid := setStop_valid hKc
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨t, ht⟩
    have h2 : c0.rep t = pt 0 := by rw [← IGBlueprint.Lib.N1_2.run_eq_rep]; exact c0_run t.2
    rw [h2] at ht
    exact h0 ht.2
  set F := mapOnTrace (closure half) d.f with hFd
  have hF : Measurable F := measurable_mapOnTrace hK hf
  have hmapF : ∀ c : Curve, c.trace ⊆ closure half → F c = c.map d.f := fun c hc => mapOnTrace_apply hc
  set μ0 := chordal k d.w with hμ0
  haveI := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
  have hQ : ∀ᵐ a ∂stageLaw k d.w, Facts d.w a → Rat d.w a → a ∈ ES S → S.cut a.path ∈ Inner := by
    refine Eventually.of_forall fun a hFa _ haE => ?_
    obtain ⟨htl, -, hseg, -⟩ := ES_spec hS haE
    exact hseg ▸ inner_segment (Pre.of_facts hFa) (Tm_pos hS hc0 haE) htl
  obtain ⟨L0, -, -, hae, -⟩ := prefix_core hk hr hS hc0 (Q := fun y => y ∈ Inner) hQ
  set ν := (μ0.restrict S.live).map S.cut with hνd
  have hνin : ∀ᵐ y ∂ν, y ∈ Inner := hae.mono fun y h => h.2
  have hback : Measurable (gateBack k d Z) ∧ ∀ᵐ y ∂ν, gateBack k d Z (F y) = y :=
    Classical.epsilon_spec (p := fun B : Curve → Curve => Measurable B ∧ ∀ᵐ y ∂gateCut k d Z, B (F y) = y)
      (exists_back hF (map_injOn hd) hνin)
  have h1 : ∀ᵐ c ∂μ0, c ∈ S.live → gateBack k d Z (F (S.cut c)) ∈ Inner := by
    refine (ae_restrict_iff' (measurableSet_live hS)).1 (ae_of_ae_map (p := fun y => gateBack k d Z (F y) ∈ Inner) hS.2.1.aemeasurable ?_)
    filter_upwards [hback.2, hνin] with y a b
    show gateBack k d Z (F y) ∈ Inner
    rw [a]; exact b
  have htr := IGBlueprint.Lib.N11_3Fin.ae_trace_half hk hr
  have hlaw : d.law k = μ0.map F := by
    refine Measure.map_congr ?_
    filter_upwards [htr] with c hc
    exact (hmapF c hc).symm
  have hthr : Measurable fun c : Curve => c.through Z := IGBlueprint.Lib.N37_3.measurable_through hZ
  have mS : MeasurableSet {c : Curve | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c} :=
    (hZ.measurableSet.preimage (IGBlueprint.Lib.N1_1.measurable_finish.comp hthr)).inter (measurableSet_eq_fun hthr measurable_id).compl
  rw [hlaw]
  haveI : IsFiniteMeasure (μ0.map F) := inferInstance
  refine AeFactor.ae_map_of_ae hthr ((ae_restrict_iff' mS).2 (AeFactor.ae_map_of_ae hF ?_))
  filter_upwards [h1, htr] with c hin hct
  rintro ⟨g1, g2⟩
  have htm := IGBlueprint.Lib.N11_3Fin.through_map hct hf hZ
  obtain ⟨t, ht⟩ := htm.2.2 (by rw [← hmapF c hct]; exact g1)
  have htrK : (c.through K).trace ⊆ closure half := by
    refine Subset.trans ?_ hct
    exact IGBlueprint.Lib.N30_1Subparts.trace_part_subset le_rfl
      (IGBlueprint.Lib.N15_4Fin.ft_mem K c).1 (IGBlueprint.Lib.N15_4Fin.ft_mem K c).2
  have e : (F c).through Z = F (S.cut c) := by
    rw [hmapF c hct]
    change (c.map d.f).through Z = F (c.through K)
    rw [hmapF _ htrK]
    exact htm.1
  have hlive : c ∈ S.live := ⟨⟨t, ht⟩, fun e2 => g2 (by rw [e, show S.cut c = c from e2])⟩
  show gateBack k d Z ((F c).through Z) ∈ Inner
  rw [e]
  exact hin hlive

end IGBlueprint.Lib.N11_4Gate
