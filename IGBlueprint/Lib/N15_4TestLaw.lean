import IGBlueprint.Lib.N15_4ActualLines
import IGBlueprint.Lib.N15_4HitEvent
import IGBlueprint.Lib.N15_4MapEvent
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N61_1F

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The actual physical test line has positive hit probability whenever
its recentered word does, by its genuine paired law. -/
theorem positive_actual_test {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x : ℝ} (hk : flowing k) {D : Steps} (hw : (D.word k x 0).ready)
    {H₀ : Ω → HField} {B : Ω → Curve} (hB : BoundaryLine k D x 0 P H₀ B)
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T)
    (hit : 0<chordal k (D.word k x 0) {c | ∃ t∈unitInterval,
      c.run t∈(translate x) ⁻¹' K ∧ c.run '' Icc 0 t⊆(translate x) ⁻¹' T}) :
    0<P {ω | ∃ t∈unitInterval,(B ω).run t∈K ∧ (B ω).run '' Icc 0 t⊆T} := by
  obtain ⟨h',-,hp⟩ := pathOf_boundary_all hk.1 hB
  have hl : P.map (fun ω=>(B ω).map (translate (-x)))=chordal k (D.word k x 0) := by
    rw [←N4_5ZT.paired_fst hk.1 hw.1,←hp.2,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp.1] <;> rfl
  have hm : AEMeasurable (fun ω=>(B ω).map (translate (-x))) P := hp.1.fst
  rw [←hl, Measure.map_apply_of_aemeasurable hm (measurable_hit_prefix (hK.preimage (continuous_translate _)) (hT.preimage (continuous_translate _)))] at hit
  convert hit using 1
  apply measure_congr
  have hsimple := ae_chordal_simple_ready hk hw
  rw [←hl] at hsimple
  have hs : ∀ᵐ ω ∂P, ((B ω).map (translate (-x))).Simple :=
    (ae_map_iff hm N4_5I.measurableSet_simple).1 hsimple
  filter_upwards [hs] with ω hs
  have hne : ¬((B ω).map (translate (-x))).trace.Subsingleton := fun h=>zero_ne_one
    (hs unitInterval.zero_mem unitInterval.one_mem (h (N9_8.run_mem_trace _ 0) (N9_8.run_mem_trace _ 1)))
  have he : ((B ω).map (translate (-x))).map (translate x)=B ω := by
    rw [N61_1.map_comp_curve (continuous_translate _) (continuous_translate _)]
    have he : translate (x:ℂ) ∘ translate (-(x:ℂ))=id := by
      funext z
      cases z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change pt (z+(-(x:ℂ))+(x:ℂ))=pt z
        congr 1
        ring
    rw [he,N61_1.map_id_curve]
  exact propext (he ▸ hit_map_iff (continuous_translate _) (N5_2L.translate_injective _) hne)

/-- A positive measure set covered almost surely by countably many events
has a member of positive measure. No measurability of the cover is needed. -/
theorem positive_countable_cover {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (hA : 0<P A) (B : ℕ→Set Ω) (h : ∀ᵐ ω ∂P,ω∈A → ∃ n,ω∈B n) :
    ∃ n,0<P (B n) := by
  by_contra! hn
  have hnull : P (⋃ n,B n)=0 := measure_iUnion_null fun n=>le_antisymm (hn n) bot_le
  have hAE := measure_eq_zero_iff_ae_notMem.1 hnull
  have hA' : ∀ᵐ ω ∂P,ω∉A := by
    filter_upwards [h,hAE] with ω hω hn' ha
    obtain ⟨n,hn⟩ := hω ha
    exact hn' (mem_iUnion.mpr ⟨n,hn⟩)
  exact hA.ne' (measure_eq_zero_iff_ae_notMem.2 hA')

end IGBlueprint.Lib.N15_4
