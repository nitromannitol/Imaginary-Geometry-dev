import IGBlueprint.Lib.N63_6FinIch
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N64_3FinMea

/-!
# Node 63.6: measurability of the charts around an interior seed

`exists_fwd`: a measurable version of the image of a curve under a measurable family of maps. `exists_inv`: a measurable inverse of
the charts `cf o` on the unit disk (Lusin–Souslin). `fit_open`: the seeds for which a compact set is in the window of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **Images of curves under a measurable family of maps.** -/
theorem exists_fwd {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ} (hf : Measurable fun p : Ω × ℂ => f p.1 p.2) :
    ∃ S : Ω × Curve → Curve, Measurable S ∧ ∀ ω c, ContinuousOn (atInfinity (f ω)) c.trace →
      S (ω,c) = c.map (atInfinity (f ω)) := by
  classical
  let raw (p : Ω × Curve) (u : unitInterval) : Sph := atInfinity (f p.1) (p.2.rep u)
  have hraw (u : unitInterval) : Measurable fun p => raw p u := by
    have h1 : Measurable fun p : Ω × Curve => p.2.rep u :=
      (ContinuousMap.measurable_eval u).comp (CurveRepMeasurable.measurable_rep.comp measurable_snd)
    have h2 : (fun p => raw p u) = fun p : Ω × Curve =>
        if p.2.rep u = pole then pole else pt (f p.1 (value (p.2.rep u))) := by
      funext p
      show atInfinity (f p.1) (p.2.rep u) = _
      generalize p.2.rep u = x
      induction x using OnePoint.rec with
      | infty => exact (ite_eq_left rfl).symm
      | coe z => exact (ite_eq_right (OnePoint.coe_ne_infty z)).symm
    rw [h2]
    refine Measurable.ite (h1 (measurableSet_singleton _)) measurable_const ?_
    exact OnePoint.continuous_coe.measurable.comp (hf.comp (measurable_fst.prodMk (N1_1.measurable_value.comp h1)))
  obtain ⟨Q,hQ,hQc⟩ := N4_6ChartCode.exists_continuous_code (Ω := Ω × Curve) (X := unitInterval) (Y := Sph) hraw
  refine ⟨Curve.ofRaw ∘ Q, CurveBorel.continuous_ofRaw.measurable.comp hQ, fun ω c hc => ?_⟩
  have h1 : Continuous (raw (ω,c)) := hc.comp_continuous c.rep.continuous fun u => N17_2Chart.rep_mem_trace c u
  have h2 := hQc (ω,c) h1
  show Curve.ofRaw (Q (ω,c)) = _
  rw [N17_2Chart.map_eq (N9_8.isClosed_trace c).isCompact subset_rfl hc]
  congr 1
  ext u
  exact h2 u

end

theorem measurableSet_code : MeasurableSet ChartCodeGood := measurableSet_univGood

theorem measurable_cf : Measurable fun p : Smp × ℂ => cf p.1 p.2 := by
  have h1 : Measurable fun p : Smp × ℂ => primCode p.1.2 p.2 :=
    measurable_primCode.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).add h1

/-- The samples with a point of the unit disk. -/
def Dsk : Set (Smp × ℂ) := {p | p.1.2 ∈ ChartCodeGood ∧ p.2 ∈ ball (0:ℂ) 1}

theorem measurableSet_dsk : MeasurableSet Dsk :=
  (measurableSet_code.preimage (measurable_snd.comp measurable_fst)).inter (measurableSet_ball.preimage measurable_snd)

/-- **A measurable inverse of the charts.** -/
theorem exists_inv : ∃ (R : Smp × ℂ → ℂ) (D : Set (Smp × ℂ)), Measurable R ∧ MeasurableSet D ∧
    (∀ o v, o.2 ∈ ChartCodeGood → v ∈ ball (0:ℂ) 1 → (o, cf o v) ∈ D ∧ R (o, cf o v) = v) ∧
    ∀ o y, (o,y) ∈ D → ∃ v ∈ ball (0:ℂ) 1, cf o v = y := by
  let T : Smp × ℂ → Smp × ℂ := fun p => (p.1, cf p.1 p.2)
  have hT : Measurable T := measurable_fst.prodMk measurable_cf
  have hi : InjOn T Dsk := by
    rintro ⟨o, v⟩ ⟨h1, h2⟩ ⟨o', v'⟩ ⟨h3, h4⟩ h
    obtain rfl : o = o' := congrArg Prod.fst h
    exact Prod.ext rfl (cf_inj h1 h2 h4 (congrArg Prod.snd h))
  have hE : MeasurableEmbedding fun p : Dsk => T p := by
    refine ⟨injOn_iff_injective.1 hi, hT.comp measurable_subtype_coe, fun s hs => ?_⟩
    have hsm : MeasurableSet (((↑) : Dsk → Smp × ℂ) '' s) :=
      (MeasurableEmbedding.subtype_coe measurableSet_dsk).measurableSet_image.2 hs
    have h2 := hsm.image_of_measurable_injOn hT (hi.mono (Subtype.coe_image_subset _ _))
    rwa [← image_comp] at h2
  obtain ⟨R, hR, he⟩ := hE.exists_measurable_extend (g := fun p : Dsk => p.1.2) (measurable_snd.comp measurable_subtype_coe)
    fun _ => ⟨0⟩
  refine ⟨R, T '' Dsk, hR, measurableSet_dsk.image_of_measurable_injOn hT hi, fun o v h1 h2 => ⟨⟨(o,v), ⟨h1, h2⟩, rfl⟩, ?_⟩, ?_⟩
  · exact congrFun he ⟨(o,v), h1, h2⟩
  · rintro o y ⟨⟨o', v⟩, ⟨-, h2⟩, h⟩
    obtain rfl : o' = o := congrArg Prod.fst h
    exact ⟨v, h2, congrArg Prod.snd h⟩

/-- The seeds for which a compact set is in the window are open. -/
theorem fit_open {K : Set ℂ} (hK : IsCompact K) : IsOpen {u : ℂ | K ⊆ points (dw u)} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have h1 : ∀ v ∈ K, ∀ᶠ p : ℂ × ℂ in 𝓝 (u, v), 0 < p.2.im ∧ ‖af p.1 p.2‖ < 1 := fun v hv => by
    have hc : Continuous fun p : ℂ × ℂ => ‖af p.1 p.2‖ := by unfold af; fun_prop
    exact ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)).inter (isOpen_lt hc continuous_const)).mem_nhds
      (hu hv)
  exact hK.eventually_forall_of_forall_eventually h1

end IGBlueprint.Lib.N63_6Fin
