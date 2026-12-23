import IGBlueprint.Lib.N19_3FinGlue
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 19.3: the coupling for one arc

`pair_couple`: couplings of the two pieces give a coupling of the joined paths at the next level. `kid_couple`: the
coupling of a piece from the coupling of the chords of its word and of the mate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.CoupledOn (CoupledOn)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N17_2Raw (E32)
open IGBlueprint.Lib.N17_1Fin (Meet)
open IGBlueprint.Lib.N19_1Rep (ccl ae_inChart inChart_comp maps_chart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {K ε : ℝ} {m : ℕ} {G H h : SphereMap} {u u' : Word}

/-- The reversed image of a path. -/
def backK (H : SphereMap) (c : Curve) : Curve := (mapK H c).rev

theorem measurable_backK (hH : ContinuousOn H cl) : Measurable (backK H) :=
  N17_2Rev.continuous_rev.measurable.comp (measurable_mapK hH)

/-- Products of couplings. -/
theorem coupled_prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {E : Set (X × X)} {F : Set (Y × Y)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) {μ ν : Measure X} {μ' ν' : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] (h : CoupledOn E μ ν)
    (h' : CoupledOn F μ' ν') :
    CoupledOn {z : (X × Y) × (X × Y) | (z.1.1, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ F} (μ.prod μ') (ν.prod ν') := by
  obtain ⟨J, hJ, hJE⟩ := h
  obtain ⟨J', hJ', hJF⟩ := h'
  have := CoupledOn.isProb_of_coupling hJ
  have := CoupledOn.isProb_of_coupling hJ'
  have hΦ : Measurable fun z : (X × X) × (Y × Y) => ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by fun_prop
  refine ⟨(J.prod J').map fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)), ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ, ← hJ.1, ← hJ'.1, Measure.map_prod_map _ _ measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hΦ, ← hJ.2, ← hJ'.2, Measure.map_prod_map _ _ measurable_snd measurable_snd]
    rfl
  · have hS : MeasurableSet {z : (X × Y) × (X × Y) | (z.1.1, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ F} :=
      (hE.preimage (by fun_prop : Measurable fun z : (X × Y) × (X × Y) => (z.1.1, z.2.1))).inter
        (hF.preimage (by fun_prop : Measurable fun z : (X × Y) × (X × Y) => (z.1.2, z.2.2)))
    rw [Measure.map_apply hΦ hS.compl]
    refine measure_mono_null (t := Eᶜ ×ˢ univ ∪ univ ×ˢ Fᶜ) (fun z hz => ?_) (measure_union_null ?_ ?_)
    · by_contra hn
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_compl_iff, not_or, not_not] at hn
      exact hz hn
    · rw [Measure.prod_prod, hJE, zero_mul]
    · rw [Measure.prod_prod, hJF, mul_zero]

/-- **The coupling of the joined paths.** -/
theorem pair_couple (hH : ContinuousOn H cl) (hG : ContinuousOn G cl) {μ ν μ' ν' : Measure Curve}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (h1 : ∀ᵐ z ∂μ.prod ν, Meet z.1 z.2) (h2 : ∀ᵐ z ∂μ'.prod ν', Meet z.1 z.2)
    (f0 : ε / 32 ≤ sdist (H (realPt (-1))) (H (pt 0))) (f1 : ε / 32 ≤ sdist (H (pt 0)) (H pole))
    (c1 : CoupledOn (E32 ε m) (ν.map (backK H)) (μ'.map (mapK G)))
    (c2 : CoupledOn (E32 ε m) (μ.map (backK H)) (ν'.map (mapK G))) :
    CoupledOn (E32 ε (m + 1)) ((μ.prod ν).map fun z => backK H (z.1.join z.2))
      ((μ'.prod ν').map fun z => mapK G (z.1.join z.2)) := by
  have mH := measurable_backK hH
  have mG := measurable_mapK hG
  have hE := N17_3Fin.E32_meas ε m
  have hE' := N17_3Fin.E32_meas ε (m + 1)
  have i1 : IsProbabilityMeasure (ν.map (backK H)) := (Measure.isProbabilityMeasure_map_iff mH.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (μ.map (backK H)) := (Measure.isProbabilityMeasure_map_iff mH.aemeasurable).2 inferInstance
  have i3 : IsProbabilityMeasure (μ'.map (mapK G)) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 inferInstance
  have i4 : IsProbabilityMeasure (ν'.map (mapK G)) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 inferInstance
  have hc := coupled_prod hE hE c1 c2
  set Y₁ : Curve × Curve → Curve × Curve := fun z => (backK H z.2, backK H z.1) with hY₁
  set Y₂ : Curve × Curve → Curve × Curve := fun z => (mapK G z.1, mapK G z.2) with hY₂
  have m1 : Measurable Y₁ := (mH.comp measurable_snd).prodMk (mH.comp measurable_fst)
  have m2 : Measurable Y₂ := (mG.comp measurable_fst).prodMk (mG.comp measurable_snd)
  have e1 : (μ.prod ν).map Y₁ = (ν.map (backK H)).prod (μ.map (backK H)) := by
    have e0 : Y₁ = Prod.map (backK H) (backK H) ∘ Prod.swap := rfl
    rw [e0, ← Measure.map_map (mH.prodMap mH) measurable_swap, Measure.prod_swap, ← Measure.map_prod_map _ _ mH mH]
  have e2 : (μ'.prod ν').map Y₂ = (μ'.map (mapK G)).prod (ν'.map (mapK G)) :=
    (Measure.map_prod_map _ _ mG mG).symm
  rw [← e1, ← e2] at hc
  have z1 : Measurable fun z : Curve × Curve => backK H (z.1.join z.2) := mH.comp CurveMeas.measurable_join
  have z2 : Measurable fun z : Curve × Curve => mapK G (z.1.join z.2) := mG.comp CurveMeas.measurable_join
  have hΦ : Measurable fun x : (Curve × Curve) × (Curve × Curve) =>
      (backK H (x.1.1.join x.1.2), mapK G (x.2.1.join x.2.2)) :=
    (z1.comp measurable_fst).prodMk (z2.comp measurable_snd)
  have good : ∀ {ρ : Measure (Curve × Curve)}, (∀ᵐ z ∂ρ, Meet z.1 z.2) →
      ∃ S : Set (Curve × Curve), MeasurableSet S ∧ ρ Sᶜ = 0 ∧ ∀ z ∈ S, Meet z.1 z.2 := fun {ρ} hρ => by
    refine ⟨(toMeasurable ρ {z | ¬ Meet z.1 z.2})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun z hz => ?_⟩
    · rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hρ
    · by_contra hn; exact hz (subset_toMeasurable _ _ hn)
  obtain ⟨S₁, s1, s2, s3⟩ := good h1
  obtain ⟨S₂, t1, t2, t3⟩ := good h2
  have : Nonempty (Curve × Curve) := ⟨(Curve.const pole, Curve.const pole)⟩
  obtain ⟨π, ⟨h3, h4⟩, h5⟩ := N17_2Root.coupledOn_glue (μ.prod ν) (μ'.prod ν') Y₁ Y₂ m1 m2
    (F := {x | (backK H (x.1.1.join x.1.2), mapK G (x.2.1.join x.2.2)) ∈ E32 ε (m + 1)}) (hΦ hE') s1 t1 s2 t2
    (fun z hz z' hz' hr => by
      obtain ⟨r1, r2⟩ := hr
      have M := s3 z hz
      have M' := t3 z' hz'
      have j1 : z.1.finish = z.2.start := M.finish.trans M.start.symm
      have j2 : z'.1.finish = z'.2.start := M'.finish.trans M'.start.symm
      have k1 : (z.1.join z.2).trace ⊆ cl := by rw [N7_3Fin.trace_join j1]; exact union_subset M.inP M.inQ
      have k2 : (z'.1.join z'.2).trace ⊆ cl := by rw [N7_3Fin.trace_join j2]; exact union_subset M'.inP M'.inQ
      show ((mapK H (z.1.join z.2)).rev, mapK G (z'.1.join z'.2)) ∈ E32 ε (m + 1)
      replace r1 : ((mapK H z.2).rev, mapK G z'.1) ∈ E32 ε m := r1
      replace r2 : ((mapK H z.1).rev, mapK G z'.2) ∈ E32 ε m := r2
      rw [mapK_of M.inQ, mapK_of M'.inP] at r1
      rw [mapK_of M.inP, mapK_of M'.inQ] at r2
      rw [mapK_of k1, mapK_of k2, N8_2Fin.map_join' j1 M.inP M.inQ hH, N8_2Fin.map_join' j2 M'.inP M'.inQ hG]
      refine rev_glue ?_ ?_ ?_ ?_ r1 r2
      · rw [N6_4Fin.finish_map_on M.inP hH, N6_4Fin.start_map_on M.inQ hH, j1]
      · rw [N6_4Fin.finish_map_on M'.inP hG, N6_4Fin.start_map_on M'.inQ hG, j2]
      · rw [N6_4Fin.finish_map_on M.inQ hH, N6_4Fin.start_map_on M.inQ hH, M.last, M.start]; exact f0
      · rw [N6_4Fin.finish_map_on M.inP hH, N6_4Fin.start_map_on M.inP hH, M.finish, M.first]; exact f1) hc
  refine ⟨π.map fun x => (backK H (x.1.1.join x.1.2), mapK G (x.2.1.join x.2.2)), ⟨?_, ?_⟩, ?_⟩
  · rw [← h3, Measure.map_map measurable_fst hΦ, Measure.map_map z1 measurable_fst]
    rfl
  · rw [← h4, Measure.map_map measurable_snd hΦ, Measure.map_map z2 measurable_snd]
    rfl
  · rw [Measure.map_apply hΦ hE'.compl]
    exact h5

/-- **The coupling of a piece.** -/
theorem kid_couple (hK : 0 < K) (hC : Close K ε m) (hM : Mate K u u') (hc : ContinuousOn h cl) (hm : MapsTo h cl cl)
    (hG : ContinuousOn G cl) (hn : Nice (G ∘ refl h)) :
    CoupledOn (E32 ε m) ((chordIn h K u).map (backK (G ∘ stripMirror))) ((chordIn (refl h) K u').map (mapK G)) := by
  have hsm : MapsTo stripMirror cl cl := fun z hz => (MapsTo.closure (fun _ h => N15_8Fin.sm_half h) N15_8Fin.sm_cont) hz
  have hGs : ContinuousOn (G ∘ stripMirror) cl := hG.comp N15_8Fin.sm_cont.continuousOn hsm
  have han : MapsTo antiExchange cl cl := fun z hz => N3_2.mapsTo_antiExchange hz
  have hac := N3_2.continuous_antiExchange.continuousOn (s := cl)
  have hrc : ContinuousOn (refl h) cl := N15_8Fin.sm_cont.comp_continuousOn (hc.comp hac han)
  have hrm : MapsTo (refl h) cl cl := fun z hz => hsm (hm (han hz))
  have t1 := N3_2.ae_trace hK hM.fillL.1.1
  have t2 := N3_2.ae_trace hK hM.fillR.1.1
  have e2 : (chordIn (refl h) K u').map (mapK G) = inChart (G ∘ refl h) (chordal K u') := by
    rw [chordIn, ← N17_2Layout.inChart_eq (ae_inChart t2 hrc hrm), inChart_comp t2 hrc hrm hG]
  have hGr := nice_cont hn
  have hst : ∀ᵐ c ∂(chordal K u).map starPath, c.trace ⊆ cl := by
    refine (ae_map_iff N3_2.measurable_starPath.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [t1] with c hc
    show (c.rev.map antiExchange).trace ⊆ cl
    rw [N6_3Fin.map_trace_of N3_2.continuous_antiExchange]
    rintro _ ⟨z, hz, rfl⟩
    exact han (N17_2Raw.trace_rev_subset isClosed_closure hc hz)
  have e1 : (chordIn h K u).map (backK (G ∘ stripMirror)) = inChart (G ∘ refl h) ((chordal K u).map starPath) := by
    have m1 := N17_2Chart.aemeasurable_map ccl hc t1
    have m2 := N17_2Chart.aemeasurable_map ccl hGr hst
    unfold chordIn inChart
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_backK hGs).aemeasurable m1,
      AEMeasurable.map_map_of_aemeasurable m2 N3_2.measurable_starPath.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [t1] with c hct
    show (mapK (G ∘ stripMirror) (c.map h)).rev = (c.rev.map antiExchange).map (G ∘ refl h)
    have k1 : (c.map h).trace ⊆ cl := by
      rw [N6_4Fin.trace_map_on ccl hct hc]
      rintro _ ⟨z, hz, rfl⟩; exact hm (hct hz)
    have k2 : c.rev.trace ⊆ cl := N17_2Raw.trace_rev_subset isClosed_closure hct
    rw [mapK_of k1, N17_2Chart.map_map ccl ccl hct hc hm hGs, N3_2.rev_map ccl hct (hGs.comp hc hm),
      N17_2Chart.map_map ccl ccl k2 hac han hGr]
    refine N17_2Chart.map_congr k2 fun z _ => ?_
    show G (stripMirror (h z)) = G (stripMirror (h (antiExchange (antiExchange z))))
    rw [N3_2.anti_invol]
  rw [e1, e2]
  exact hC u u' hM _ hn

end IGBlueprint.Lib.N19_3Fin
