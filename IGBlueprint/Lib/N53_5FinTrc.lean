import IGBlueprint.Lib.N53_5FinDefs
import IGBlueprint.Lib.N46_3FinEnd
import IGBlueprint.Lib.N77_2FinNeg

/-!
# Node 53.5: the law of the projected path

`traceStep`: the projection of the strip is the inverted path of the entrance ray, so its inversion has the law `wpTrace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (Adm)

/-- The projection of a curve in a closed strip, inverted. -/
theorem map_two {c : Curve} {a e : Passage} (ha : N29_1.ProperLine a.pos) (he : N29_1.ProperLine e.pos) (h : c.trace = pt '' Adm a.pos e.pos) :
    c.map (invert ∘ expPacked) = (c.map expPacked).map invert := by
  have hE : ContinuousOn expPacked (pt '' Adm a.pos e.pos) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Adm a.pos e.pos) w := (N42_4Fin.expPacked_cont.mono fun w hw => hw.1) w hw
    show Tendsto expPacked (𝓝[pt '' Adm a.pos e.pos] (pt w)) _
    rw [show 𝓝[pt '' Adm a.pos e.pos] (pt w) = map pt (𝓝[Adm a.pos e.pos] w) from
      (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
    exact h1
  exact (N17_2Chart.map_map ((N42_4Fin.isCompact_adm ha he).image OnePoint.continuous_coe) isCompact_univ h.subset hE (mapsTo_univ _ _)
    SphereTopology.continuous_invert.continuousOn).symm

theorem map_inv_inv (c : Curve) : (c.map invert).map invert = c := by
  rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) SphereTopology.continuous_invert.continuousOn (mapsTo_univ _ _)
    SphereTopology.continuous_invert.continuousOn, show invert ∘ invert = id from funext N77_2Fin.invert_invert, N1_1.map_id]

/-- **The law of the projection.** -/
theorem traceStep : TraceStep := by
  intro K p hK hp hI
  obtain ⟨hq, -, -, -, -, -, -, hlaw, hae, -⟩ := hI
  have hX : AEMeasurable (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) (wpField p.r) :=
    measurable_fst.comp_aemeasurable hlaw.1
  have hXl : (wpField p.r).map (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) = (p.exteriorSeed K).rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hq, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have hreg : ∀ᵐ e ∂(p.exteriorSeed K).rayLaw, e.path = N24_5.pathM e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hq).2.1, (N20_1.n20_1_from_planeLaw _ _ _ hq.1 hq.2 (N20_0.exists_planeLaw hq.1 hq.2)).2] with e he ht
    exact N24_5.path_eq_pathM (N24_5.mem_regSet he.1 (N24_5.tendsto_cobounded_of_pt ht))
  have hreg' := ae_of_ae_map hX (hXl.symm ▸ hreg)
  have hZ : (fun x : WPField p.r => (highStrip K p x.rep).map (invert ∘ expPacked)) =ᵐ[wpField p.r]
      fun x => N24_5.pathM (planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)) := by
    filter_upwards [N46_3Fin.one_ae hp, hae, hreg'] with x a1 a2 a3
    rw [map_two a1.str.la a1.str.lc (a1.trace hK), a2.2, map_inv_inv, a3]
  have hm := N24_5.measurable_pathM.comp_aemeasurable hX
  refine ⟨hm.congr hZ.symm, ?_⟩
  rw [Measure.map_congr hZ]
  refine (AEMeasurable.map_map_of_aemeasurable N24_5.measurable_pathM.aemeasurable hX).symm.trans ?_
  rw [hXl]
  exact (Measure.map_congr hreg).symm

end IGBlueprint.Lib.N53_5Fin
