import IGBlueprint.Lib.N40_2RepMstA
import IGBlueprint.Lib.N40_2RepPartsB

/-!
# Node 40.2, repaired form: the pair at the start is measurable

`startMeasPart`: the state of the ray from the origin at the time `-n` and the field in the disk at this time are measurable in
the field, up to a null set. The state reads the ray (`originPart`). The chart field at a fixed time is a Borel function of a
generated ray and the field; on filled chart fields (`ae_filled`) each test of `fillPoint` is a limit of tests off the centre.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (cutExteriorField)

/-- The chart field at a fixed time is Borel on generated rays. -/
theorem measurable_cut (p : Seed) (s : ℝ) :
    Measurable (fun y : PlaneField × {e : PlaneRay // e.generated} => cutExteriorField p y.2.1 s y.1) := by
  obtain ⟨F, G, hF, hG, -, he⟩ := N29_2.exists_measurable_exteriorCorrection_from_trace p s
  have hη : Measurable fun e : {e : PlaneRay // e.generated} => e.1.η :=
    (Measurable.of_eval N24_5.measurable_rayη).comp measurable_subtype_coe
  refine N29_2.measurable_pullAdd_chartFamily (Ω := {e : PlaneRay // e.generated}) (U := ⊤) (V := punctured)
    (fun e => localCoord (e.1.inv s)) (fun e w => -e.1.chartTerm p s (localCoord (e.1.inv s) w))
    (fun e => ?_) (fun e => ?_) (fun _ => mapsTo_univ _ _)
    (fun w hw => ?_) (fun e => ?_) (fun w hw => ?_)
  · rw [PlaneTurn.points_punctured]
    exact (N21_3.isConformalBijection_chart (N24_5Ray.atTip_of_generated e.2 s).1).1
  · rw [PlaneTurn.points_punctured]
    exact (N21_3.isConformalBijection_chart (N24_5Ray.atTip_of_generated e.2 s).1).2.injOn
  · have eh : (fun e : {e : PlaneRay // e.generated} => localCoord (e.1.inv s) w) = fun e => F e.1.η w :=
      funext fun e => ((he e.1 e.2).1 hw).symm
    rw [eh]
    exact (measurable_pi_apply w).comp (hF.comp hη)
  · exact N29_1.cutCorrection_continuous e.2 p s
  · have eh : (fun e : {e : PlaneRay // e.generated} => -e.1.chartTerm p s (localCoord (e.1.inv s) w)) =
        fun e => G e.1.η w := funext fun e => ((he e.1 e.2).2 hw).symm
    rw [eh]
    exact (measurable_pi_apply w).comp (hG.comp hη)

theorem Filled.tendsto {k : Fld punctured} (h : Filled k) (φ : DiskTest) :
    Tendsto (fun n : ℕ => k (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z))) atTop (𝓝 (fillPoint k φ)) := by
  obtain ⟨g, hg, rfl⟩ := h
  rw [fill_eq hg]
  exact hg φ

/-- The state at a fixed time is a Borel function of the ray. -/
theorem measurable_state (ρ s : ℝ) : Measurable fun e : PlaneRay =>
    (((e.absolute s).U, (e.absolute s).X, s, [], e.lifted ρ s) : St) := by
  refine Measurable.prodMk (Measurable.of_eval fun u => N24_5.measurable_rayU (min s u))
    (Measurable.prodMk (Measurable.of_eval fun u => N24_5.measurable_rayX (min s u))
      (measurable_const.prodMk (measurable_const.prodMk ?_)))
  exact (N21_3.measurable_reciprocal ρ).comp ((N24_5.measurable_rayU s).neg.prodMk
    ((N24_5.measurable_rayU s).add (N24_5.measurable_rayX s)).neg)

/-- The field in the disk at a fixed time is measurable in the plane field. -/
theorem aemeasurable_inDisk {p : Seed} (hp : p.good) (hq : p.q < 4) (θ s : ℝ) :
    AEMeasurable (fun h : WPField p.r => (originRay p θ h.rep).inDisk p s (shift h.rep (θ * p.σ))) (wpField p.r) := by
  classical
  have hr := N21_2.seed_r_pos hp
  obtain ⟨S, hS, hSae, hgood⟩ := OnGood.exists_good (ae_filled hp hq θ s)
  have he : Measurable fun h : S => (⟨planeVersion p (h.1.raise (θ * p.σ)), (hgood h.1 h.2).1⟩ :
      {e : PlaneRay // e.generated}) :=
    (((planeVersion_spec hp hq).1.comp (N29_1.measurable_modField_raise hr (θ * p.σ))).comp
      measurable_subtype_coe).subtype_mk
  have hH : Measurable fun h : S => shift h.1.rep (θ * p.σ) :=
    ((N29_7Fin.measurable_shift _).comp (N21_2.measurable_rep hr)).comp measurable_subtype_coe
  have hk := (measurable_cut p s).comp (hH.prodMk he)
  have hB : Measurable fun h : S => (originRay p θ h.1.rep).inDisk p s (shift h.1.rep (θ * p.σ)) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    refine measurable_of_tendsto_metrizable (fun n => (N25_2.measurable_eval
      (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z))).comp hk) (tendsto_pi_nhds.2 fun h => ?_)
    exact (hgood h.1 h.2).2.tendsto φ
  refine ⟨_, Measurable.dite (g := fun _ => 0) hB measurable_const hS, ?_⟩
  filter_upwards [hSae] with h hh
  rw [dite_eq_left hh]

/-- **The pair at the start is measurable in the field**, up to a null set. -/
theorem startMeasPart : StartMeasPart := fun _ p θ n hp _ =>
  ⟨(measurable_state p.ρ (-n)).comp_aemeasurable (originRay_spec hp.2.2.1 (sector_q_lt hp) θ).1,
    aemeasurable_inDisk hp.2.2.1 (sector_q_lt hp) θ (-n)⟩

end IGBlueprint.Lib.N40_2Rep
