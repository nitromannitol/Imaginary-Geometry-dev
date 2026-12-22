import IGBlueprint.S20
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 22.1: the stopped trace is a measurable function of the ray

On rays with continuous coordinates which start at zero and leave `V`, the stopped trace
`e.exitPath V` is a measurable function of `e` (`measurable_exitCurve`). Almost every plane ray is
of this kind (`ae_rayLaw_starts`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3

/-- Continuous rays which start at zero. -/
def Starts : Set PlaneRay := {e | e ∈ Good ∧ GoodCond e}

theorem measurableSet_starts : MeasurableSet Starts :=
  measurableSet_good.inter (measurableSet_goodCond measurable_id)

theorem Starts.tendsto {e : PlaneRay} (h : e ∈ Starts) : Tendsto e.η atBot (𝓝 0) :=
  (goodRay_of_goodCond h.2).2

theorem starts_of {e : PlaneRay} (hg : e ∈ Good) (ht : Tendsto e.η atBot (𝓝 0)) : e ∈ Starts := by
  refine ⟨hg, ⟨hg.1, hg.2.1⟩, fun k => ?_⟩
  obtain ⟨a, ha⟩ := eventually_atBot.1
    (ht.eventually (Metric.closedBall_mem_nhds (0 : ℂ)
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
  obtain ⟨N, hN⟩ := exists_nat_ge (-a)
  refine ⟨N, fun q => ?_⟩
  have := ha q.1 (by linarith [q.2])
  simpa [Metric.mem_closedBall, dist_zero_right] using this

/-- The function whose class is the stopped trace. -/
def exitFun (V : Window) (e : PlaneRay) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else pt (e.η (e.exitTime V + Real.log t))

theorem continuous_exitFun (V : Window) {e : PlaneRay} (h : e ∈ Starts) :
    Continuous (exitFun V e) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := pt 0)).congr ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    unfold exitFun; rw [ite_eq_left hs.le]
  · rw [continuousAt_iff_continuous_left_right]
    have h0 : exitFun V e 0 = pt 0 := by unfold exitFun; rw [ite_eq_left le_rfl]
    constructor
    · refine (continuousWithinAt_const (b := pt 0)).congr (fun s hs => ?_) h0
      unfold exitFun; rw [ite_eq_left (show s ≤ 0 from hs)]
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (exitFun V e) (𝓝[>] 0) (𝓝 (exitFun V e 0))
      rw [h0]
      have h1 : Tendsto (fun s => e.exitTime V + Real.log s) (𝓝[>] 0) atBot :=
        tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
      have h2 : Tendsto (fun s : ℝ => pt (e.η (e.exitTime V + Real.log s))) (𝓝[>] 0) (𝓝 (pt 0)) :=
        (OnePoint.continuous_coe.tendsto 0).comp ((Starts.tendsto h).comp h1)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      unfold exitFun; rw [ite_eq_right (not_le.2 hs)]
  · have h1 : ContinuousAt (fun s => pt (e.η (e.exitTime V + Real.log s))) t := by
      refine OnePoint.continuous_coe.continuousAt.comp (h.1.2.1.continuousAt.comp ?_)
      exact continuousAt_const.add (Real.continuousAt_log ht.ne')
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    unfold exitFun; rw [ite_eq_right (not_le.2 hs)]

/-- The stopped trace on good rays, a fixed curve elsewhere. -/
def exitCurve (V : Window) (e : PlaneRay) : Curve :=
  if h : e ∈ Starts then
    Curve.ofRaw ⟨fun u => exitFun V e u, (continuous_exitFun V h).comp continuous_subtype_val⟩
  else default

theorem exitCurve_eq (V : Window) {e : PlaneRay} (h : e ∈ Starts) :
    exitCurve V e = e.exitPath V := by
  unfold exitCurve
  rw [dite_eq_left h]
  exact (N17_2Chart.ofFun_eq (F := exitFun V e) fun _ => rfl).symm

theorem measurable_exitCurve (V : Window) : Measurable (exitCurve V) := by
  refine Measurable.dite (s := Starts) (f := fun e : Starts =>
    Curve.ofRaw ⟨fun u => exitFun V e.1 u, (continuous_exitFun V e.2).comp continuous_subtype_val⟩)
    (g := fun _ => default) ?_ measurable_const measurableSet_starts
  borelize RawCurve
  refine (CurveBorel.continuous_ofRaw.measurable).comp ?_
  have key : Measurable fun e : Starts => (⟨fun u => exitFun V e.1 u,
      (continuous_exitFun V e.2).comp continuous_subtype_val⟩ : RawCurve) := by
    borelize Sph
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    show Measurable fun e : Starts => exitFun V e.1 u
    unfold exitFun
    by_cases hu : (u : ℝ) ≤ 0
    · simp only [hu, ite_true]; exact measurable_const
    · simp only [hu, ite_false]
      refine (OnePoint.continuous_coe.measurable).comp ?_
      have h1 := measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη
        ((measurable_exitTime V).add_const (Real.log u))
      exact h1.comp (measurable_subtype_coe.subtype_mk (h := fun e : Starts => e.2.1))
  exact key

theorem ae_rayLaw_starts {p : Seed} (hp : p.good) :
    ∀ᵐ e ∂p.rayLaw, e ∈ Starts ∧ e.generated ∧ Continuous e.X ∧
      ∀ V U : Window, insideCompactly V U → ∃ s, e.η s ∉ points V := by
  have hL : PlaneLaw p.q p.ρ p.μ p.rayLaw :=
    Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  filter_upwards [hL.2.1, hT] with e he ht
  have hc := N20_0.continuous_of_generated he.1
  refine ⟨starts_of ⟨hc.1, hc.2, he.2.1⟩ (he.1 0).1, he.1, he.2.1, fun V U hV => ?_⟩
  have h1 : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 ht
  have h2 : (points V)ᶜ ∈ Bornology.cobounded ℂ :=
    Bornology.isBounded_def.1 (hV.1.isBounded.subset subset_closure)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h1 h2)
  exact ⟨a, ha a le_rfl⟩

end IGBlueprint.Lib.N22_1Fin
