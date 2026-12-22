import IGBlueprint.Lib.N43_4FinJfm
import IGBlueprint.Lib.N43_4FinJcu
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N43_3FinMeaA

/-!
# Node 43.4: a ray does not end at an earlier contact of a chord

`null_contacts`: the real contacts of a chord are a null set. `cut_miss`: almost surely, for every rational time `T`: if the seed of a ray is
off the hull of the chord at the time `T` and the ray ends at a contact before `T`, then the ray meets the first part of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open QuantumZipper (fwdHull)
open IGBlueprint.Lib.N43_1Fin (Rst ratW ratW_basis RatIx)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N43_3Fin.Cho (measurableSet_meets ae_miss_pt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

/-- A point on a curve is a measurable event. -/
theorem measurableSet_mem_trace : MeasurableSet {p : Sph × Curve | p.1 ∈ p.2.trace} := by
  have e : {p : Sph × Curve | p.1 ∈ p.2.trace} =
      ⋂ m : ℕ, ⋃ t : ℚ, {p : Sph × Curve | (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ dist p.1 (p.2.run t) < 1 / ((m : ℝ) + 1)} := by
    ext ⟨x, c⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨s, hs, rfl⟩ m
      obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 (N17_2Window.continuous_run c) s (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨t, ht, ht'⟩ := N14_1.exists_rat_near zero_lt_one hs hδ
      exact ⟨t, ht, by rw [dist_comm]; exact h1 t (by rw [Real.dist_eq]; exact ht')⟩
    · intro h
      have hc : IsClosed c.trace := (N37_3.isCompact_trace c).isClosed
      rw [← hc.closure_eq]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨t, ht, h2⟩ := h m
      exact ⟨_, ⟨t, ht, rfl⟩, h2.trans hm⟩
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter ?_
  exact measurableSet_lt (measurable_fst.dist ((N1_1.measurable_run _).comp measurable_snd)) measurable_const

variable {k θ φ : ℝ} {V : Word} {b : Steps} {v : ℂ}

/-- **The real contacts of a chord are a null set.** -/
theorem null_contacts (hk : flowing k) (hV : V.ready) (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < V.cum s |x|) :
    ∀ᵐ y ∂stageLaw k V, volume {x : ℝ | realPt x ∈ y.path.trace} = 0 := by
  have hp := PathMeasurable.aemeasurable_path hk.1 hV.1
  have hprob : IsProbabilityMeasure (chordal k V) := StageLaw.isProbabilityMeasure_chordal hk.1 hV.1
  have hr : Measurable (realPt : ℝ → Sph) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hm : MeasurableSet {p : ℝ × Curve | ¬ realPt p.1 ∈ p.2.trace} :=
    (measurableSet_mem_trace.preimage ((hr.comp measurable_fst).prodMk measurable_snd)).compl
  have h1 : ∀ᵐ x : ℝ, ∀ᵐ c ∂chordal k V, ¬ realPt x ∈ c.trace := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))] with x hx
    have hx' : MeasurableSet {c : Curve | ¬ realPt x ∈ c.trace} := hm.preimage (measurable_const.prodMk measurable_id)
    exact (ae_map_iff hp hx').2 (ae_miss_pt hk hV hc fun h => hx (mem_singleton_iff.2 h))
  have h2 := (Measure.ae_ae_comm (p := fun (x : ℝ) (c : Curve) => ¬ realPt x ∈ c.trace) hm).1 h1
  filter_upwards [ae_of_ae_map hp h2] with y hy
  exact measure_eq_zero_iff_ae_notMem.2 hy

/-- The ray is a measurable function of the field. -/
theorem aem_half (hk : flowing k) (hb : b.valid) (hv : v ∈ H) : AEMeasurable (fun h => halfPath k θ b v h) b.law := by
  have hHt := N43_1Fin.half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have h1 := N28_4Fin.aem_geometry (h := id) hk (N43_1Fin.half_fits hb) (N43_2Fin.isProb_law hk hb)
    ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩ (N43_2Fin.version (θ := θ) hk hb hv).2
  exact CurveMeas.measurable_limitCurve.comp_aemeasurable h1

theorem shift_zero' (g : HField) : shift g 0 = g := N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

/-- Facts on the field of the steps are facts on the second coordinate of the chord. -/
theorem of_snd (hk : flowing k) (hb : b.valid) (hr : (b.word k 0 φ).ready) {Q : HField → Prop} (h : ∀ᵐ g ∂b.law, Q g) :
    ∀ᵐ p ∂coupled k (b.word k 0 φ), Q (shift p.2 (-(φ * chi k))) := by
  have h1 := ExtMillerWu.law_shift hk hb φ
  have h2 : ∀ᵐ g ∂(b.word k 0 φ).field k, Q (shift g (-(φ * chi k))) := by
    rw [← h1]
    have hm : ∀ c : ℝ, Measurable fun g : HField => shift g c := fun c => N14_1.measurable_shift_c c
    have h3 : (b.law.map fun g => shift g (φ * chi k)).map (fun g => shift g (-(φ * chi k))) = b.law := by
      rw [Measure.map_map (hm _) (hm _)]
      have e : (fun g : HField => shift g (-(φ * chi k))) ∘ (fun g => shift g (φ * chi k)) = id := funext fun g => by
        show shift (shift g _) _ = g
        rw [N25_2Pin.shift_shift, add_neg_cancel]; exact shift_zero' g
      rw [e, Measure.map_id]
    rw [← h3] at h
    exact ae_of_ae_map (hm _).aemeasurable h
  rw [← N37_3.coupled_snd hk.1 hr.1] at h2
  exact ae_of_ae_map measurable_snd.aemeasurable h2

end IGBlueprint.Lib.N43_4Fin
