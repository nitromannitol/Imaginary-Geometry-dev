import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N15_1GrowAe
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N35_3Sums

/-!
# Node 51.3: the boundary branches, the chord

`Chordlike c`: the path starts at `0`, stays in the closed half-plane, visits the closing once, and in each time interval it is in new points of
the open half-plane. This holds for the chord of a legal word (`chord_like`) and is kept by the change of the target (`Chordlike.map`).
`miss_point`: a chord avoids each boundary point at which the cumulative weight is above the critical weight.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N51_1Fin.Tre (targetMap_inj)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The curve is in new points of the open half-plane in each time interval. -/
def Fresh (c : Curve) : Prop := ∀ s t, 0 ≤ s → s < t → t ≤ 1 → ∃ r ∈ Ioo s t, c.run r ∈ half \ Past c s

/-- The properties of a chord with the target `v`. -/
structure Chordlike (c : Curve) (v : Sph) : Prop where
  start : c.start = pt 0
  trace : c.trace ⊆ closure half
  runs : N51_1Fin.Tre.Runs c v
  fresh : Fresh c

theorem pole_real : pole ∈ N15_1.realClosure := by
  have h2 : Tendsto (fun n : ℕ => realPt n) atTop (𝓝 pole) := OnePoint.tendsto_coe_infty.comp (by
    rw [Filter.coclosedCompact_eq_cocompact]
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simpa using tendsto_natCast_atTop_atTop (R := ℝ))
  exact mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨n, rfl⟩)

theorem fresh_of {c : Curve} (h : N15_1.GrowsOff N15_1.realClosure c) (ht : c.trace ⊆ closure half) : Fresh c := by
  intro s t hs hst ht1
  obtain ⟨r, hr, h1⟩ := not_subset.1 (h s ((s + t) / 2) hs (by linarith) (by linarith))
  obtain ⟨r', hr', rfl⟩ := hr
  have h2 : c.run r' ∉ Past c s := fun h => h1 (.inl h)
  have h3 : c.run r' ∉ N15_1.realClosure := fun h => h1 (.inr h)
  have h4 : s ≠ r' := fun e => h2 ⟨r', ⟨hs.trans hr'.1, e ▸ le_rfl⟩, rfl⟩
  have h5 : c.run r' ∈ closure half := ht ⟨r', ⟨hs.trans hr'.1, by linarith [hr'.2]⟩, rfl⟩
  refine ⟨r', ⟨lt_of_le_of_ne hr'.1 h4, by linarith [hr'.2]⟩, ?_, h2⟩
  by_contra h6
  refine h3 ?_
  have h7 : c.run r' ∈ frontier half := ⟨h5, by rwa [N1_1.isOpen_half.interior_eq]⟩
  rcases N17_2Far.frontier_half_cases h7 with e | ⟨x, e⟩
  · rw [e]; exact pole_real
  · rw [e]; exact subset_closure ⟨x, rfl⟩

/-- **The chord of a legal word.** -/
theorem chord_like {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal K w, Chordlike c pole := by
  filter_upwards [N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1, N36_2Fin.chord_end hK hw,
    N15_1.ae_growsOff K hK w (N5_2.ready_of_legal hw)] with c h1 h2 h3 h4
  obtain ⟨a, ha, rfl⟩ := h2 h1
  have h5 := N4_1.trace_path_subset ha.1
  exact ⟨by rw [N4_3Start.path_start ha.1]; simp [realPt], h5, ⟨h3, N51_1Fin.Tre.nice_fwd ha⟩, fresh_of h4 h5⟩

theorem Fresh.map {c : Curve} (h : Fresh c) {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F) (hm : MapsTo F half half) :
    Fresh (c.map F) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ := clocked_fun (hF.comp (N17_2Window.continuous_run _)).continuousOn
  intro s t hs hst ht
  obtain ⟨u, hu, rfl⟩ := hφ.surj (show s ∈ unitInterval from ⟨hs, hst.le.trans ht⟩)
  obtain ⟨m, hm', e⟩ := hφ.surj (show (φ u + t) / 2 ∈ unitInterval from ⟨by linarith, by linarith⟩)
  have hum : u < m := by
    by_contra! h1
    have := hφ.mono hm' hu h1
    linarith
  obtain ⟨r, hr, h1, h2⟩ := h u m hu.1 hum hm'.2
  have hrI : r ∈ unitInterval := ⟨hu.1.trans hr.1.le, hr.2.le.trans hm'.2⟩
  have h3 : (c.map F).run (φ r) = F (c.run r) := hφ.run r hrI
  have h4 : F (c.run r) ∉ Past (c.map F) (φ u) := by
    have h5 : Past (c.map F) (φ u) = (F ∘ c.run) '' Icc 0 u := N49_1Fin.past_clk hφ hu
    rw [h5]; rintro ⟨r', hr', e'⟩
    exact h2 ⟨r', hr', hi e'⟩
  have h5 : φ u ≤ φ r := hφ.mono hu hrI hr.1.le
  have h6 : φ r ≤ φ m := hφ.mono hrI hm' hr.2.le
  refine ⟨φ r, ⟨lt_of_le_of_ne h5 fun e' => h4 ?_, by linarith⟩, ?_, ?_⟩
  · rw [← h3, ← e']; exact ⟨φ u, ⟨hs, le_rfl⟩, rfl⟩
  · rw [h3]; exact hm h1
  · rw [h3]; exact h4

theorem Chordlike.map {c : Curve} {v : Sph} (h : Chordlike c v) {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F)
    (hm : MapsTo F half half) (h0 : F (pt 0) = pt 0) : Chordlike (c.map F) (F v) where
  start := by
    obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ := clocked_fun (hF.comp (N17_2Window.continuous_run _)).continuousOn
    have h1 := hφ.run 0 ⟨le_rfl, zero_le_one⟩
    rw [N33_1FinHo.clock_zero hφ] at h1
    exact h1.trans ((congrArg F h.start).trans h0)
  trace := by
    obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ := clocked_fun (hF.comp (N17_2Window.continuous_run _)).continuousOn
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hφ.surj hs
    rw [hφ.run u hu]
    exact map_mem_closure (f := F) hF (h.trace ⟨u, hu, rfl⟩) hm
  runs := ⟨h.runs.1.map hF hi, N51_1Fin.Tre.fwd_map h.runs.2 hF hi hm⟩
  fresh := h.fresh.map hF hi hm

theorem trace_map {c : Curve} {F : SphereMap} (hF : Continuous F) : (c.map F).trace = F '' c.trace := by
  obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ := clocked_fun (hF.comp (N17_2Window.continuous_run _)).continuousOn
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hφ.surj hs
    exact ⟨_, ⟨u, hu, rfl⟩, (hφ.run u hu).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨φ u, hφ.maps hu, hφ.run u hu⟩

/-- **A boundary point above the critical weight is avoided.** -/
theorem miss_point {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hp : w.nearerLegal s x)
    (hn : crit K < w.cum s |x|) : ∀ᵐ c ∂chordal K w, realPt x ∉ c.trace := by
  obtain ⟨e, X, hR, -, -⟩ : IsStageLaw K w (stageLaw K w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have h : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
    by_cases hc : ∃ y ∈ w.sites s, |y| < |x|
    · exact N2_5.ae_ne_of_runs hK hw hx hc hp hn hR
    · exact N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hK hw hx hc hn hR
  rw [N6_3.chordal_eq_raw hK hw hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable (N15_3.measurableSet_mem_trace' _).compl).2 ?_
  filter_upwards [h, hR.2.2] with ω hω hg hmem
  have hgood := PathMeasurable.good_of_generated hg.2
  obtain ⟨u, hu⟩ := (N15_3G1Cut.trace_ofRaw (PathMeasurable.raw (X ω)) ▸ hmem : realPt x ∈ range (PathMeasurable.raw (X ω)))
  rw [PathMeasurable.raw_apply, ite_eq_left hgood] at hu
  have key : ∀ t : ℝ≥0, (X ω).η t ≠ (x : ℂ) := fun t => by
    rcases le_or_gt (t : ℝ≥0∞) (X ω).life with ht | ht
    · exact hω t ht
    · rw [hg.2.2.2.1 t ht.le]
      exact hω _ (by rw [ENNReal.coe_toNNReal ht.ne_top])
  unfold Stage.fromTime Stage.endPoint at hu
  split_ifs at hu with h1 h2
  · exact key _ (OnePoint.coe_injective hu)
  · simp [pole, realPt, pt] at hu
  · exact key _ (OnePoint.coe_injective hu)

end IGBlueprint.Lib.N51_3Fin
