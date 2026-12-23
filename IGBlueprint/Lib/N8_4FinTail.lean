import IGBlueprint.Lib.N8_3Fin
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N8_1FinTop
import IGBlueprint.S73ChangesData

/-!
# Node 8.4: curves with the same part up to a cut and tails near infinity

`tendsto_of_cut`: if paths share with a surviving path a part up to a cut after which both are far away,
and this holds for all radii, then they converge to it. `tendsto_far`: pieces close to infinity added at
the end do not change a limit that ends at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem far_near {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → dist (pt z) pole < ε := by
  have h1 : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have h2 := h1.eventually (Metric.ball_mem_nhds pole hε)
  rw [← comap_norm_atTop, eventually_comap] at h2
  obtain ⟨R, hR⟩ := eventually_atTop.1 h2
  exact ⟨R, fun z hz => hR _ hz z rfl⟩

theorem dist_ofFun {f g : ℝ → Sph} (hf : ContinuousOn f unitInterval) (hg : ContinuousOn g unitInterval)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ u ∈ unitInterval, dist (f u) (g u) ≤ ε) :
    dist (Curve.ofFun f) (Curve.ofFun g) ≤ Real.pi / 2 * ε := by
  rw [N1_1.ofFun_eq_rawOf hf, N1_1.ofFun_eq_rawOf hg, CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (ContinuousMap.dist_le hε).2 fun u => h u u.2

/-- Paths with a common cut beyond which both are far. -/
theorem cut_close {a b : Stage} (ha : a.generated) (hb : b.generated) {B L ε : ℝ} (hε : 0 < ε)
    (hB : ∀ z : ℂ, B ≤ ‖z‖ → dist (pt z) pole < ε) (hl : a.life = ⊤) (h : CommonCut B L a b) :
    dist b.path a.path ≤ Real.pi / 2 * (2 * ε) := by
  obtain ⟨t, -, ht, h1, h2, -⟩ := h
  refine dist_ofFun (N4_3Start.fromTime_continuousOn hb) (N4_3Start.fromTime_continuousOn ha)
    (by positivity) fun u hu => ?_
  have key : ∀ {p q : Sph}, dist p pole < ε → dist q pole < ε → dist p q ≤ 2 * ε := fun {p q} hp hq => by
    have := dist_triangle_right p q pole
    linarith
  have h0 : dist pole pole < ε := by rw [dist_self]; exact hε
  unfold Stage.fromTime
  by_cases h3 : u < 1
  · rw [ite_eq_left h3, ite_eq_left h3]
    rcases le_total (u / (1 - u)).toNNReal t with h4 | h4
    · rw [(h1 _ h4).1, dist_self]; positivity
    · exact key (hB _ (h2 _ h4).2.le) (hB _ (h2 _ h4).1.le)
  · rw [ite_eq_right h3, ite_eq_right h3]
    unfold Stage.endPoint
    rw [ite_eq_left hl]
    split_ifs with h4
    · exact key h0 h0
    · refine key (hB _ (h2 _ ?_).2.le) h0
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h4]
      exact ht.le

/-- **Common parts up to later and later cuts give convergence.** -/
theorem tendsto_of_cut {a : Stage} (ha : a.generated) (hl : a.life = ⊤) {b : ℕ → Stage}
    (hb : ∀ i, (b i).generated) {L : ℕ → ℝ} {M : ℕ}
    (h : ∀ m : ℕ, ∀ᶠ i in atTop, CommonCut ((m + M : ℕ) : ℝ) (L i) a (b i)) :
    Tendsto (fun i => (b i).path) atTop (𝓝 a.path) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hπ := Real.pi_pos
  obtain ⟨R, hR⟩ := far_near (ε := ε / (2 * Real.pi)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  filter_upwards [h m] with i hi
  refine (cut_close ha (hb i) (by positivity) (fun z hz => hR z ?_) hl hi).trans_lt ?_
  · refine hm.trans (le_trans ?_ hz)
    exact_mod_cast Nat.le_add_right _ _
  · rw [show Real.pi / 2 * (2 * (ε / (2 * Real.pi))) = ε / 2 by field_simp]
    linarith

theorem tendsto_const {e : ℕ → Curve} {q : Sph}
    (h : ∀ ε, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ (e j).trace, dist p q < ε) :
    Tendsto e atTop (𝓝 (Curve.const q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hπ := Real.pi_pos
  filter_upwards [h (ε / Real.pi) (by positivity)] with j hj
  have h1 : Curve.ofFun (e j).run = e j := by
    rw [N1_2.ofFun_eq_ofRaw (q := (e j).rep) fun u => (N1_2.run_eq_rep (e j) u).symm,
      N17_2Chart.ofRaw_rep]
  rw [← h1]
  refine (dist_ofFun (N17_2Window.continuous_run _).continuousOn continuousOn_const
    (by positivity) fun u hu => (hj _ ⟨u, hu, rfl⟩).le).trans_lt ?_
  rw [show Real.pi / 2 * (ε / Real.pi) = ε / 2 by field_simp]
  linarith

theorem const_ends (z : Sph) : (Curve.const z).start = z ∧ (Curve.const z).finish = z := by
  have h : ∀ u ∈ unitInterval, (Curve.const z).run u = z := fun u hu => by
    have h1 : (Curve.const z).run u ∈ (Curve.const z).trace := ⟨u, hu, rfl⟩
    rw [DefectA06.trace_const] at h1
    exact h1
  exact ⟨h 0 ⟨le_rfl, zero_le_one⟩, h 1 ⟨zero_le_one, le_rfl⟩⟩

/-- A constant piece at the end is invisible. -/
theorem join_const (c : Curve) : c.join (Curve.const c.finish) = c := by
  have e : Curve.ofFun c.run = c := by
    rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]
  have h1 : c.join (Curve.const c.finish) =
      Curve.ofFun (c.run ∘ fun t : ℝ => min 1 (2 * t)) := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    by_cases h : (u : ℝ) ≤ 1 / 2
    · simp only [h, ite_true, Function.comp_apply]
      rw [min_eq_right (by linarith)]
    · simp only [h, ite_false, Function.comp_apply]
      have h2 : (Curve.const c.finish).run (2 * u - 1) ∈ (Curve.const c.finish).trace :=
        ⟨_, ⟨by linarith, by linarith [u.2.2]⟩, rfl⟩
      rw [DefectA06.trace_const] at h2
      rw [show (Curve.const c.finish).run (2 * u - 1) = c.finish from h2,
        min_eq_left (by linarith)]
      rfl
  rw [h1, StrongMarkov.ofFun_comp' (N17_2Window.continuous_run c).continuousOn
    (fun u hu => ⟨le_min zero_le_one (by linarith [hu.1]), min_le_left _ _⟩)
    (by fun_prop) (fun a _ b _ hab => min_le_min_left _ (by linarith)) (by simp) (by norm_num), e]

/-- **Pieces near infinity do not change a limit that ends there.** -/
theorem tendsto_far {P : ℕ → Curve} {P' : Curve} (h : Tendsto P atTop (𝓝 P')) (hf : P'.finish = pole)
    {e : ℕ → Curve} (he : ∀ j, (P j).finish = (e j).start)
    (h' : ∀ ε, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ (e j).trace, dist p pole < ε) :
    Tendsto (fun j => (P j).join (e j)) atTop (𝓝 P') := by
  have h1 := tendsto_join h (tendsto_const h') he (hf.trans (const_ends pole).1.symm)
  rwa [← hf, join_const] at h1

end IGBlueprint.Lib.N8_4Fin
