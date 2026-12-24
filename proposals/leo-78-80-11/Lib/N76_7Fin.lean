import IGBlueprint.Lib.N76_7FinDefs
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N76_9Fin
import IGBlueprint.Lib.N77_2FinCrv
import IGBlueprint.Lib.N74_1Access

/-!
# Node 76.7: the winding number of the whole-plane trace

`n76_7_of`: the frozen statement from 76.6. `n76_7_of_exchange`: the same from 74.0 alone (76.6 is used for `q < 4` only).
`turns_path`: for one generated ray the rate of the angle at first visits (76.9) gives the rate of the turns of its path.
`ae_path`: a property which holds for almost every ray holds for the path of some such ray, for almost every trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_7Fin
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N77_2Fin

attribute [-instance] curveTopology

variable {e : PlaneRay} {κ : ℝ → ℝ}

theorem mem_radius {z : ℂ} {r : ℝ} : pt z ∈ radiusSet r ↔ ‖z‖ = r := by
  constructor
  · rintro ⟨w, hw, h⟩
    rw [← OnePoint.coe_injective h]; exact hw
  · exact fun h => ⟨z, h, rfl⟩

/-- The path of a ray which avoids the origin is proper. -/
theorem proper_path (h : Kap e κ) (hn : ∀ t, e.η t ≠ 0) : e.path ∈ properCurves := by
  refine ⟨h.run0, h.run1, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ h2
  obtain ⟨t, rfl⟩ := h.onto x hx
  rw [h.run] at h2
  rcases h2 with h3 | h3
  · exact hn t (OnePoint.coe_injective h3)
  · exact OnePoint.coe_ne_infty _ h3

/-- The first visits of the path and of the ray correspond. -/
theorem firstRadius_path (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (h : Kap e κ) {R : ℝ} (hR : 0 < R) :
    e.path.firstRadius R = κ (e.firstRadius R) := by
  obtain ⟨-, -, h3, h4⟩ := N75_0Fin.timeStep e hg ht R hR
  have hm := h.mem (e.firstRadius R)
  refine IsLeast.csInf_eq ⟨Or.inr ⟨⟨hm.1.le, hm.2.le⟩, ?_⟩, ?_⟩
  · rw [h.run]; exact mem_radius.2 h3
  · rintro x (rfl | ⟨hx, hxR⟩)
    · exact hm.2.le
    · have h0 : x ≠ 0 := by
        rintro rfl
        rw [h.run0, mem_radius, norm_zero] at hxR
        exact hR.ne hxR
      have h1 : x ≠ 1 := by
        rintro rfl
        rw [h.run1] at hxR
        obtain ⟨z, -, hz⟩ := hxR
        exact OnePoint.coe_ne_infty z hz
      obtain ⟨t, rfl⟩ := h.onto x ⟨lt_of_le_of_ne hx.1 h0.symm, lt_of_le_of_ne hx.2 h1⟩
      rw [h.run, mem_radius] at hxR
      refine h.mono.monotone (not_lt.1 fun hlt => ?_)
      exact (h4 t hlt).ne hxR

/-- A lift of the argument of the path is a lift of the argument of the ray. -/
theorem lift_path (h : Kap e κ) {θ : ℝ → ℝ} (hθ : e.path.argLift θ) (hn : ∀ t, e.η t ≠ 0) : e.physicalArg (θ ∘ κ) := by
  refine ⟨hθ.1.comp_continuous h.cont h.mem, fun t => ⟨hn t, ?_⟩⟩
  have h1 := (hθ.2 (κ t) (h.mem t)).2.2
  rw [h.run] at h1
  exact h1

/-- Rounding does not change a rate. -/
theorem rate_floor {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto (fun k => f k/Real.log k) atTop (𝓝 L)) (c : ℝ) :
    Tendsto (fun k => ((⌊(f k-c)/fullTurn⌋ : ℤ) : ℝ)/Real.log k) atTop (𝓝 (L/fullTurn)) := by
  have hz : ∀ a : ℝ, Tendsto (fun k => a/Real.log k) atTop (𝓝 0) := fun a => Real.tendsto_log_atTop.const_div_atTop a
  have h1 : Tendsto (fun k => (f k-c)/fullTurn/Real.log k) atTop (𝓝 (L/fullTurn)) := by
    have := (hf.sub (hz c)).div_const fullTurn
    rw [sub_zero] at this
    exact this.congr fun k => by ring
  have h2 : Tendsto (fun k => (f k-c)/fullTurn/Real.log k-1/Real.log k) atTop (𝓝 (L/fullTurn)) := by
    have := h1.sub (hz 1)
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with k hk
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (Int.sub_one_lt_floor _).le hk.le
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with k hk
    exact div_le_div_of_nonneg_right (Int.floor_le _) hk.le

/-- **The turns of the path of one ray.** -/
theorem turns_path {L : ℝ} (he : e ∈ N76_9Fin.RateSet L) : Turns L e.path := by
  obtain ⟨⟨hg, ht, hn⟩, hr⟩ := he
  obtain ⟨κ, h⟩ := exists_kap hg ht
  intro θ hθ j hj
  constructor
  · obtain ⟨h1, -⟩ := N74_1Access.lastRadius_mem (proper_path h hn) hj
    obtain ⟨t, h2⟩ := h.onto _ h1
    have h3 : Tendsto (fun R : ℝ => Real.log (R/4)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
    filter_upwards [h3.eventually_gt_atTop t, eventually_gt_atTop 0] with k h4 h5
    rw [← h2, firstRadius_path hg ht h h5]
    exact h.mono (h4.trans_le (N75_0Fin.timeStep e hg ht k h5).1)
  · refine (rate_floor (hr _ (lift_path h hθ hn)) (θ (e.path.lastRadius j))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    unfold roundedTurns
    rw [firstRadius_path hg ht h hk]
    rfl

/-- **Almost every trace is the path of a good ray.** -/
theorem ae_path {S : Set PlaneRay} {P : Measure PlaneRay} [IsProbabilityMeasure P]
    (h : ∀ᵐ e ∂P, e ∈ S ∧ (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) ∧ Continuous e.X) :
    ∀ᵐ A ∂P.map PlaneRay.path, ∃ e ∈ S, e.path = A := by
  set N := toMeasurable P {e | ¬(e ∈ S ∧ (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) ∧ Continuous e.X)}
  have hN : P N = 0 := by rw [measure_toMeasurable]; exact h
  have hsub : ∀ e ∉ N, e ∈ S ∧ (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) ∧ Continuous e.X :=
    fun e he => not_not.1 fun hh => he (subset_toMeasurable _ _ hh)
  have hA : MeasurableSet (N23_1Fin.decodeRay ⁻¹' Nᶜ) := N23_1Fin.measurable_decodeRay (measurableSet_toMeasurable _ _).compl
  have hf : Measurable (N24_5.pathM ∘ N23_1Fin.decodeRay) := N24_5.measurable_pathM.comp N23_1Fin.measurable_decodeRay
  have hp : P.map PlaneRay.path = P.map N24_5.pathM :=
    Measure.map_congr (h.mono fun e he => N24_5.path_eq_pathM (N24_5.mem_regSet he.2.1.1 he.2.1.2))
  rw [hp]
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := (InteractingSLE.analyticSet_nullMeasurableSet (hA.analyticSet_image hf)
    (P.map N24_5.pathM)).exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ e ∂P, N24_5.pathM e ∈ (N24_5.pathM ∘ N23_1Fin.decodeRay) '' (N23_1Fin.decodeRay ⁻¹' Nᶜ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with e he
    obtain ⟨-, h2, h3⟩ := hsub e he
    have h4 : N23_1Fin.decodeRay (N23_1Fin.encodeRay e) = e :=
      N23_1Fin.decode_encode ⟨N24_5.continuous_U_of_generated h2.1, N24_5.continuous_η_of_generated h2.1, h3⟩
    exact ⟨N23_1Fin.encodeRay e, by rw [mem_preimage, h4]; exact he, congrArg N24_5.pathM h4⟩
  have h2 : ∀ᵐ A ∂P.map N24_5.pathM, A ∈ Q := by
    refine (ae_map_iff N24_5.measurable_pathM.aemeasurable hQ2).2 ?_
    filter_upwards [h1, ae_of_ae_map N24_5.measurable_pathM.aemeasurable hQ3] with e h3 h4
    exact (iff_of_eq h4).2 h3
  filter_upwards [h2] with A hA'
  obtain ⟨c, hc, rfl⟩ := hQ1 hA'
  obtain ⟨h3, h4, -⟩ := hsub _ hc
  exact ⟨_, h3, N24_5.path_eq_pathM (N24_5.mem_regSet h4.1 h4.2)⟩

/-- **Almost every trace has the rate of 76.9.** -/
theorem traceStep : TraceStep := by
  intro q ρ μ hq _ hρ
  have := (N38_6Fin.wp_law' μ hq hρ).1
  have h := ae_path (S := N76_9Fin.RateSet (2*q*μ/(ρ+2))) ((N76_9Fin.ae_rateSet μ hq hρ).mono fun e he => ⟨he.1, ⟨he.1.1.1, he.1.1.2.1⟩, he.2⟩)
  filter_upwards [h] with A ⟨e, he, hA⟩
  rw [← hA]
  exact turns_path he

/-- **Node 76.7** from 76.6. -/
theorem n76_7_of (h : IGBlueprint.Lib.N76_6Fin.Goal) : IGBlueprint.Lib.N76_7Fin.Goal :=
  assembly meas_inv traceStep fun q ρ μ h1 h2 h3 => (h q ρ μ (Or.inl ⟨h1, h2, h3⟩)).1

/-- **Node 76.7** from 74.0 alone. -/
theorem n76_7_of_exchange (h : IGBlueprint.Lib.N74_0Fin.Goal) : IGBlueprint.Lib.N76_7Fin.Goal :=
  assembly meas_inv traceStep fun q ρ μ h1 h2 h3 => (N76_6Fin.low h q ρ μ h1 h2 h3).1

end IGBlueprint.Lib.N76_7Fin
