import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N81_3FinTvb
import IGBlueprint.Lib.N22_1FinPost

/-! # Node 81.3: the limit of the conditional laws and the triviality of the tail

`tv_lim`: the conditional law of the recent circle converges to its law in total variation. `tail_trivial`: a variable read from every late tail is constant. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

variable {v m₀ m₁ : ℝ}

/-- The conditional laws at every level. -/
theorem exists_kernels (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) : ∃ K : ℕ → Tl → Measure ((ℝ → ℂ) × ℝ),
    (∀ n, Given (Q0.map (pr v m₀ m₁)) (circleTails n) (recentCircle S) (K n)) ∧
    ∀ (n : ℕ) (hn : (S : ℝ) < n), K n = kn hv hS hn m₀ m₁ := by
  have h : ∀ n : ℕ, ∃ K : Tl → Measure ((ℝ → ℂ) × ℝ), Given (Q0.map (pr v m₀ m₁)) (circleTails n) (recentCircle S) K ∧
      ∀ (hn : (S : ℝ) < n), K = kn hv hS hn m₀ m₁ := fun n => by
    by_cases hn : (S : ℝ) < n
    · exact ⟨_, given_recent hv hS hn, fun _ => rfl⟩
    · have hT := tails_measurable n
      have hR := recent_measurable (S : ℝ)
      have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
      have hb := borel_sample
      have hne : Nonempty EntranceSample := nonempty_of_isProbabilityMeasure Q0
      have h1 := N22_1Fin.given_condDistrib (P := Q0) (hT.comp hp).aemeasurable (aemeasurable_id (α := EntranceSample))
      exact ⟨_, N14_1.given_map hp hT hR (N73_1Fin.given_map_right h1 (hR.comp hp)), fun h => absurd h hn⟩
  choose K h1 h2 using h
  exact ⟨K, h1, h2⟩

theorem var_lim (hv : 0 < v) (S : ℝ≥0) (hS : 0 < S) :
    Tendsto (fun n : ℕ => if hn : (S : ℝ) < n then wrapErr (cut m₀ m₁ hv hS hn).vr else 0) atTop (𝓝 0) := by
  have hSn : Tendsto (fun n : ℕ => (n : ℝ) - S) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => v*((n : ℝ) - S)/2) atTop atTop := (hSn.const_mul_atTop hv).atTop_div_const two_pos
  refine (wrapErr_tendsto h1).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (S : ℝ)] with n hn
  rw [dite_eq_left hn]
  congr 1
  have h2 : (0 : ℝ) < v*(n-S) := mul_pos hv (sub_pos.2 hn)
  show _ = (((v*(n-S)).toNNReal*(v*(n-S)).toNNReal/((v*(n-S)).toNNReal+(v*(n-S)).toNNReal) : ℝ≥0) : ℝ)
  push_cast
  rw [Real.coe_toNNReal _ h2.le]
  field_simp
  norm_num

/-- **The conditional laws converge in total variation.** -/
theorem tv_lim (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) {K : ℕ → Tl → Measure ((ℝ → ℂ) × ℝ)}
    (hK : ∀ (n : ℕ) (hn : (S : ℝ) < n), K n = kn hv hS hn m₀ m₁) :
    ∀ᵐ X ∂Q0.map (pr v m₀ m₁), Tendsto (fun n => tv (K n (circleTails n X)) ((Q0.map (pr v m₀ m₁)).map (recentCircle S))) atTop (𝓝 0) := by
  have hsp : ∀ᵐ (X : ℝ → ℝ) ∂Q0.map (pr v m₀ m₁), Tendsto (fun n : ℕ => (X n - X (-(n : ℝ)))/n) atTop (𝓝 (m₀+m₁)) := by
    have hm : ∀ n : ℕ, Measurable fun X : ℝ → ℝ => (X n - X (-(n : ℝ)))/n := fun n => by
      have h1 : Measurable fun X : ℝ → ℝ => X n - X (-(n : ℝ)) := (measurable_pi_apply _).sub (measurable_pi_apply _)
      exact h1.div_const _
    exact (ae_map_iff pr_measurable.aemeasurable (measurableSet_tendsto (𝓝 (m₀+m₁)) hm)).2 speed
  filter_upwards [hsp] with X hx
  let δ : ℕ → ℝ := fun n => X n - X (-(n : ℝ))
  let r : ℕ → Path × Path → ℝ := fun n I => if hn : (S : ℝ) < n then (cut m₀ m₁ hv hS hn).rat (δ n) I else 1
  have hr1 : ∀ n, (Measurable (r n) ∧ ∀ I, 0 ≤ r n I) ∧ Integrable (r n) (inLaw S) ∧ ∫ I, r n I ∂inLaw S = 1 := fun n => by
    by_cases hn : (S : ℝ) < n
    · have : r n = (cut m₀ m₁ hv hS hn).rat (δ n) := funext fun I => dite_eq_left hn
      rw [this]
      exact ⟨⟨Cut.rat_meas _ _, Cut.rat_nonneg _ _⟩, Cut.rat_int _ _⟩
    · have : r n = fun _ => 1 := funext fun I => dite_eq_right hn
      rw [this]
      exact ⟨⟨measurable_const, fun _ => zero_le_one⟩, integrable_const _, by simp⟩
  have h1 := scheffe (L := inLaw S) (fun n => (hr1 n).1.1) (fun n => (hr1 n).1.2) (fun n => (hr1 n).2.1) (fun n => (hr1 n).2.2)
    (fun I => rat_lim hv hS hx I)
  have h2 := h1.add (var_lim (m₀ := m₀) (m₁ := m₁) hv S hS)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun n => tv_nonneg' _ _) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (S : ℝ)] with n hn
  rw [hK n hn, dite_eq_left hn]
  have : r n = (cut m₀ m₁ hv hS hn).rat (δ n) := funext fun I => dite_eq_left hn
  rw [this]
  exact tv_bound hv hS hn X

theorem le_tv {X : Type} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set X} (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ tv μ ν := by
  refine le_csSup ⟨1, ?_⟩ ⟨A, hA, rfl⟩
  rintro r ⟨B, -, rfl⟩
  have h1 : (μ B).toReal ≤ 1 := measureReal_le_one
  have h2 : (ν B).toReal ≤ 1 := measureReal_le_one
  exact abs_sub_le_iff.2 ⟨by linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν B).toReal)], by linarith [(ENNReal.toReal_nonneg : 0 ≤ (μ B).toReal)]⟩

/-- An event read from every late tail is independent of the recent circle. -/
theorem tail_indep (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) {E : Set EntranceSample} {N : ℕ} {A : ℕ → Set Tl}
    (hA : ∀ n ≥ N, MeasurableSet (A n)) (h : ∀ n ≥ N, ∀ᵐ x ∂Q0, x ∈ E ↔ circleTails n (pr v m₀ m₁ x) ∈ A n)
    {D : Set ((ℝ → ℂ) × ℝ)} (hD : MeasurableSet D) :
    Q0 (E ∩ (recentCircle S ∘ pr v m₀ m₁) ⁻¹' D) = Q0 E * Q0 ((recentCircle S ∘ pr v m₀ m₁) ⁻¹' D) := by
  have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
  have hR := recent_measurable (S : ℝ)
  obtain ⟨K, hK1, hK2⟩ := exists_kernels (m₀ := m₀) (m₁ := m₁) hv hS
  have hlim := ae_of_ae_map hp.aemeasurable (tv_lim (m₀ := m₀) (m₁ := m₁) hv hS hK2)
  have hLp : IsProbabilityMeasure ((Q0.map (pr v m₀ m₁)).map (recentCircle S)) := by
    rw [Measure.map_map hR hp]; exact prob_map' (hR.comp hp)
  have hLD : ((Q0.map (pr v m₀ m₁)).map (recentCircle S)) D = Q0 ((recentCircle S ∘ pr v m₀ m₁) ⁻¹' D) := by
    rw [Measure.map_map hR hp, Measure.map_apply (hR.comp hp) hD]
  set L := (Q0.map (pr v m₀ m₁)).map (recentCircle S)
  let φ : ℕ → EntranceSample → ℝ := fun n x => if hn : (S : ℝ) < n then (kn hv hS hn m₀ m₁ (circleTails n (pr v m₀ m₁ x)) D).toReal else 0
  have hφm : ∀ n, Measurable (φ n) := fun n => by
    by_cases hn : (S : ℝ) < n
    · have : φ n = fun x => (kn hv hS hn m₀ m₁ (circleTails n (pr v m₀ m₁ x)) D).toReal := funext fun x => dite_eq_left hn
      rw [this]
      exact (((Measure.measurable_coe hD).comp (kn_measurable hv hS hn)).comp ((tails_measurable n).comp hp)).ennreal_toReal
    · rw [show φ n = fun _ => 0 from funext fun x => dite_eq_right hn]; exact measurable_const
  have h1 : Tendsto (fun n => ∫ x in E, φ n x ∂Q0) atTop (𝓝 (∫ _x in E, (L D).toReal ∂Q0)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hφm n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun x => ?_)
      (ae_restrict_of_ae ?_)
    · by_cases hn : (S : ℝ) < n
      · have hpr := kn_prob (m₀ := m₀) (m₁ := m₁) hv hS hn (circleTails n (pr v m₀ m₁ x))
        rw [show φ n x = _ from dite_eq_left hn, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact measureReal_le_one
      · rw [show φ n x = 0 from dite_eq_right hn]; simp
    · filter_upwards [hlim] with x hx
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx (Eventually.of_forall fun n => dist_nonneg) ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (S : ℝ)] with n hn
      have hpr := kn_prob (m₀ := m₀) (m₁ := m₁) hv hS hn (circleTails n (pr v m₀ m₁ x))
      rw [show φ n x = _ from dite_eq_left hn, hK2 n hn, Real.dist_eq]
      exact le_tv _ _ hD
  have h2 : ∀ᶠ n : ℕ in atTop, ∫ x in E, φ n x ∂Q0 = (Q0 (E ∩ (recentCircle S ∘ pr v m₀ m₁) ⁻¹' D)).toReal := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (S : ℝ), eventually_ge_atTop N] with n hn hnN
    have hK := N73_1Fin.given_pull hp.aemeasurable (given_recent (m₀ := m₀) (m₁ := m₁) hv hS hn)
    have h3 := hK.2.2.2.2 (A n) D (hA n hnN) hD
    have hEA : E =ᵐ[Q0] (circleTails n ∘ pr v m₀ m₁) ⁻¹' A n := by
      filter_upwards [h n hnN] with x hx using propext hx
    have h4 : Q0 (E ∩ (recentCircle S ∘ pr v m₀ m₁) ⁻¹' D) = ∫⁻ x in E, kn hv hS hn m₀ m₁ (circleTails n (pr v m₀ m₁ x)) D ∂Q0 := by
      rw [measure_congr (hEA.inter (ae_eq_refl _)), Measure.restrict_congr_set hEA]
      exact h3
    rw [h4, ← integral_toReal]
    · exact integral_congr_ae (ae_of_all _ fun x => dite_eq_left hn)
    · exact ((((Measure.measurable_coe hD).comp (kn_measurable hv hS hn)).comp ((tails_measurable n).comp hp))).aemeasurable
    · refine ae_of_all _ fun x => ?_
      have hpr := kn_prob (m₀ := m₀) (m₁ := m₁) hv hS hn (circleTails n (pr v m₀ m₁ x))
      exact measure_lt_top _ _
  have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' (h2.mono fun n hn => hn.symm)) h1
  rw [setIntegral_const, hLD] at h3
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), h3, ENNReal.toReal_mul]
  rfl

end IGBlueprint.Lib.N81_3Fin
