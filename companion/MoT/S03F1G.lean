import MoT.S03F1F
import MoT.S03F1C

/-!
# F1, part G: pins with continuous potential

`Averages.pair_lim`, `Averages.test_lim`: the pairings of smooth averages converge to the double average
of the pin and to its potential. With part F: the field pinned at `σ` (`pin_aux`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}

/-! ## Potentials -/

/-- What is used of the pair (kernel, pin). -/
structure Good (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure σ
  bdd : ∃ R : ℝ, ∀ᵐ w ∂σ, ‖w‖ ≤ R
  cont : Continuous (pot K σ)
  mix : ∀ φ : Test U, Integrable (fun p : ℂ × ℂ => K p.1 p.2 * φ p.1) (volume.prod σ)

theorem pot_kerH (hi : ∀ z, Integrable (kerC z) σ) (z : ℂ) :
    pot kerH σ z = pot kerC σ z + pot kerC σ (star z) := by
  unfold pot
  rw [← integral_add (hi z) (hi _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [kerH_eq, kerC_star]

theorem mix_kerC [IsFiniteMeasure σ] (hb : ∃ R : ℝ, ∀ᵐ w ∂σ, ‖w‖ ≤ R) {φ : ℂ → ℝ} {M R : ℝ}
    (hφm : Measurable φ) (hM : ∀ z, |φ z| ≤ M) (hφ : ∀ z, R < ‖z‖ → φ z = 0) :
    Integrable (fun p : ℂ × ℂ => kerC p.1 p.2 * φ p.1) (volume.prod σ) := by
  obtain ⟨R', hR'⟩ := hb
  have := integrable_kerC_mix (σ := σ) (ψ := fun _ => 1) (N := 1) (R := max R R') hφm
    measurable_const hM (by simp) (fun z hz => hφ z ((le_max_left _ _).trans_lt hz))
    (by filter_upwards [hR'] with w hw h
        exact absurd (hw.trans (le_max_right _ _)) (not_le.2 h))
  simpa using this

theorem good_of_pin (hM : Flat U K) {V : Window} (hσ : IsPin V σ) : Good U K σ := by
  have := hσ.prob
  cases hM
  · refine ⟨hσ.prob, hσ.bdd, hσ.cont, fun φ => ?_⟩
    obtain ⟨M, -, hM⟩ := exists_bdd φ
    obtain ⟨R, -, hR⟩ := exists_ball φ
    exact mix_kerC hσ.bdd φ.continuous.measurable hM hR
  · refine ⟨hσ.prob, hσ.bdd, ?_, fun φ => ?_⟩
    · rw [show pot kerH σ = fun z => pot kerC σ z + pot kerC σ (star z) from
        funext (pot_kerH hσ.int)]
      exact hσ.cont.add (hσ.cont.comp continuous_star)
    · obtain ⟨M, -, hM⟩ := exists_bdd φ
      obtain ⟨R, -, hR⟩ := exists_ball φ
      have h1 := mix_kerC hσ.bdd φ.continuous.measurable hM hR
      have h2 := mix_kerC (φ := fun z => φ (star z)) (R := R) hσ.bdd
        (φ.continuous.comp continuous_star).measurable (fun z => hM _)
        fun z hz => hR _ (by rwa [norm_star])
      have h3 := (measurePreserving_star.prod (MeasurePreserving.id σ)).integrable_comp_of_integrable h2
      refine (h1.add h3).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd, id, star_star,
        kerH_eq, kerC_star]
      ring

theorem integrable_mul_cont (φ : Test U) {p : ℂ → ℝ} (hp : Continuous p) :
    Integrable fun z => φ z * p z :=
  (φ.continuous.mul hp).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- Fubini: average of the potential of `σ` over `φ` is the average of the potential of `φ` over `σ`. -/
theorem swap_pot (hs : ∀ z w, K z w = K w z) (hG : Good U K σ) (φ : Test U) :
    ∫ z, φ z * pot K σ z = ∫ u, potT K φ u ∂σ := by
  have := hG.prob
  have h1 := integral_integral_swap (f := fun z u => K z u * φ z) (hG.mix φ)
  have h2 : ∀ z, ∫ u, K z u * φ z ∂σ = φ z * pot K σ z := fun z => by
    rw [integral_mul_const, mul_comm]; rfl
  simp only [h2] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [hs])

theorem integrable_pot (hG : Good U K σ) : Integrable (pot K σ) σ := by
  have := hG.prob
  obtain ⟨R, hR⟩ := hG.bdd
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hG.cont.continuousOn
  refine Integrable.of_bound hG.cont.aestronglyMeasurable C ?_
  filter_upwards [hR] with w hw
  exact hC w (by simpa using hw)

/-! ## Limits along smooth averages -/

theorem close_int (φ : Test U) {f g : ℂ → ℝ} {R ε : ℝ} (hR : ∀ z, R < ‖z‖ → φ z = 0)
    (hf : Integrable fun z => φ z * f z) (hg : Integrable fun z => φ z * g z)
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |f z - g z| ≤ ε) :
    |(∫ z, φ z * f z) - ∫ z, φ z * g z| ≤ ε * ∫ z, |φ z| := by
  rw [← integral_sub hf hg, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_test φ).abs.const_mul ε)
    (Eventually.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ R
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h z (by simpa using hz)) (abs_nonneg _)
  · rw [hR z (not_le.1 hz)]; simp

theorem Averages.test_lim (hK : Ker U K) (hG : Good U K σ) {ρ : ℕ → Test U} (hρ : Averages K σ ρ)
    (φ : Test U) : Tendsto (fun n => pair K φ (ρ n)) atTop (𝓝 (∫ z, φ z * pot K σ z)) := by
  obtain ⟨R, -, hR⟩ := exists_ball φ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set I := ∫ z, |φ z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have h1 := Metric.tendstoUniformlyOn_iff.1 (hρ.lim R) (ε / (I + 1)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← integral_potT]
  refine (close_int φ hR (integrable_potT hK φ (ρ n)) (integrable_mul_cont φ hG.cont)
    fun z hz => ?_).trans_lt (b := ε / (I + 1) * I) ?_
  · have := (hN n hn z hz).le
    rwa [dist_comm, Real.dist_eq] at this
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

/-- `∬ ρ_n K ρ'_m → ∬ K dσ dσ`, for any two sequences of averages. -/
theorem Averages.pair_lim (hK : Ker U K) (hG : Good U K σ) {ρ ρ' : ℕ → Test U}
    (hρ : Averages K σ ρ) (hρ' : Averages K σ ρ') :
    Tendsto (fun p : ℕ × ℕ => pair K (ρ p.1) (ρ' p.2)) atTop (𝓝 (∫ u, pot K σ u ∂σ)) := by
  have := hG.prob
  obtain ⟨R, hR⟩ := hρ.bdd
  obtain ⟨R', hR'⟩ := hG.bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hρ'.lim R) (ε / 3)
    (by positivity))
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hρ.lim R') (ε / 3)
    (by positivity))
  refine ⟨(N', N), fun p hp => ?_⟩
  have h1 : |pair K (ρ p.1) (ρ' p.2) - ∫ z, ρ p.1 z * pot K σ z| ≤ ε / 3 := by
    rw [← integral_potT]
    refine (close_int (ρ p.1) (hR p.1) (integrable_potT hK _ _) (integrable_mul_cont _ hG.cont)
      (ε := ε / 3) fun z hz => ?_).trans (le_of_eq ?_)
    · have := (hN p.2 hp.2 z hz).le
      rwa [dist_comm, Real.dist_eq] at this
    · simp only [abs_of_nonneg (hρ.nonneg p.1 _)]
      rw [hρ.mass, mul_one]
  have hi : Integrable (fun u => potT K (ρ p.1) u) σ := by
    refine (hG.mix (ρ p.1)).integral_prod_right.congr (Eventually.of_forall fun u => ?_)
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [hK.symm])
  have h2 : |(∫ z, ρ p.1 z * pot K σ z) - ∫ u, pot K σ u ∂σ| ≤ ε / 3 := by
    rw [swap_pot hK.symm hG, ← integral_sub hi (integrable_pot hG), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε / 3) ?_).trans (le_of_eq (by simp))
    filter_upwards [hR'] with u hu
    have := (hN' p.1 hp.1 u (by simpa using hu)).le
    rwa [dist_comm] at this
  rw [Real.dist_eq]
  have h3 := abs_sub_le (pair K (ρ p.1) (ρ' p.2)) (∫ z, ρ p.1 z * pot K σ z) (∫ u, pot K σ u ∂σ)
  linarith

theorem diag_tendsto : Tendsto (fun n : ℕ => (n, n)) atTop atTop := by
  rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id

/-- **The pinned field**, given one sequence of smooth averages. -/
theorem pin_aux (hK : Ker U K) (hG : Good U K σ) {h : Ω → Fld U} (hh : IsFree U K P h)
    {ρ : ℕ → Test U} (hρ : Averages K σ ρ) :
    ∃ X : Ω → ℝ, IsMean K P h σ X ∧ IsGauss U (pinKer K σ) P fun ω => shift (h ω) (-X ω) := by
  have H := isFree_iff_gau.1 hh
  obtain ⟨X, hX, hlim⟩ := exists_mean hK hh hρ.mass (hρ.pair_lim hK hG hρ)
  refine ⟨X, ⟨hX, fun ρ' hρ' => ?_⟩, hh.prob, aemeasurable_shift hh.meas hX.neg, fun φ => ?_⟩
  · have h1 : Tendsto (fun n => eLpNorm (fun ω => h ω (ρ' n) - h ω (ρ n)) 2 P) atTop (𝓝 0) := by
      simp only [eLpNorm_avg hK hh (hρ'.mass _) (hρ.mass _)]
      have h2 := ((((hρ'.pair_lim hK hG hρ').comp diag_tendsto).sub
        (((hρ'.pair_lim hK hG hρ).comp diag_tendsto).const_mul 2)).add
        ((hρ.pair_lim hK hG hρ).comp diag_tendsto)).sqrt
      rw [show ∀ E : ℝ, E - 2 * E + E = 0 from fun E => by ring, Real.sqrt_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add hlim) (fun _ => bot_le) fun n => ?_
    have e : (fun ω => h ω (ρ' n) - X ω) =
        (fun ω => h ω (ρ' n) - h ω (ρ n)) + fun ω => h ω (ρ n) - X ω := by
      funext ω; simp
    simp only
    rw [e]
    exact eLpNorm_add_le ((H.aem _).sub (H.aem _)).aestronglyMeasurable
      ((H.aem _).sub hX).aestronglyMeasurable one_le_two
  · have h1 := pin_char hK hh hρ.mass hX hlim ((hρ.pair_lim hK hG hρ).comp diag_tendsto) φ
      (hρ.test_lim hK hG φ)
    have e := pair_pin hK φ (∫ u, pot K σ u ∂σ) (integrable_mul_cont φ hG.cont)
    show _ = charGaussian 0 (pair (fun z w => K z w - pot K σ z - pot K σ w + ∫ u, pot K σ u ∂σ) φ φ)
    rw [e, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [shift_eval]
    congr 1; ring

/-- `(h, σ)` is unique. -/
theorem IsMean.unique {h : Ω → Fld U} (hh : AEMeasurable h P) {X Y : Ω → ℝ} (hX : IsMean K P h σ X)
    (hY : IsMean K P h σ Y) {ρ : ℕ → Test U} (hρ : Averages K σ ρ) : X =ᵐ[P] Y := by
  have hm : ∀ n, AEMeasurable (fun ω => h ω (ρ n)) P := fun n =>
    (measurable_eval (ρ n)).comp_aemeasurable hh
  have h0 : eLpNorm (fun ω => X ω - Y ω) 2 P = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using (hX.lim ρ hρ).add (hY.lim ρ hρ)) fun n => ?_)
      bot_le
    have e : (fun ω => X ω - Y ω) =
        (fun ω => h ω (ρ n) - Y ω) - fun ω => h ω (ρ n) - X ω := by funext ω; simp
    rw [e, add_comm]
    exact eLpNorm_sub_le ((hm n).sub hY.meas).aestronglyMeasurable
      ((hm n).sub hX.meas).aestronglyMeasurable one_le_two
  change eLpNorm (X - Y) 2 P = 0 at h0
  rw [eLpNorm_eq_zero_iff (hX.meas.sub hY.meas).aestronglyMeasurable two_ne_zero] at h0
  filter_upwards [h0] with ω h
  exact sub_eq_zero.1 h

/-- The pinned field is free. -/
theorem IsGauss.free (hK : Ker U K) (hG : Good U K σ) {h : Ω → Fld U}
    (hh : IsGauss U (pinKer K σ) P h) : IsFree U K P h := by
  refine ⟨hh.prob, hh.meas, fun φ hφ => ?_⟩
  have e := pair_pin hK φ (∫ u, pot K σ u ∂σ) (integrable_mul_cont φ hG.cont)
  rw [hφ] at e
  rw [hh.char φ]
  show charGaussian 0 (pair (fun z w => K z w - pot K σ z - pot K σ w + ∫ u, pot K σ u ∂σ) φ φ) = _
  rw [e]; congr 1; ring

end MoT.S03F1
