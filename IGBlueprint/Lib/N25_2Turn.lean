import IGBlueprint.Lib.N25_2Var

/-!
# Node 25.2, (R5): the phase of a proper field

* `exists_dyadic`: a function of `C_c^∞(B(z, 4ᴺ r))` equal to `1` on `B(z, r)` with energy at most
  `K₀ / N`: the mean of `N` cut-offs of Leo's `MQ.exists_cutoff_harm` at the scales `4ᵏ r`, whose
  gradients live on disjoint annuli.
* `tv_phase`: adding a uniform phase to the pinned restriction of `Dirichlet noise + k` moves its
  law by at most `√(exp(p² E(F)) − 1)` (Cameron–Martin along `c F`, `0 ≤ c < p`).
* `tv_phase_mix`: the same bound for an independent `K` in place of `k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Real Topology

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric InteractingSLE.GFF QuantumZipper QuantumZipper.K3

theorem fderiv_eq_zero_of_eq_one {F : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (h1 : ∀ w ∈ V, F w = 1) {x : ℂ} (hx : x ∈ V) : fderiv ℝ F x = 0 := by
  have : F =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hV.mem_nhds hx) fun w hw => h1 w hw
  rw [this.fderiv_eq, fderiv_const_apply]

/-- **Dyadic cut-off.** -/
theorem exists_dyadic : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ N : ℕ, 0 < N →
    ∃ F : ℂ → ℝ, F ∈ zeroSpace (ball z (4 ^ N * r)) ∧ (∀ w ∈ ball z r, F w = 1) ∧
      dirichletEnergyOn (ball z (4 ^ N * r)) F ≤ K₀ / N := by
  obtain ⟨K₀, hK₀⟩ := MQ.exists_cutoff_harm (ρ₁ := 1 / 4) (ρ₂ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) one_pos
  refine ⟨max K₀ 0, le_max_right _ _, ?_⟩
  intro z r hr N hN
  have hcut : ∀ k : ℕ, ∃ F : ℂ → ℝ, F ∈ zeroSpace (ball z (4 ^ (k + 1) * r)) ∧
      (∀ w ∈ ball z (4 ^ k * r), F w = 1) ∧
      dirichletEnergyOn (ball z (4 ^ (k + 1) * r)) F ≤ max K₀ 0 := by
    intro k
    obtain ⟨F, hF, hF1, hFE⟩ := hK₀ z (4 ^ (k + 1) * r) (by positivity) (fun _ => (1 : ℝ))
      (InnerProductSpace.harmonicOnNhd_const 1) 0 (fun w _ => by norm_num)
    refine ⟨F, hF, fun w hw => ?_, hFE.trans (le_max_left _ _)⟩
    rw [hF1 w (by rw [show (1 / 4 : ℝ) * (4 ^ (k + 1) * r) = 4 ^ k * r by ring]; exact hw)]
    norm_num
  choose Fk hFk hFk1 hFkE using hcut
  have hpow : ∀ k : ℕ, k < N → 4 ^ (k + 1) * r ≤ 4 ^ N * r := fun k hk =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hr.le
  have hmem : ∀ k ∈ Finset.range N, Fk k ∈ MarkovZB.zsSub (ball z (4 ^ N * r)) := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hFk k
    exact ⟨h1, h2, h3.trans (ball_subset_ball (hpow k (Finset.mem_range.1 hk)))⟩
  set F : ℂ → ℝ := (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Fk k with hFdef
  have hFmem : F ∈ MarkovZB.zsSub (ball z (4 ^ N * r)) :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ hmem)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨F, hFmem, fun w hw => ?_, ?_⟩
  · -- equal to one in the centre
    simp only [hFdef, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have : ∀ k ∈ Finset.range N, Fk k w = 1 := fun k _ => hFk1 k w
      (ball_subset_ball (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))) hw)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hNpos.ne']
  · -- the energy
    have hdiff : ∀ k, Differentiable ℝ (Fk k) := fun k =>
      (hFk k).1.differentiable (by simp)
    have hDk : ∀ k x, fderiv ℝ (Fk k) x ≠ 0 → 4 ^ k * r ≤ ‖x - z‖ ∧ ‖x - z‖ < 4 ^ (k + 1) * r := by
      intro k x hx
      constructor
      · by_contra h
        push Not at h
        exact hx (fderiv_eq_zero_of_eq_one isOpen_ball (hFk1 k)
          (by rw [mem_ball, dist_eq_norm]; exact h))
      · have := (hFk k).2.2 (support_fderiv_subset (𝕜 := ℝ) (f := Fk k) hx)
        rwa [mem_ball, dist_eq_norm] at this
    have hdisj : ∀ x, ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N, j ≠ k →
        fderiv ℝ (Fk j) x = 0 ∨ fderiv ℝ (Fk k) x = 0 := by
      intro x j _ k _ hjk
      by_contra h
      push Not at h
      obtain ⟨hj1, hj2⟩ := hDk j x h.1
      obtain ⟨hk1, hk2⟩ := hDk k x h.2
      rcases lt_or_gt_of_ne hjk with hl | hl
      · have : 4 ^ (j + 1) * r ≤ 4 ^ k * r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hr.le
        linarith
      · have : 4 ^ (k + 1) * r ≤ 4 ^ j * r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hr.le
        linarith
    have hfd : ∀ x, fderiv ℝ F x = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, fderiv ℝ (Fk k) x := by
      intro x
      rw [hFdef, fderiv_const_smul (Differentiable.sum (fun k _ => hdiff k) x),
        fderiv_sum (fun k _ => hdiff k x)]
    have hsq : ∀ x, ‖fderiv ℝ F x‖ ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ‖fderiv ℝ (Fk k) x‖ ^ 2 := by
      intro x
      rw [hfd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      congr 1
      by_cases hex : ∃ k ∈ Finset.range N, fderiv ℝ (Fk k) x ≠ 0
      · obtain ⟨k, hk, hne⟩ := hex
        have hz : ∀ j ∈ Finset.range N, j ≠ k → fderiv ℝ (Fk j) x = 0 := fun j hj hjk =>
          ((hdisj x j hj k hk hjk).resolve_right hne)
        rw [Finset.sum_eq_single_of_mem k hk hz,
          Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by rw [hz j hj hjk, norm_zero]; ring)]
      · push Not at hex
        rw [Finset.sum_eq_zero hex, norm_zero, Finset.sum_eq_zero (fun k hk => by
          rw [hex k hk, norm_zero]; ring)]
        ring
    have hint : ∀ k, Integrable fun x => ‖fderiv ℝ (Fk k) x‖ ^ 2 := fun k =>
      integrable_norm_fderiv_sq ((hFk k).1.of_le (by exact_mod_cast le_top)) (hFk k).2.1
    show dirichletEnergyOn (ball z (4 ^ N * r)) F ≤ max K₀ 0 / N
    rw [energy_eq_of_tsupport_subset hFmem.2.2]
    simp_rw [hsq]
    rw [integral_const_mul, integral_finset_sum _ (fun k _ => hint k)]
    have hk : ∀ k ∈ Finset.range N, (2 * π)⁻¹ * ∫ x, ‖fderiv ℝ (Fk k) x‖ ^ 2 ≤ max K₀ 0 := by
      intro k _
      rw [← energy_eq_of_tsupport_subset (hFk k).2.2]
      exact hFkE k
    have hsum : (2 * π)⁻¹ * ∑ k ∈ Finset.range N, ∫ x, ‖fderiv ℝ (Fk k) x‖ ^ 2 ≤
        N * max K₀ 0 := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _k ∈ Finset.range N, max K₀ 0 := Finset.sum_le_sum hk
        _ = N * max K₀ 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (2 * π)⁻¹ * ((N : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ∫ x, ‖fderiv ℝ (Fk k) x‖ ^ 2)
        = (N : ℝ)⁻¹ ^ 2 * ((2 * π)⁻¹ * ∑ k ∈ Finset.range N, ∫ x, ‖fderiv ℝ (Fk k) x‖ ^ 2) := by
          ring
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (N * max K₀ 0) := by gcongr
      _ = max K₀ 0 / N := by field_simp

/-- `phased g x t` only depends on the fractional part of `t`. -/
theorem phased_fract {V : Window} (hV : (points V).Nonempty) {g : Gauge} (hg : g.plane)
    (x : Fld V) (t : ℝ) : phased g x t = phased g x (Int.fract t) := by
  unfold phased
  conv_lhs => rw [← Int.fract_add_floor t]
  rw [mul_add, ← shift_fld_shift, mul_comm (period g) (⌊t⌋ : ℝ), pin_shift_int hV hg]

/-- **The phase at a fixed harmonic part.** -/
theorem tv_phase {W B : Window} (hB : (points B).Nonempty) (hadm : ZBAdmissible W)
    (hne : (points W).Nonempty) {g : Gauge} (hg : g.plane) (k : Fld W) {F : ℂ → ℝ}
    (hF : F ∈ zeroSpace (W : Set ℂ)) (hF1 : ∀ w ∈ points B, F w = 1) (hBW : B ≤ W) :
    tv (((gffLaw W fun _ => 0).prod unif).map fun p => g.pin (restrictDist B (p.1 + k)))
      (((gffLaw W fun _ => 0).prod unif).map fun p => phased g (restrictDist B (p.1 + k)) p.2) ≤
      Real.sqrt (Real.exp (period g ^ 2 * dirichletEnergyOn (W : Set ℂ) F) - 1) := by
  haveI := isProb_unif
  haveI : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
    isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  set μ := gffLaw W fun _ => 0
  have hR : Measurable (restrictDist (D := W) B) := measurable_restrictDist B
  have hpin := N25_2Pin.measurable_pin hB hg
  have hG : Measurable fun x : Fld W => g.pin (restrictDist B (x + k)) :=
    hpin.comp (hR.comp (measurable_add_fld k))
  have hH : Measurable fun p : Fld W × ℝ => g.pin (restrictDist B (p.1 + k)) :=
    hG.comp measurable_fst
  have hH' : Measurable fun p : Fld W × ℝ => phased g (restrictDist B (p.1 + k)) p.2 :=
    (measurable_phased hB hg).comp ((hR.comp ((measurable_add_fld k).comp measurable_fst)).prodMk
      measurable_snd)
  have hp := period_pos hg
  have hE0 : 0 ≤ dirichletEnergyOn (W : Set ℂ) F := by
    unfold dirichletEnergyOn
    exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  refine tv_prod_slice hH hH' fun t => ?_
  set c := period g * Int.fract t
  have hc0 : 0 ≤ c := mul_nonneg hp.le (Int.fract_nonneg t)
  have hc1 : c ≤ period g := by
    have := (Int.fract_lt_one t).le
    calc c ≤ period g * 1 := mul_le_mul_of_nonneg_left this hp.le
      _ = period g := mul_one _
  set f : MarkovZB.zsSub (W : Set ℂ) := ⟨c • F, (MarkovZB.zsSub (W : Set ℂ)).smul_mem c hF⟩
  have hreg : ∀ x : Fld W, restrictDist B (x + regular W f.1 + k) =
      shift (restrictDist B (x + k)) c := by
    intro x
    have hloc : LocallyIntegrableOn (c • F) (points W) :=
      (hF.1.continuous.const_smul c).continuousOn.locallyIntegrableOn W.isOpen.measurableSet
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, restrictDist_apply, restrictDist_apply, add_apply, add_apply,
      add_apply]
    show _ + regular W (c • F) _ + _ = _
    rw [regular_apply hloc, coe_testIncl hBW]
    unfold mass
    rw [← integral_const_mul]
    have : ∫ x, (c • F) x * φ x = ∫ x, c * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport (φ : ℂ → ℝ)
      · simp only [Pi.smul_apply, smul_eq_mul, hF1 x (φ.tsupport_subset hx), mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [this]; ring
  have e : (fun x : Fld W => phased g (restrictDist B (x + k)) t) =
      (fun x => g.pin (restrictDist B (x + k))) ∘ (· + regular W f.1) := by
    funext x
    simp only [Function.comp_apply]
    rw [phased_fract hB hg, show restrictDist B (x + regular W f.1 + k) = _ from hreg x]
    rfl
  rw [show (μ.map fun x => phased g (restrictDist B (x + k)) t) =
      (μ.map (· + regular W f.1)).map fun x => g.pin (restrictDist B (x + k)) by
    rw [Measure.map_map hG (measurable_add_fld _), ← e]]
  refine (tv_map_le hG).trans ?_
  rw [tv_comm]
  have hZ := isZeroBoundaryGFF_gffLaw_zero hadm
  have hb := tv_shift_zb hadm hne hZ f
  rw [Measure.map_id] at hb
  refine hb.trans (Real.sqrt_le_sqrt ?_)
  have hEf : dirichletEnergyOn (W : Set ℂ) f.1 = c ^ 2 * dirichletEnergyOn (W : Set ℂ) F :=
    energy_smul (hF.1.of_le (by exact_mod_cast le_top)) c
  rw [hEf]
  have : c ^ 2 * dirichletEnergyOn (W : Set ℂ) F ≤ period g ^ 2 * dirichletEnergyOn (W : Set ℂ) F :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hc1 2) hE0
  linarith [Real.exp_le_exp.2 this]

/-- **The phase of a proper field.** -/
theorem tv_phase_mix {W B : Window} (hB : (points B).Nonempty) (hadm : ZBAdmissible W)
    (hne : (points W).Nonempty) {g : Gauge} (hg : g.plane) {F : ℂ → ℝ}
    (hF : F ∈ zeroSpace (W : Set ℂ)) (hF1 : ∀ w ∈ points B, F w = 1) (hBW : B ≤ W)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z K : Ω → Fld W}
    (hZm : Measurable Z) (hKm : Measurable K) (hZ : IsZeroBoundaryGFF W Z P)
    (hind : IndepFun Z K P) :
    tv (P.map fun ω => g.pin (restrictDist B (Z ω + K ω)))
      ((P.prod unif).map fun q => phased g (restrictDist B (Z q.1 + K q.1)) q.2) ≤
      Real.sqrt (Real.exp (period g ^ 2 * dirichletEnergyOn (W : Set ℂ) F) - 1) := by
  haveI := isProb_unif
  haveI := measurableAdd₂_fld (U := W)
  have hR : Measurable (restrictDist (D := W) B) := measurable_restrictDist B
  have hpin := N25_2Pin.measurable_pin hB hg
  have hfst : (P.map fun ω => g.pin (restrictDist B (Z ω + K ω))) =
      (P.prod unif).map fun q => g.pin (restrictDist B (Z q.1 + K q.1)) := by
    have hm : Measurable fun ω => g.pin (restrictDist B (Z ω + K ω)) :=
      hpin.comp (hR.comp (hZm.add hKm))
    rw [show (fun q : Ω × ℝ => g.pin (restrictDist B (Z q.1 + K q.1))) =
      (fun ω => g.pin (restrictDist B (Z ω + K ω))) ∘ Prod.fst from rfl,
      ← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hfst]
  have hPZ : P.map Z = gffLaw W fun _ => 0 := map_eq_gffLaw_zero hadm hZ
  have hΦ : Measurable fun p : Fld W × (Fld W × ℝ) => g.pin (restrictDist B (p.2.1 + p.1)) :=
    hpin.comp (hR.comp ((measurable_fst.comp measurable_snd).add measurable_fst))
  have hΦ' : Measurable fun p : Fld W × (Fld W × ℝ) =>
      phased g (restrictDist B (p.2.1 + p.1)) p.2.2 :=
    (measurable_phased hB hg).comp
      ((hR.comp ((measurable_fst.comp measurable_snd).add measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have := tv_mix (Φ := fun x k _ => g.pin (restrictDist B (x + k)))
    (Φ' := fun x k t => phased g (restrictDist B (x + k)) t) (ν := unif) hZm hKm hind hΦ hΦ'
    (integrable_const (Real.sqrt (Real.exp (period g ^ 2 *
      dirichletEnergyOn (W : Set ℂ) F) - 1))) (Eventually.of_forall fun ω => by
        rw [hPZ]; exact tv_phase hB hadm hne hg (K ω) hF hF1 hBW)
  simpa using this

end IGBlueprint.Lib.N25_2
