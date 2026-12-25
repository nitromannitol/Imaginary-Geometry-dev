import MoT.S03F4N

/-!
# F4, part O: averages over pins; the shift of pinned fields
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}

/-- `|(u, φ)|² ≤ ‖u‖² ∬ φ K φ` for tests of mass zero. -/
theorem energy_bound (hM : Model U K) {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G)
    {φ : Test U} (hφ : ∫ z, φ z = 0) : (∫ z, u z * φ z) ^ 2 ≤ gradE U G * pair K φ φ := by
  obtain ⟨P, hP⟩ := exists_free_aux hM
  obtain ⟨X, hX, hE⟩ := dir_model hM hP hu
  have H := cg_of_free hM.ker hP
  have hφ' : φ ∈ neutral U := hφ
  have h1 := hX.cov φ hφ'
  have m1 := hX.memLp H
  have m2 := H.memLp hφ'
  have h2 := (isFree_iff_gau.1 hP).sq hM.ker hφ'
  rw [← h1, ← hE, ← h2]
  have h3 := abs_real_inner_le_norm (m1.toLp X) (m2.toLp _)
  have ein : ∀ {Z W : Fld U → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P),
      inner ℝ (hZ.toLp Z) (hW.toLp W) = ∫ ω, Z ω * W ω ∂P := by
    intro Z W hZ hW
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hZ.coeFn_toLp, hW.coeFn_toLp] with ω a b
    rw [a, b]; simp [mul_comm]
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ein, ein, ein] at h4
  simpa only [sq] using h4

theorem test_sub_int (u : ℂ → ℝ) (hu : LocallyIntegrableOn u (points U)) (φ ψ : Test U) :
    ∫ z, u z * (φ - ψ : Test U) z = (∫ z, u z * φ z) - ∫ z, u z * ψ z := by
  rw [← integral_sub (integrable_mul_test hu φ) (integrable_mul_test hu ψ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show u z * (φ z - ψ z) = _
  ring

theorem mean_exists_aux (hM : Flat U K) (hσ : IsPin U σ) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir U) U u G) : ∃ c, IsAvg (U := U) K σ u c := by
  have hK := hM.model.ker
  have hG := good_of_pin hM hσ
  obtain ⟨ρ, hρ⟩ := exists_averages hM hσ
  have hE := gradE_nonneg U G
  -- the averages over two sequences are close
  have key : ∀ {ρ₁ ρ₂ : ℕ → Test U}, Averages K σ ρ₁ → Averages K σ ρ₂ →
      Tendsto (fun p : ℕ × ℕ => (∫ z, u z * ρ₁ p.1 z) - ∫ z, u z * ρ₂ p.2 z) atTop (𝓝 0) := by
    intro ρ₁ ρ₂ h₁ h₂
    have d1 : Tendsto (fun p : ℕ × ℕ => (p.1, p.1)) atTop atTop :=
      diag_tendsto.comp (by rw [← prod_atTop_atTop_eq]; exact tendsto_fst)
    have d2 : Tendsto (fun p : ℕ × ℕ => (p.2, p.2)) atTop atTop :=
      diag_tendsto.comp (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd)
    have hp : Tendsto (fun p : ℕ × ℕ => pair K (ρ₁ p.1 - ρ₂ p.2 : Test U) (ρ₁ p.1 - ρ₂ p.2 : Test U))
        atTop (𝓝 0) := by
      simp only [pair_sub_sub hK]
      have h3 := (((h₁.pair_lim hK hG h₁).comp d1).sub ((h₁.pair_lim hK hG h₂).const_mul 2)).add
        ((h₂.pair_lim hK hG h₂).comp d2)
      rw [show ∀ E : ℝ, E - 2 * E + E = 0 from fun E => by ring] at h3
      exact h3
    have h4 := (hp.const_mul (gradE U G)).sqrt
    rw [mul_zero, Real.sqrt_zero] at h4
    refine squeeze_zero_norm (fun p => ?_) h4
    rw [← test_sub_int u hu.loc, Real.norm_eq_abs]
    refine Real.abs_le_sqrt (energy_bound hM.model hu ?_)
    show ∫ z, (ρ₁ p.1 z - ρ₂ p.2 z) = 0
    rw [integral_sub (integrable_test _) (integrable_test _), h₁.mass, h₂.mass, sub_self]
  have hC : CauchySeq fun n => ∫ z, u z * ρ n z := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa [Real.dist_eq] using (key hρ hρ).abs
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨c, fun ρ' hρ' => ?_⟩
  have h5 := ((key hρ' hρ).comp diag_tendsto).add hc
  rw [zero_add] at h5
  exact h5.congr fun n => by simp only [Function.comp]; ring

/-! ## Pinned fields -/

/-- A centered Gaussian field. -/
theorem cg_of_gauss {h : Ω → Fld U} (hh : IsGauss U K P h) :
    CG ⊤ P h ∧ ∀ φ, ∫ ω, h ω φ ^ 2 ∂P = pair K φ φ := by
  have := hh.prob
  have ha : ∀ φ : Test U, AEMeasurable (fun ω => h ω φ) P := fun φ =>
    (measurable_eval φ).comp_aemeasurable hh.meas
  have hl := fun φ : Test U => law_of_char (ha φ) (V := pair K φ φ) fun t => by
    have h1 := hh.char (t • φ)
    have h2 : pair K (t • φ : Test U) (t • φ : Test U) = t ^ 2 * pair K φ φ := by
      unfold pair
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show K z w * (t * φ z) * (t * φ w) = _
      ring
    rw [h2] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_smul, smul_eq_mul]
  exact ⟨⟨hh.prob, hh.meas, fun φ _ => ⟨_, (hl φ).2⟩⟩,
    fun φ => (moments_of_law (ha φ) (hl φ).1 (hl φ).2).2.2⟩

/-- From pairings of mass zero to all pairings, with the pinned representative `u - c`. -/
theorem dir_pinned {h : Ω → Fld U} (H : CG ⊤ P h) {u : ℂ → ℝ}
    (hu : LocallyIntegrableOn u (points U)) {X : Ω → ℝ} (hX : IsDir (neutral U) P h u X)
    {ρ : ℕ → Test U} (hm : ∀ n, ∫ z, ρ n z = 1)
    (hv : Tendsto (fun n => ∫ ω, h ω (ρ n) ^ 2 ∂P) atTop (𝓝 0)) {c : ℝ}
    (hc : Tendsto (fun n => ∫ z, u z * ρ n z) atTop (𝓝 c)) :
    IsDir ⊤ P h (fun z => u z - c) X := by
  have H0 : CG (neutral U) P h := ⟨H.prob, H.meas, fun φ _ => H.gauss φ trivial⟩
  obtain ⟨φ₀, -, hφ₀⟩ := hX.lim
  have mX := hX.memLp H0
  refine ⟨hX.meas, ⟨φ₀, fun _ => trivial, hφ₀⟩, fun φ _ => ?_⟩
  set m := ∫ z, φ z with hmd
  have mφ := H.memLp (φ := φ) trivial
  have h1 : ∀ n, ∫ ω, X ω * h ω φ ∂P =
      (∫ z, u z * φ z) - m * (∫ z, u z * ρ n z) + m * ∫ ω, X ω * h ω (ρ n) ∂P := by
    intro n
    have mρ := H.memLp (φ := ρ n) trivial
    have h0 : (φ - m • ρ n) ∈ neutral U := by
      show ∫ z, (φ z - m * ρ n z) = 0
      rw [integral_sub (integrable_test _) ((integrable_test _).const_mul m), integral_const_mul, hm]
      ring
    have h2 := hX.cov _ h0
    have e1 : ∀ ω, X ω * h ω (φ - m • ρ n) = X ω * h ω φ - m * (X ω * h ω (ρ n)) := fun ω => by
      rw [map_sub, map_smul, smul_eq_mul]; ring
    have e2 : ∀ z, u z * (φ - m • ρ n : Test U) z = u z * φ z - m * (u z * ρ n z) := fun z => by
      show u z * (φ z - m * ρ n z) = _
      ring
    simp only [e1, e2] at h2
    rw [integral_sub (int_mul mX mφ) ((int_mul mX mρ).const_mul m), integral_const_mul,
      integral_sub (integrable_mul_test hu φ) ((integrable_mul_test hu (ρ n)).const_mul m),
      integral_const_mul] at h2
    linarith
  have h3 : Tendsto (fun n => ∫ ω, X ω * h ω (ρ n) ∂P) atTop (𝓝 0) := by
    have h4 := (hv.const_mul (∫ ω, X ω ^ 2 ∂P)).sqrt
    rw [mul_zero, Real.sqrt_zero] at h4
    refine squeeze_zero_norm (fun n => ?_) h4
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have mρ := H.memLp (φ := ρ n) trivial
    have h5 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (mX.toLp X) (mρ.toLp _)) 2
    have ein : ∀ {Z W : Ω → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P),
        inner ℝ (hZ.toLp Z) (hW.toLp W) = ∫ ω, Z ω * W ω ∂P := by
      intro Z W hZ hW
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hZ.coeFn_toLp, hW.coeFn_toLp] with ω a b
      rw [a, b]; simp [mul_comm]
    rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ein, ein, ein] at h5
    simpa only [sq] using h5
  have h6 := ((hc.const_mul m).const_sub (∫ z, u z * φ z)).add (h3.const_mul m)
  have h7 := tendsto_nhds_unique (tendsto_const_nhds.congr h1) h6
  rw [h7, mul_zero, add_zero]
  have e3 : ∀ z, (u z - c) * φ z = u z * φ z - c * φ z := fun z => by ring
  simp only [e3]
  rw [integral_sub (integrable_mul_test hu φ) ((integrable_test φ).const_mul c), integral_const_mul]
  ring

theorem shift_gen (hM : Model U K) {h : Ω → Fld U} (hf : IsFree U K P h) (H : CG ⊤ P h) {u : ℂ → ℝ}
    {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) {ρ : ℕ → Test U} (hm : ∀ n, ∫ z, ρ n z = 1)
    (hv : Tendsto (fun n => ∫ ω, h ω (ρ n) ^ 2 ∂P) atTop (𝓝 0)) {c : ℝ}
    (hc : Tendsto (fun n => ∫ z, u z * ρ n z) atTop (𝓝 c)) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map h = P.map (fun ω => h ω + regular U fun z => u z - c) ∧
      Equi (P.map fun ω => h ω + regular U fun z => u z - c) (P.map h) := by
  obtain ⟨X, hX, hE⟩ := dir_model hM hf hu
  have h1 := law_field H (u := fun z => u z - c)
    (hu.loc.sub (continuous_const.locallyIntegrable.locallyIntegrableOn _))
    (dir_pinned H hu.loc hX hm hv hc)
  rw [hE] at h1
  exact ⟨X, hX, hE, h1, equi_of_tilt hX.meas H.meas h1⟩

/-- `∫ ρ_n (Kσ) → ∬ K dσ dσ`. -/
theorem pot_lim (hK : Ker U K) (hG : Good U K σ) {ρ : ℕ → Test U} (hρ : Averages K σ ρ) :
    Tendsto (fun n => ∫ z, ρ n z * pot K σ z) atTop (𝓝 (∫ u, pot K σ u ∂σ)) := by
  have h1 := hρ.pair_lim hK hG hρ
  rw [Metric.tendsto_atTop] at h1 ⊢
  intro ε hε
  obtain ⟨⟨N, M⟩, hN⟩ := h1 (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  refine lt_of_le_of_lt (le_of_tendsto ((hρ.test_lim hK hG (ρ n)).dist tendsto_const_nhds) ?_)
    (half_lt_self hε)
  filter_upwards [eventually_ge_atTop M] with m hm
  exact (hN (n, m) ⟨hn, hm⟩).le

theorem shift_pin_aux (hM : Flat U K) (hσ : IsPin U σ) {h : Ω → Fld U}
    (hh : IsGauss U (pinKer K σ) P h) {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) {c : ℝ}
    (hc : IsAvg (U := U) K σ u c) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map h = P.map (fun ω => h ω + regular U fun z => u z - c) ∧
      Equi (P.map fun ω => h ω + regular U fun z => u z - c) (P.map h) := by
  have hK := hM.model.ker
  have hG := good_of_pin hM hσ
  obtain ⟨ρ, hρ⟩ := exists_averages hM hσ
  obtain ⟨H, hq⟩ := cg_of_gauss hh
  refine shift_gen hM.model (IsGauss.free hK hG hh) H hu hρ.mass ?_ (hc ρ hρ)
  have e : ∀ n, ∫ ω, h ω (ρ n) ^ 2 ∂P = pair K (ρ n) (ρ n) - 2 * (∫ z, ρ n z * pot K σ z) +
      ∫ u, pot K σ u ∂σ := by
    intro n
    have h1 := pair_pin hK (ρ n) (∫ u, pot K σ u ∂σ) (integrable_mul_cont (ρ n) hG.cont)
    rw [hρ.mass] at h1
    rw [hq]
    refine Eq.trans h1 ?_
    ring
  simp only [e]
  have h2 := (((hρ.pair_lim hK hG hρ).comp diag_tendsto).sub ((pot_lim hK hG hρ).const_mul 2)).add_const
    (∫ u, pot K σ u ∂σ)
  rw [show ∀ E : ℝ, E - 2 * E + E = 0 from fun E => by ring] at h2
  exact h2

theorem shift_pin_smooth_aux (hM : Model U K) (ρ : Test U) (hρ : ∫ z, ρ z = 1) {h : Ω → Fld U}
    (hh : IsGauss U (pinT K ρ) P h) {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map h = P.map (fun ω => h ω + regular U fun z => u z - ∫ w, u w * ρ w) ∧
      Equi (P.map fun ω => h ω + regular U fun z => u z - ∫ w, u w * ρ w) (P.map h) := by
  have hK := hM.ker
  obtain ⟨H, hq⟩ := cg_of_gauss hh
  have hp := fun φ : Test U => pair_pin hK φ (pair K ρ ρ) (integrable_potT hK φ ρ)
  have hf : IsFree U K P h := by
    refine ⟨hh.prob, hh.meas, fun φ hφ => ?_⟩
    have h1 := hp φ
    rw [hφ] at h1
    rw [hh.char φ]
    congr 1
    refine Eq.trans h1 ?_
    ring
  refine shift_gen hM hf H hu (ρ := fun _ => ρ) (fun _ => hρ) ?_ tendsto_const_nhds
  have e : ∫ ω, h ω ρ ^ 2 ∂P = 0 := by
    rw [hq]
    have h1 := hp ρ
    rw [hρ, integral_potT] at h1
    refine Eq.trans h1 ?_
    ring
  rw [e]
  exact tendsto_const_nhds

end MoT.S03F4
