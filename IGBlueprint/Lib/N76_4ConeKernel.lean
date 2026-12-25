import IGBlueprint.Lib.N76_4ConeDrift

/-! The radial part of the drifted Brownian motion of `ℝ³` is Markov: conditionally on the radial path up to time
`s`, the position is distributed on its sphere with density proportional to `exp (m y₀)`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N76_4Cone

open IGBlueprint

def Sr (κ : ℝ) : ℝ≥0∞ := S (κ • e)

theorem Sr_ne_top (κ : ℝ) : Sr κ ≠ ⊤ := S_ne_top _

theorem Sr_ne_zero (κ : ℝ) : Sr κ ≠ 0 := S_ne_zero _

theorem measurable_Sr : Measurable Sr := by
  have : Sr = fun κ => ENNReal.ofReal (S (κ • e)).toReal :=
    funext fun κ => (ENNReal.ofReal_toReal (S_ne_top _)).symm
  rw [this]
  exact S_cont.measurable.ennreal_ofReal

/-- The law on the sphere of radius `r` with density proportional to `exp (m y₀)`. -/
def nu (m r : ℝ) (Φ : E → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ θ : sphere (0 : E) 1, Φ (r • (θ : E)) * ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) ∂σ) / Sr (m * r)

theorem measurable_nu (m : ℝ) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable fun r => nu m r Φ := by
  refine Measurable.div ?_ (measurable_Sr.comp (measurable_const_mul m))
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × sphere (0 : E) 1 =>
    Φ (p.1 • (p.2 : E)) * ENNReal.ofReal (Real.exp ⟪(m * p.1) • e, (p.2 : E)⟫)) ?_
  exact (hΦ.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))).mul (by fun_prop)

theorem nu_radial (m : ℝ) {r : ℝ} (hr : 0 ≤ r) (H : ℝ → ℝ≥0∞) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    nu m r (fun x => H ‖x‖ * Φ x) = H r * nu m r Φ := by
  unfold nu
  rw [← mul_div_assoc, ← lintegral_const_mul (H r)]
  · congr 1
    refine lintegral_congr fun θ => ?_
    show H ‖r • (θ : E)‖ * Φ (r • (θ : E)) * _ = _
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr, mul_assoc]
  · exact (hΦ.comp (measurable_subtype_coe.const_smul r)).mul (by fun_prop)

theorem nu_one (m r : ℝ) : nu m r (fun _ => 1) = 1 := by
  unfold nu
  simp_rw [one_mul]
  exact ENNReal.div_self (Sr_ne_zero _) (Sr_ne_top _)

theorem nu_zero (m : ℝ) (Φ : E → ℝ≥0∞) : nu m 0 Φ = Φ 0 := by
  unfold nu
  simp_rw [zero_smul, mul_zero]
  rw [lintegral_const_mul (Φ 0) (by fun_prop)]
  exact ENNReal.mul_div_cancel_right (Sr_ne_zero 0) (Sr_ne_top 0)

/-- The radial transition density. -/
def K (m t r r' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r' ^ 2 * (cg t * Real.exp (-(r ^ 2 + r' ^ 2) / (2 * t) - m ^ 2 * t / 2))) *
    Sr (r * r' / t) * Sr (m * r') / Sr (m * r)

theorem measurable_K (m t : ℝ) : Measurable fun p : ℝ × ℝ => K m t p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal
      (p.2 ^ 2 * (cg t * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * t) - m ^ 2 * t / 2))) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    fun_prop
  have h2 : Measurable fun p : ℝ × ℝ => Sr (p.1 * p.2 / t) :=
    measurable_Sr.comp ((measurable_fst.mul measurable_snd).div_const t)
  have h3 : Measurable fun p : ℝ × ℝ => Sr (m * p.2) := measurable_Sr.comp (measurable_snd.const_mul m)
  have h4 : Measurable fun p : ℝ × ℝ => Sr (m * p.1) := measurable_Sr.comp (measurable_fst.const_mul m)
  exact ((h1.mul h2).mul h3).div h4

theorem measurable_K_right (m t r : ℝ) : Measurable fun r' => K m t r r' :=
  Measurable.comp (g := fun p : ℝ × ℝ => K m t p.1 p.2) (f := fun r' : ℝ => (r, r')) (measurable_K m t)
    (measurable_const.prodMk measurable_id)

/-- **The intertwining relation.** -/
theorem intertwine (m : ℝ) {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    nu m r (fun x => ∫⁻ y, pd m t (y - x) * Φ y) = ∫⁻ r' in Ioi (0 : ℝ), K m t r r' * nu m r' Φ := by
  set c : ℝ → ℝ := fun u => cg t * Real.exp (-(r ^ 2 + u ^ 2) / (2 * t) - m ^ 2 * t / 2) with hc
  have hcpos : ∀ u, 0 ≤ c u := fun u => mul_nonneg (cg_pos ht).le (Real.exp_pos _).le
  have hinner : ∀ y : E, ⟪y, e⟫ = y 0 := fun y => by rw [real_inner_comm, inner_e]
  have hpt : ∀ (θ : sphere (0 : E) 1) (y : E), pd m t (y - r • (θ : E)) *
      ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) =
      ENNReal.ofReal (c ‖y‖) * ENNReal.ofReal (Real.exp (m * y 0)) *
        ENNReal.ofReal (Real.exp ⟪(r / t) • y, (θ : E)⟫) := fun θ y => by
    have h1 : ‖y - r • (θ : E) - (m * t) • e‖ ^ 2 =
        ‖y‖ ^ 2 - 2 * (r * ⟪y, (θ : E)⟫) + r ^ 2 - 2 * (m * t * (y 0 - r * (θ : E) 0)) + (m * t) ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
        inner_sub_left, real_inner_smul_left, hinner, real_inner_comm e, inner_e, norm_smul, norm_smul,
        norm_eq_of_mem_sphere θ, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hreal : cg t * Real.exp (-‖y - r • (θ : E) - (m * t) • e‖ ^ 2 / (2 * t)) *
        Real.exp ⟪(m * r) • e, (θ : E)⟫ = c ‖y‖ * Real.exp (m * y 0) * Real.exp ⟪(r / t) • y, (θ : E)⟫ := by
      rw [h1, real_inner_smul_left, inner_e, real_inner_smul_left]
      simp only [hc]
      rw [mul_assoc (cg t), mul_assoc (cg t), mul_assoc (cg t), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      field_simp
      ring
    unfold pd
    rw [← ENNReal.ofReal_mul (mul_nonneg (cg_pos ht).le (Real.exp_pos _).le), hreal,
      ← ENNReal.ofReal_mul (hcpos _), ← ENNReal.ofReal_mul (mul_nonneg (hcpos _) (Real.exp_pos _).le)]
  set g : E → ℝ≥0∞ := fun y => ENNReal.ofReal (c ‖y‖) * Sr (r * ‖y‖ / t) *
    (ENNReal.ofReal (Real.exp (m * y 0)) * Φ y) with hg
  have hy0 : Measurable fun y : E => y 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have hcm : Measurable fun y : E => ENNReal.ofReal (c ‖y‖) := by
    refine Measurable.ennreal_ofReal ?_
    simp only [hc]; fun_prop
  have hgm : Measurable g := (hcm.mul (measurable_Sr.comp (by fun_prop))).mul
    ((Measurable.ennreal_ofReal (by fun_prop)).mul hΦ)
  have hjoint : Measurable fun p : sphere (0 : E) 1 × E => pd m t (p.2 - r • (p.1 : E)) * Φ p.2 *
      ENNReal.ofReal (Real.exp ⟪(m * r) • e, (p.1 : E)⟫) := by
    refine ((Measurable.mul ((measurable_pd m t).comp ?_) (hΦ.comp measurable_snd))).mul (by fun_prop)
    exact measurable_snd.sub ((measurable_subtype_coe.comp measurable_fst).const_smul r)
  have hnum : ∫⁻ θ : sphere (0 : E) 1, (∫⁻ y, pd m t (y - r • (θ : E)) * Φ y) *
      ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) ∂σ = ∫⁻ y, g y := by
    have h1 : ∀ θ : sphere (0 : E) 1, (∫⁻ y, pd m t (y - r • (θ : E)) * Φ y) *
        ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) =
        ∫⁻ y, pd m t (y - r • (θ : E)) * Φ y * ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) := fun θ =>
      (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    simp_rw [h1]
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    refine lintegral_congr fun y => ?_
    have h2 : ∀ θ : sphere (0 : E) 1, pd m t (y - r • (θ : E)) * Φ y *
        ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) =
        (ENNReal.ofReal (c ‖y‖) * (ENNReal.ofReal (Real.exp (m * y 0)) * Φ y)) *
          ENNReal.ofReal (Real.exp ⟪(r / t) • y, (θ : E)⟫) := fun θ => by
      rw [mul_right_comm, hpt θ y]; ring
    simp_rw [h2]
    rw [lintegral_const_mul _ (S_integrand_cont _).measurable.ennreal_ofReal]
    have h3 : S ((r / t) • y) = Sr (r * ‖y‖ / t) := by
      rw [S_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hr ht.le), div_mul_eq_mul_div]
      rfl
    change _ * S ((r / t) • y) = _
    rw [h3, hg]
    ring
  have hpol : ∫⁻ y, g y = ∫⁻ r' in Ioi (0 : ℝ),
      ENNReal.ofReal (r' ^ 2 * c r') * Sr (r * r' / t) * Sr (m * r') * nu m r' Φ := by
    rw [lintegral_polar hgm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) < u := hu
    have h1 : ∀ θ : sphere (0 : E) 1, g (u • (θ : E)) = (ENNReal.ofReal (c u) * Sr (r * u / t)) *
        (Φ (u • (θ : E)) * ENNReal.ofReal (Real.exp ⟪(m * u) • e, (θ : E)⟫)) := fun θ => by
      have h2 : m * (u • (θ : E)) 0 = ⟪(m * u) • e, (θ : E)⟫ := by
        rw [real_inner_smul_left, inner_e, PiLp.smul_apply, smul_eq_mul, mul_assoc]
      simp only [hg]
      rw [h2, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hu0.le]
      ring
    simp_rw [h1]
    rw [lintegral_const_mul (ENNReal.ofReal (c u) * Sr (r * u / t))
      (f := fun θ : sphere (0 : E) 1 => Φ (u • (θ : E)) * ENNReal.ofReal (Real.exp ⟪(m * u) • e, (θ : E)⟫))
      ((hΦ.comp (measurable_subtype_coe.const_smul u)).mul (by fun_prop))]
    have h3 : Sr (m * u) * nu m u Φ = ∫⁻ θ : sphere (0 : E) 1,
        Φ (u • (θ : E)) * ENNReal.ofReal (Real.exp ⟪(m * u) • e, (θ : E)⟫) ∂σ :=
      ENNReal.mul_div_cancel (Sr_ne_zero _) (Sr_ne_top _)
    rw [← h3, ENNReal.ofReal_mul (sq_nonneg u)]
    ring
  change (∫⁻ θ : sphere (0 : E) 1, (∫⁻ y, pd m t (y - r • (θ : E)) * Φ y) *
    ENNReal.ofReal (Real.exp ⟪(m * r) • e, (θ : E)⟫) ∂σ) / Sr (m * r) = _
  rw [hnum, hpol, div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (Sr_ne_zero _))]
  refine lintegral_congr fun u => ?_
  simp only [K, hc, div_eq_mul_inv]
  ring

theorem lintegral_K (m : ℝ) {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r) (ht' : ∃ u : ℝ≥0, (u : ℝ) = t) :
    ∫⁻ r' in Ioi (0 : ℝ), K m t r r' = 1 := by
  obtain ⟨u, hu⟩ := ht'
  have h := intertwine m ht hr (Φ := fun _ => 1) measurable_const
  simp only [mul_one, nu_one] at h
  have hu0 : 0 < u := by rw [← NNReal.coe_pos, hu]; exact ht
  have h1 : ∀ x : E, ∫⁻ y, pd m t (y - x) = 1 := fun x => by
    rw [← hu]; exact lintegral_pd m hu0 x
  simp only [h1] at h
  rw [← h, nu_one]

/-! ### The conditional law of the position -/

/-- `F` depends on the paths up to time `s` only, and given `F` the position at time `s` is distributed on its sphere
by `nu`. -/
def Good (m : ℝ) (s : ℝ≥0) (F : Om → ℝ≥0∞) : Prop :=
  (∃ G : (Fin 3 → Iic s → ℝ) → ℝ≥0∞, Measurable G ∧ ∀ ω, F ω = G (past s ω)) ∧
    ∀ Φ : E → ℝ≥0∞, Measurable Φ → ∫⁻ ω, F ω * Φ (Y m s ω) ∂pm = ∫⁻ ω, F ω * nu m (R m s ω) Φ ∂pm

/-- Restriction of the past. -/
def res {a s : ℝ≥0} (h : a ≤ s) (x : Fin 3 → Iic s → ℝ) : Fin 3 → Iic a → ℝ :=
  fun i u => x i ⟨u.1, le_trans u.2 h⟩

theorem measurable_res {a s : ℝ≥0} (h : a ≤ s) : Measurable (res h) :=
  Measurable.of_eval fun i => Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply i)

theorem past_R (m : ℝ) {a s : ℝ≥0} (h : a ≤ s) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∃ G : (Fin 3 → Iic s → ℝ) → ℝ≥0∞, Measurable G ∧ ∀ ω, H (R m a ω) = G (past s ω) :=
  ⟨fun x => H ‖Yp m a (res h x)‖, hH.comp ((measurable_Yp m a).comp (measurable_res h)).norm, fun _ => rfl⟩

theorem Good.measurable {m : ℝ} {s : ℝ≥0} {F : Om → ℝ≥0∞} (h : Good m s F) : Measurable F := by
  obtain ⟨⟨G, hG, hFG⟩, -⟩ := h
  have : F = G ∘ past s := funext hFG
  rw [this]; exact hG.comp (measurable_past s)

theorem good_zero (m : ℝ) {F : Om → ℝ≥0∞}
    (hF : ∃ G : (Fin 3 → Iic (0 : ℝ≥0) → ℝ) → ℝ≥0∞, Measurable G ∧ ∀ ω, F ω = G (past 0 ω)) : Good m 0 F := by
  refine ⟨hF, fun Φ _ => lintegral_congr_ae ?_⟩
  filter_upwards [ae_Y_zero m] with ω h
  have : R m 0 ω = 0 := by simp [R, h]
  rw [this, nu_zero, h]

theorem step (m : ℝ) {s t : ℝ≥0} (ht : 0 < t) {F : Om → ℝ≥0∞} (hF : Good m s F) {Φ : E → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, F ω * Φ (Y m (s + t) ω) ∂pm =
      ∫⁻ ω, F ω * (∫⁻ r' in Ioi (0 : ℝ), K m t (R m s ω) r' * nu m r' Φ) ∂pm := by
  have hFm := hF.measurable
  obtain ⟨⟨G, hG, hFG⟩, hF2⟩ := hF
  have hΨ : Measurable fun x : E => ∫⁻ y, pd m t (y - x) * Φ y :=
    Measurable.lintegral_prod_right' (f := fun q : E × E => pd m t (q.2 - q.1) * Φ q.2)
      (((measurable_pd m t).comp (measurable_snd.sub measurable_fst)).mul (hΦ.comp measurable_snd))
  have h1 := step_increment m s ht hG hΦ
  simp only [← hFG] at h1
  rw [h1, hF2 _ hΨ]
  exact lintegral_congr fun ω => by
    rw [intertwine m (NNReal.coe_pos.2 ht) (show 0 ≤ R m s ω from norm_nonneg _) hΦ]

/-- A radial factor at the last time. -/
theorem Good.mul_radial {m : ℝ} {s : ℝ≥0} {F : Om → ℝ≥0∞} (hF : Good m s F) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    Good m s fun ω => F ω * H (R m s ω) := by
  obtain ⟨G, hG, hFG⟩ := hF.1
  obtain ⟨G', hG', hHG⟩ := past_R m le_rfl H hH (a := s) (s := s)
  refine ⟨⟨fun x => G x * G' x, hG.mul hG', fun ω => by show F ω * H (R m s ω) = _; rw [hFG, hHG]⟩, fun Φ hΦ => ?_⟩
  have h1 : ∀ ω, F ω * H (R m s ω) * Φ (Y m s ω) = F ω * (H ‖Y m s ω‖ * Φ (Y m s ω)) := fun ω => by
    rw [mul_assoc]; rfl
  simp_rw [h1]
  rw [hF.2 (fun x => H ‖x‖ * Φ x) ((hH.comp measurable_norm).mul hΦ)]
  exact lintegral_congr fun ω => by rw [nu_radial m (show 0 ≤ R m s ω from norm_nonneg _) H hΦ, mul_assoc]

theorem Good.mono {m : ℝ} {s s' : ℝ≥0} (hs : s ≤ s') {F : Om → ℝ≥0∞} (hF : Good m s F) : Good m s' F := by
  rcases hs.eq_or_lt with rfl | hlt
  · exact hF
  obtain ⟨t, rfl⟩ := exists_add_of_le hs
  have ht : 0 < t := by simpa using hlt
  obtain ⟨G, hG, hFG⟩ := hF.1
  refine ⟨⟨fun x => G (res (le_self_add : s ≤ s + t) x), hG.comp (measurable_res _), fun ω => by rw [hFG]; rfl⟩,
    fun Φ hΦ => ?_⟩
  have hn := measurable_nu m hΦ
  have h1 : ∀ ω, nu m (R m (s + t) ω) Φ = (fun x : E => nu m ‖x‖ Φ) (Y m (s + t) ω) := fun _ => rfl
  simp_rw [h1]
  rw [step m ht hF hΦ, step m ht hF (Φ := fun x => nu m ‖x‖ Φ) (hn.comp measurable_norm)]
  refine lintegral_congr fun ω => congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
  have hu0 : (0 : ℝ) ≤ u := (show (0 : ℝ) < u from hu).le
  have h2 := nu_radial m hu0 (fun v => nu m v Φ) (Φ := fun _ => 1) measurable_const
  simp only [mul_one, nu_one] at h2
  exact congrArg _ h2.symm

/-- Products of radial factors at finitely many times are good. -/
theorem good_prod (m : ℝ) {ι : Type*} [DecidableEq ι] (U : Finset ι) (τ : ι → ℝ≥0) (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ u, Measurable (f u)) :
    ∀ T : ℝ≥0, (∀ u ∈ U, τ u ≤ T) → Good m T fun ω => ∏ u ∈ U, f u (R m (τ u) ω) := by
  induction U using Finset.induction_on_max_value τ with
  | empty =>
      intro T _
      simp only [Finset.prod_empty]
      exact (good_zero m ⟨fun _ => 1, measurable_const, fun _ => rfl⟩).mono zero_le
  | insert a U' ha hmax ih =>
      intro T hT
      have h := (ih (τ a) hmax).mul_radial (hf a)
      have h' := h.mono (hT a (Finset.mem_insert_self _ _))
      simp only [Finset.prod_insert ha]
      simpa only [mul_comm] using h'

end IGBlueprint.Lib.N76_4Cone
