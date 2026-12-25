import MoT.S03A1AL

/-!
# A1a, part M: the averages over `n < s < 2n`, along `n = 2^j`

`app_rate`: `E |∫ f dA_n - X_f| ≤ C e^{-β n}`. `seq_ae`: so `∫ f dA_{2^j} → X_f` almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {P : Measure (Fld U)} {γ : ℝ}

/-- The scales `n < s < 2n`. -/
def scl (n : ℕ) : Measure ℝ := volume.restrict (Ioc (n : ℝ) (2 * n))

instance (n : ℕ) : IsFiniteMeasure (scl n) := by unfold scl; infer_instance

theorem scl_univ (n : ℕ) : (scl n).real univ = n := by
  unfold scl
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)]
  ring

/-- `f · density` as a function of scale, point and field. -/
def tri (γ : ℝ) (U : Window) (f : ℂ → ℝ) (p : ℝ × (ℂ × Fld U)) : ℝ := f p.2.1 * molDens γ bulkBump p.2.2 p.1 p.2.1

theorem measurable_tri {f : ℂ → ℝ} (hf : Measurable f) : Measurable (tri γ U f) :=
  (hf.comp (measurable_fst.comp measurable_snd)).mul ((measurable_molDens isMoll_bulkBump γ U).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

theorem integrable_tri [IsProbabilityMeasure P] {f : ℂ → ℝ} (hf : Measurable f) {s₀ B : ℝ}
    (h1 : ∀ s, s₀ ≤ s → OK P γ bulkBump f s) (h2 : ∀ s, s₀ ≤ s → OK P γ bulkBump (fun z => |f z|) s)
    (hB : ∀ s, s₀ ≤ s → ∫ h, ms γ bulkBump (fun z => |f z|) s h ∂P ≤ B) {n : ℕ} (hn : s₀ ≤ n) :
    Integrable (tri γ U f) ((scl n).prod (volume.prod P)) := by
  have hms := (measurable_tri (γ := γ) (U := U) hf).aestronglyMeasurable (μ := (scl n).prod (volume.prod P))
  have hs : ∀ᵐ s ∂scl n, s₀ ≤ s := by
    unfold scl
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hn.trans hs.1.le
  rw [integrable_prod_iff hms]
  refine ⟨hs.mono fun s hs => h1 s hs, Integrable.of_bound hms.norm.integral_prod_right' B (hs.mono fun s hs => ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_trans (le_of_eq ?_) (hB s hs)
  have e : ∀ p : ℂ × Fld U, ‖tri γ U f (s, p)‖ = |f p.1| * molDens γ bulkBump p.2 s p.1 := fun p => by
    unfold tri
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (molDens_nonneg _ _ _ _ _)]
  simp_rw [e]
  exact integral_prod_symm _ (h2 s hs)

/-- The density of `areaApp`. -/
def rho (γ : ℝ) (h : Fld U) (n : ℕ) (z : ℂ) : ℝ := (n : ℝ)⁻¹ * ∫ s, molDens γ bulkBump h s z ∂scl n

theorem rho_nonneg (h : Fld U) (n : ℕ) (z : ℂ) : 0 ≤ rho γ h n z :=
  mul_nonneg (inv_nonneg.2 n.cast_nonneg) (integral_nonneg fun _ => molDens_nonneg _ _ _ _ _)

theorem measurable_rho (h : Fld U) (n : ℕ) : Measurable (rho γ h n) := by
  have h1 : Measurable fun p : ℂ × ℝ => molDens γ bulkBump h p.2 p.1 :=
    (measurable_molDens isMoll_bulkBump γ U).comp ((measurable_snd.prodMk measurable_fst).prodMk measurable_const)
  exact (h1.stronglyMeasurable.integral_prod_right (ν := scl n)).measurable.const_mul _

theorem areaApp_eq (h : Fld U) (n : ℕ) :
    areaApp γ h n = (volume.restrict (points U)).withDensity fun z => ENNReal.ofReal (rho γ h n z) := by
  unfold areaApp rho scl
  congr 1
  funext z
  rw [intervalIntegral.integral_of_le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)]
  rfl

/-- For a field for which `f · density` is integrable in scale and point. -/
theorem app_eq {h : Fld U} {f : ℂ → ℝ} (hU : ∀ z ∉ points U, f z = 0) {n : ℕ}
    (hi : Integrable (fun p : ℝ × ℂ => f p.2 * molDens γ bulkBump h p.1 p.2) ((scl n).prod volume)) :
    Integrable (fun z => rho γ h n z * f z) ∧ ∫ z, f z ∂areaApp γ h n = (n : ℝ)⁻¹ * ∫ s, ms γ bulkBump f s h ∂scl n := by
  have e : ∀ z, rho γ h n z * f z = (n : ℝ)⁻¹ * ∫ s, f z * molDens γ bulkBump h s z ∂scl n := fun z => by
    unfold rho; rw [integral_const_mul]; ring
  constructor
  · simp_rw [e]
    exact hi.integral_prod_right.const_mul _
  · rw [areaApp_eq, integral_withDensity_eq_integral_toReal_smul (measurable_rho h n).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (rho_nonneg _ _ _), smul_eq_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hU z hz, mul_zero]]
    simp_rw [e]
    rw [integral_const_mul]
    congr 1
    exact (integral_integral_swap hi).symm

theorem ae_scale [SFinite P] {f : ℂ → ℝ} {n : ℕ} (hi : Integrable (tri γ U f) ((scl n).prod (volume.prod P))) :
    ∀ᵐ h ∂P, Integrable (fun p : ℝ × ℂ => f p.2 * molDens γ bulkBump h p.1 p.2) ((scl n).prod volume) :=
  ((measurePreserving_prodAssoc (scl n) (volume : Measure ℂ) P).integrable_comp_of_integrable hi).prod_left_ae

theorem int_ms [SFinite P] {f : ℂ → ℝ} {n : ℕ} (hi : Integrable (tri γ U f) ((scl n).prod (volume.prod P))) :
    Integrable (fun p : ℝ × Fld U => ms γ bulkBump f p.1 p.2) ((scl n).prod P) := by
  have h1 : MeasurePreserving (fun q : (ℝ × Fld U) × ℂ => (q.1.1, (q.2, q.1.2))) (((scl n).prod P).prod volume)
      ((scl n).prod ((volume : Measure ℂ).prod P)) :=
    ((MeasurePreserving.id (scl n)).prod (Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure ℂ)))).comp
      (measurePreserving_prodAssoc (scl n) P (volume : Measure ℂ))
  exact (h1.integrable_comp_of_integrable hi).integral_prod_left

/-- **The averages converge with the rate.** -/
theorem app_rate [IsProbabilityMeasure P] {f : ℂ → ℝ} (hU : ∀ z ∉ points U, f z = 0) {X : Fld U → ℝ} (hX : Integrable X P)
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hi : Integrable (tri γ U f) ((scl n).prod (volume.prod P)))
    (hD : ∀ s, (n : ℝ) ≤ s → d1 P (ms γ bulkBump f s) X ≤ D) :
    Integrable (fun h => ∫ z, f z ∂areaApp γ h n) P ∧ d1 P (fun h => ∫ z, f z ∂areaApp γ h n) X ≤ D := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := int_ms hi
  have hsm := hm.prod_left_ae
  have e : ∀ᵐ h ∂P, ∫ z, f z ∂areaApp γ h n = (n : ℝ)⁻¹ * ∫ s, ms γ bulkBump f s h ∂scl n :=
    (ae_scale hi).mono fun h hh => (app_eq hU hh).2
  refine ⟨(hm.integral_prod_right.const_mul _).congr (e.mono fun h hh => hh.symm), ?_⟩
  have hXp : Integrable (fun p : ℝ × Fld U => X p.2) ((scl n).prod P) := hX.comp_snd _
  have hd := (hm.sub hXp).abs
  have hc : Integrable (fun h => ∫ z, f z ∂areaApp γ h n) P :=
    (hm.integral_prod_right.const_mul _).congr (e.mono fun h hh => hh.symm)
  have b1 : ∀ᵐ h ∂P, |(∫ z, f z ∂areaApp γ h n) - X h| ≤ (n : ℝ)⁻¹ * ∫ s, |ms γ bulkBump f s h - X h| ∂scl n := by
    filter_upwards [e, hsm] with h h1 h2
    have h3 : (∫ z, f z ∂areaApp γ h n) - X h = (n : ℝ)⁻¹ * ∫ s, (ms γ bulkBump f s h - X h) ∂scl n := by
      rw [integral_sub h2 (integrable_const _), integral_const, scl_univ, h1, smul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hn0.ne', one_mul]
    rw [h3, abs_mul, abs_of_pos (inv_pos.2 hn0)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.2 hn0).le
  calc d1 P (fun h => ∫ z, f z ∂areaApp γ h n) X ≤ ∫ h, (n : ℝ)⁻¹ * ∫ s, |ms γ bulkBump f s h - X h| ∂scl n ∂P :=
        integral_mono_ae (hc.sub hX).abs (hd.integral_prod_right.const_mul _) b1
    _ = (n : ℝ)⁻¹ * ∫ s, d1 P (ms γ bulkBump f s) X ∂scl n := by
        rw [integral_const_mul]
        congr 1
        exact (integral_integral_swap (f := fun s h => |ms γ bulkBump f s h - X h|) hd).symm
    _ ≤ (n : ℝ)⁻¹ * ∫ _s, D ∂scl n := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae hd.integral_prod_left (integrable_const _) ?_) (inv_pos.2 hn0).le
        unfold scl
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hD s hs.1.le
    _ = D := by
        rw [integral_const, scl_univ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]

theorem summable_two_pow {β : ℝ} (hβ : 0 < β) (C : ℝ) : Summable fun j : ℕ => C * Real.exp (-β * (2 : ℝ) ^ j) := by
  refine Summable.mul_left C (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_)
    (Real.summable_exp_neg_nat.comp_injective (i := fun j : ℕ => j) (fun _ _ h => h) |> fun _ =>
      summable_geometric_of_lt_one (Real.exp_pos (-β)).le (by rw [Real.exp_lt_one_iff]; linarith)))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  nlinarith

/-- Summable distances in `L¹` give almost sure convergence. -/
theorem ae_of_summable {Y : ℕ → Fld U → ℝ} {X : Fld U → ℝ} (hX : Integrable X P) (hY : ∀ j, Integrable (Y j) P)
    {b : ℕ → ℝ} (hb : Summable b) (h : ∀ j, d1 P (Y j) X ≤ b j) : ∀ᵐ ω ∂P, Tendsto (fun j => Y j ω) atTop (𝓝 (X ω)) := by
  have hb0 : ∀ j, 0 ≤ b j := fun j => (d1_nonneg _ _).trans (h j)
  have h1 : ∫⁻ ω, ∑' j, ‖Y j ω - X ω‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum (f := fun j ω => ‖Y j ω - X ω‖ₑ) fun j => ((hY j).sub hX).aestronglyMeasurable.enorm]
    refine ne_top_of_le_ne_top (hb.tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum fun j => ?_)
    refine (ofReal_integral_norm_eq_lintegral_enorm ((hY j).sub hX)).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact h j
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => ((hY j).sub hX).aestronglyMeasurable.enorm) h1] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, toReal_enorm]
  rfl

/-- **Along `2^j`**, for one function: almost sure convergence, and finite mass where `f = 1`. -/
theorem seq_ae (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) (hP : IsGauss U K P id) {A : Set ℂ} (hA : IsCompact A)
    (hAU : A ⊆ points U) (f : ℂ → ℝ) {M : ℝ} (hf : Measurable f) (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z ∉ A, f z = 0) :
    ∃ X : Fld U → ℝ, Integrable X P ∧
      (∀ φ, IsMoll φ → ∃ C s₀ : ℝ, ∀ s, s₀ ≤ s → OK P γ φ f s ∧ d1 P (ms γ φ f s) X ≤ C * Real.exp (-brate γ * s)) ∧
      (∀ᵐ h ∂P, Tendsto (fun j => ∫ z, f z ∂areaSeq γ h j) atTop (𝓝 (X h))) ∧
      ∀ᵐ h ∂P, ∀ᶠ j in atTop, Integrable fun z => rho γ h (2 ^ j) z * f z := by
  have hprob := hP.prob
  have hβ := brate_pos hγ
  obtain ⟨X, hX, hc⟩ := exists_lim hγ H hP hA hAU f hf hM h0
  obtain ⟨X', hX', hc'⟩ := exists_lim hγ H hP hA hAU (fun z => |f z|) (M := M) hf.abs (fun z => by rw [abs_abs]; exact hM z)
    fun z hz => by rw [h0 z hz, abs_zero]
  obtain ⟨C, s₀, hC, h1⟩ := hc bulkBump isMoll_bulkBump
  obtain ⟨C', s₁, hC', h2⟩ := hc' bulkBump isMoll_bulkBump
  have hU : ∀ z ∉ points U, f z = 0 := fun z hz => h0 z fun h => hz (hAU h)
  have hB : ∀ s, max 0 (max s₀ s₁) ≤ s → ∫ h, ms γ bulkBump (fun z => |f z|) s h ∂P ≤ (∫ h, X' h ∂P) + C' := by
    intro s hs
    obtain ⟨o, d⟩ := h2 s ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
    have h3 : Real.exp (-brate γ * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [(le_max_left _ _).trans hs])
    have h4 : (∫ h, ms γ bulkBump (fun z => |f z|) s h ∂P) - ∫ h, X' h ∂P ≤ d1 P (ms γ bulkBump (fun z => |f z|) s) X' := by
      rw [← integral_sub o.int hX']
      exact integral_mono (o.int.sub hX') (o.int.sub hX').abs fun _ => le_abs_self _
    have h5 : C' * Real.exp (-brate γ * s) ≤ C' * 1 := mul_le_mul_of_nonneg_left h3 hC'
    linarith
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 0 (max s₀ s₁))
  have hJ' : ∀ j, max 0 (max s₀ s₁) ≤ ((2 ^ (j + J) : ℕ) : ℝ) := fun j => by
    refine hJ.trans ?_
    have : J ≤ 2 ^ (j + J) := (Nat.le_add_left J j).trans (Nat.lt_two_pow_self).le
    exact_mod_cast this
  have hT : ∀ j, Integrable (tri γ U f) ((scl (2 ^ (j + J))).prod (volume.prod P)) := fun j =>
    integrable_tri hf (s₀ := max 0 (max s₀ s₁)) (fun s hs => (h1 s ((le_max_left _ _).trans ((le_max_right _ _).trans hs))).1)
      (fun s hs => (h2 s ((le_max_right _ _).trans ((le_max_right _ _).trans hs))).1) hB (hJ' j)
  have hR := fun j => app_rate (D := C * Real.exp (-brate γ * (2 : ℝ) ^ (j + J))) hU hX (Nat.two_pow_pos (j + J)) (hT j) fun s hs => by
    refine (h1 s ((le_max_left _ _).trans ((le_max_right 0 _).trans ((hJ' j).trans hs)))).2.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    push_cast at hs
    nlinarith
  refine ⟨X, hX, fun φ Hφ => ?_, ?_, ?_⟩
  · obtain ⟨C, s₀, -, h⟩ := hc φ Hφ
    exact ⟨C, s₀, h⟩
  · have := ae_of_summable hX (fun j => (hR j).1) ((summable_nat_add_iff J).2 (summable_two_pow hβ C)) fun j => (hR j).2
    filter_upwards [this] with h hh
    exact (tendsto_add_atTop_iff_nat (f := fun j => ∫ z, f z ∂areaSeq γ h j) J).1 hh
  · filter_upwards [ae_all_iff.2 fun j => ae_scale (hT j)] with h hh
    filter_upwards [eventually_ge_atTop J] with j hj
    have := (app_eq hU (hh (j - J))).1
    rwa [Nat.sub_add_cancel hj] at this

end MoT.S03A1A
