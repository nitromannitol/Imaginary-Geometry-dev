import IGBlueprint.Lib.ExtMillerWuMart
import InteractingSLE.Spec.Sec2.TwoSeedLawBridge

/-!
# Miller–Wu, boundary dimension: optional sampling for sums of power functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section det

variable {w T V : ℝ → ℝ} {δ x y : ℝ}

theorem Pth.cont_UU (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (x y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (UU e w T δ x y) (Icc 0 s) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' (hp.ii_lamL hδ e x y hs)
    left_mem_uIcc
  rw [uIcc_of_le hs] at h1
  exact Real.continuous_exp.comp_continuousOn (((continuousOn_const.add h1).add
    (continuousOn_const.mul ((continuous_fl hp.wc hδ x).log
      fun t => (fl_pos _ hδ _ _).ne').continuousOn)).add
    (continuousOn_const.mul ((continuous_fl hp.wc hδ y).log
      fun t => (fl_pos _ hδ _ _).ne').continuousOn))

theorem Pth.ii_dU (hp : Pth w T V) (hδ : 0 < δ) (κ ρ : ℝ) (e : Ex) (x y : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : IntervalIntegrable (dU κ ρ e w T δ x y) volume 0 s := by
  have hb := continuous_fl hp.wc hδ x
  have hA := continuous_fl hp.wc hδ y
  have hb0 : ∀ u, fl w δ x u ≠ 0 := fun u => (fl_pos w hδ x u).ne'
  have hA0 : ∀ u, fl w δ y u ≠ 0 := fun u => (fl_pos w hδ y u).ne'
  have c0 : Continuous fun u => -e.a₁ * (2 / (fl w δ x u * fl w δ x u))
      - e.a₂ * (2 / (fl w δ y u * fl w δ y u)) - e.e₃ * (2 / (fl w δ x u * fl w δ y u))
      + e.p * (2 / fl w δ x u) / fl w δ x u + e.e₁ * (2 / fl w δ y u) / fl w δ y u
      + κ / 2 * (e.p * (e.p - 1) / fl w δ x u ^ 2 + 2 * e.p * e.e₁ / (fl w δ x u * fl w δ y u)
        + e.e₁ * (e.e₁ - 1) / fl w δ y u ^ 2) := by
    fun_prop (disch := intro u; simp [hb0 u, hA0 u])
  have c1 : Continuous fun u => -e.q / fl w δ x u - e.e₂ / fl w δ y u +
      e.p * ρ / 2 / fl w δ x u + e.e₁ * ρ / 2 / fl w δ y u := by
    fun_prop (disch := intro u; simp [hb0 u, hA0 u])
  have h1 := (ii_of_cont c0 0 s).add ((hp.int s hs).continuousOn_mul c1.continuousOn)
  have h2 := h1.continuousOn_mul (g := UU e w T δ x y) (by
    rw [uIcc_of_le hs]; exact hp.cont_UU hδ e x y hs)
  refine h2.congr fun u _ => ?_
  have g : ∀ c τ : ℝ, 2 / (c * τ) = 1 / c * (2 / τ) := fun c τ => by
    rw [div_mul_div_comm]; ring
  show UU e w T δ x y u * _ = UU e w T δ x y u * KK κ ρ e (T u) (fl w δ x u) (fl w δ y u)
  congr 1
  simp only [KK, g _ (T u)]
  ring

end det

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {δ : ℝ} {N : ℝ≥0} {x y : ℝ} {τ σ : Ω → ℝ≥0}

theorem Sys.cont_int_dU (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (e : Ex) (x y : ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t, dU κ ρ e (dr T V ω) (rd T ω) δ x y s := by
  rw [← continuousOn_univ]
  have := InteractingSLE.OneForce.continuousOn_primitive (ζ := ⊤)
    (g := dU κ ρ e (dr T V ω) (rd T ω) δ x y)
    fun t _ => (h.pth ω).ii_dU hδ κ ρ e x y t.coe_nonneg
  exact this.mono fun t _ => ENNReal.coe_lt_top

/-- A value at a stopping time below `τ` is measurable at that time. -/
theorem Sys.UU_stop_meas (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (e : Ex) (x y : ℝ)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => UU e (dr T V ω) (rd T ω) δ x y (σ ω) := by
  have hprog : IsStronglyProgressive 𝓕 fun (t : ℝ≥0) ω => UU e (dr T V ω) (rd T ω) δ x y t :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (h.UU_adapted hδ e x y t).stronglyMeasurable) (h.UU_cont hδ e x y)
  have := measurable_stoppedValue hprog hσ
  exact this

/-- The centred images are bounded up to the localizing time. -/
theorem Sys.fl_bdd (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x ≤ y)
    (hτ : Loc 𝓕 B T V δ N x τ) : ∃ R : ℝ, ∀ ω (t : ℝ≥0), t ≤ τ ω → fl (dr T V ω) δ y t ≤ R := by
  refine ⟨y + (√κ * N + |ρ| / 2 * (x + 2 * N / δ)) + 2 * N / δ, fun ω t ht => ?_⟩
  have hp := h.pth ω
  have hm : (t : ℝ) ∈ Icc (0 : ℝ) (τ ω) := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
  have htN : (t : ℝ) ≤ N := NNReal.coe_le_coe.2 (ht.trans (hτ.le ω))
  have hy := (hτ.reg ω).up hp.wc hδ hxy
  have e1 : dr T V ω t = √κ * B t ω - ρ / 2 * V t ω := by
    simp only [dr, rd, Real.toNNReal_coe, h.rel t ω]; ring
  have e2 : rd V ω t = V t ω := by simp [rd]
  have hV := (hτ.reg ω).V_le hp hδ hx hm
  have hV0 := hp.V_nonneg t.coe_nonneg
  rw [e2] at hV hV0
  have hNδ : 2 * (t : ℝ) / δ ≤ 2 * N / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htN zero_le_two) hδ.le
  have hI : ∫ u in (0 : ℝ)..t, 2 / fl (dr T V ω) δ y u ≤ ∫ _ in (0 : ℝ)..t, 2 / δ :=
    intervalIntegral.integral_mono_on t.coe_nonneg (ii_of_cont (cont_inv hp.wc hδ y) _ _)
      (ii_of_cont continuous_const _ _) fun u _ =>
        div_le_div_of_nonneg_left zero_le_two hδ (le_fl _ δ y u)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show (t : ℝ) * (2 / δ) = 2 * t / δ by ring] at hI
  rw [hy.eq hp.wc hδ hm, e1]
  have hB : √κ * |B t ω| ≤ √κ * N :=
    mul_le_mul_of_nonneg_left (hτ.Bb ω t ht) (Real.sqrt_nonneg _)
  have hB' : -(√κ * |B t ω|) ≤ √κ * B t ω := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Real.sqrt_nonneg _)
  have hr1 : ρ / 2 * V t ω ≤ |ρ| / 2 * (x + 2 * N / δ) :=
    mul_le_mul (div_le_div_of_nonneg_right (le_abs_self ρ) zero_le_two) (by linarith) hV0
      (by positivity)
  linarith

theorem abs_log_le {δ R b : ℝ} (hδ : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ R) :
    |Real.log b| ≤ |Real.log δ| + |Real.log R| := by
  have hb := hδ.trans_le h1
  have k1 := Real.log_le_log hδ h1
  have k2 := Real.log_le_log hb h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log R)]
  · linarith [le_abs_self (Real.log R), abs_nonneg (Real.log δ)]

/-- The power functions are bounded up to the localizing time. -/
theorem Sys.UU_bdd (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y)
    (hτ : Loc 𝓕 B T V δ N x τ) (e : Ex) :
    ∃ M : ℝ, ∀ ω (t : ℝ≥0), t ≤ τ ω → UU e (dr T V ω) (rd T ω) δ x y t ≤ M := by
  obtain ⟨R₁, hR₁⟩ := h.fl_bdd hδ hx le_rfl hτ
  obtain ⟨R₂, hR₂⟩ := h.fl_bdd hδ hx hxy.le hτ
  set C₁ := (|e.a₁| + |e.a₂| + |e.e₃|) * (2 / (δ * δ)) + 2 / δ with hC₁
  set C₂ := (|e.q| + |e.e₂|) / δ + |ρ| / 2 with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨Real.exp (ell0 e x y + (C₁ * N + C₂ * (x + 2 * N / δ)) +
    |e.p| * (|Real.log δ| + |Real.log R₁|) + |e.e₁| * (|Real.log δ| + |Real.log R₂|)),
    fun ω t ht => ?_⟩
  have hp := h.pth ω
  have hm : (t : ℝ) ∈ Icc (0 : ℝ) (τ ω) := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
  have htN : (t : ℝ) ≤ N := NNReal.coe_le_coe.2 (ht.trans (hτ.le ω))
  have hV := (hτ.reg ω).V_le hp hδ hx hm
  have hNδ : 2 * (t : ℝ) / δ ≤ 2 * N / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htN zero_le_two) hδ.le
  have hI : ∫ u in (0 : ℝ)..t, lamL e (dr T V ω) (rd T ω) δ x y u ≤
      C₁ * N + C₂ * (x + 2 * N / δ) := by
    have h1 := hp.int_norm_Lam_le hδ e ρ x y t.coe_nonneg
    have h2 : ∫ u in (0 : ℝ)..t, lamL e (dr T V ω) (rd T ω) δ x y u ≤
        ∫ u in (0 : ℝ)..t, ‖Lam e ρ (dr T V ω) (rd T ω) δ x y u‖ :=
      intervalIntegral.integral_mono_on t.coe_nonneg (hp.ii_lamL hδ e x y t.coe_nonneg)
        (hp.ii_Lam hδ e ρ x y t.coe_nonneg).norm fun u _ =>
          (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (norm_fst_le (Lam e ρ _ _ δ x y u)))
    refine h2.trans (h1.trans (add_le_add (mul_le_mul_of_nonneg_left htN hC₁0)
      (mul_le_mul_of_nonneg_left (by linarith) hC₂0)))
  have hl : ∀ {c d L : ℝ}, |d| ≤ L → c * d ≤ |c| * L := fun {c d L} hd =>
    (le_abs_self _).trans ((abs_mul c d).le.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg _)))
  refine Real.exp_le_exp.2 (add_le_add (add_le_add (add_le_add le_rfl hI) (hl ?_)) (hl ?_))
  · exact abs_log_le hδ (le_fl _ _ _ _) (hR₁ ω t ht)
  · exact abs_log_le hδ (le_fl _ _ _ _) (hR₂ ω t ht)

/-- **Optional sampling.** A combination of power functions whose drift is `≤ 0` decreases in mean
between two stopping times, also against a bounded weight known at the first one. -/
theorem Sys.super (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y)
    (hτ : Loc 𝓕 B T V δ N x τ) {ι : Type*} [Fintype ι] (c : ι → ℝ) (e : ι → Ex)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω) {Z : Ω → ℝ}
    (hZ : Measurable[hσ.measurableSpace] Z) {C : ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZC : ∀ ω, Z ω ≤ C)
    (hdr : ∀ ω, ∀ s ∈ Icc (0 : ℝ) (τ ω), 0 < rd T ω s →
      ∑ i, c i * dU κ ρ (e i) (dr T V ω) (rd T ω) δ x y s ≤ 0) :
    ∫ ω, Z ω * ∑ i, c i * UU (e i) (dr T V ω) (rd T ω) δ x y (τ ω) ∂P ≤
      ∫ ω, Z ω * ∑ i, c i * UU (e i) (dr T V ω) (rd T ω) δ x y (σ ω) ∂P := by
  have hPp := h.bm.isProbabilityMeasure'
  set S : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i, c i * UU (e i) (dr T V ω) (rd T ω) δ x y t with hS
  set I : ℝ≥0 → Ω → ℝ := fun t ω =>
    ∑ i, c i * ∫ s in (0 : ℝ)..t, dU κ ρ (e i) (dr T V ω) (rd T ω) δ x y s with hI
  have hM : Martingale (fun t ω => S (min t (τ ω)) ω - I (min t (τ ω)) ω) 𝓕 P := by
    have h1 := fun i => (h.mart hδ hx hxy hτ (e i)).smul (c i)
    have h2 : Martingale (∑ i, c i • fun (t : ℝ≥0) ω =>
        UU (e i) (dr T V ω) (rd T ω) δ x y (min t (τ ω) : ℝ≥0) -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), dU κ ρ (e i) (dr T V ω) (rd T ω) δ x y s) 𝓕 P :=
      Finset.sum_induction _ (fun X => Martingale X 𝓕 P) (fun _ _ => Martingale.add)
        (martingale_zero _ _ _) fun i _ => h1 i
    convert h2 using 1
    funext t ω
    simp only [hS, hI, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
  have hMc : ∀ ω, Continuous fun t => S (min t (τ ω)) ω - I (min t (τ ω)) ω := fun ω => by
    have a1 : Continuous fun t => S t ω :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (h.UU_cont hδ (e i) x y ω)
    have a2 : Continuous fun t => I t ω :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (h.cont_int_dU hδ (e i) x y ω)
    exact (a1.sub a2).comp (continuous_id.min continuous_const)
  have hσN : ∀ ω, (σ ω : WithTop ℝ≥0) ≤ N := fun ω =>
    WithTop.coe_le_coe.2 ((hστ ω).trans (hτ.le ω))
  have hC : ∀ ω, |Z ω| ≤ C := fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZC ω
  have hos := InteractingSLE.Sec2.TwoSeed.integral_mul_sub_stoppedValue_eq_zero hM hMc hσ hσN hZ.stronglyMeasurable hC
  have hstop : ∀ ω, stoppedValue (fun t ω => S (min t (τ ω)) ω - I (min t (τ ω)) ω)
      (fun ω => (σ ω : WithTop ℝ≥0)) ω = S (σ ω) ω - I (σ ω) ω := fun ω => by
    show S (min (σ ω) (τ ω)) ω - I (min (σ ω) (τ ω)) ω = _
    rw [min_eq_left (hστ ω)]
  have hN : ∀ ω, min N (τ ω) = τ ω := fun ω => min_eq_right (hτ.le ω)
  have hZm : Measurable Z := hZ.mono hσ.measurableSpace_le le_rfl
  have hSb : ∃ M : ℝ, ∀ ω (t : ℝ≥0), t ≤ τ ω → |S t ω| ≤ M := by
    choose M hM' using fun i => h.UU_bdd hδ hx hxy hτ (e i)
    refine ⟨∑ i, |c i| * M i, fun ω t ht => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)⟩
    rw [abs_mul, abs_of_pos (UU_pos _ _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM' i ω t ht) (abs_nonneg _)
  obtain ⟨M, hM1⟩ := hSb
  have hSm : ∀ {θ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => (θ ω : WithTop ℝ≥0)) →
      Measurable fun ω => S (θ ω) ω := fun {θ} hθ =>
    Finset.measurable_fun_sum _ fun i _ =>
      ((h.UU_stop_meas hδ (e i) x y hθ).mono hθ.measurableSpace_le le_rfl).const_mul _
  have hSi : ∀ {θ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => (θ ω : WithTop ℝ≥0)) →
      (∀ ω, θ ω ≤ τ ω) → Integrable (fun ω => Z ω * S (θ ω) ω) P := fun {θ} hθ hle => by
    refine Integrable.of_bound (hZm.mul (hSm hθ)).aestronglyMeasurable (C * M)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC ω) (hM1 ω _ (hle ω)) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
  have hIle : ∀ ω, I (τ ω) ω ≤ I (σ ω) ω := fun ω => by
    have hp := h.pth ω
    have hle : (σ ω : ℝ) ≤ τ ω := NNReal.coe_le_coe.2 (hστ ω)
    have hi := fun i => (hp.ii_dU hδ κ ρ (e i) x y (τ ω).coe_nonneg)
    have hi' := fun i => (hp.ii_dU hδ κ ρ (e i) x y (σ ω).coe_nonneg)
    have hsub : I (τ ω) ω - I (σ ω) ω = ∫ s in (σ ω : ℝ)..(τ ω),
        ∑ i, c i * dU κ ρ (e i) (dr T V ω) (rd T ω) δ x y s := by
      rw [intervalIntegral.integral_finsetSum fun i _ =>
        ((hi' i).symm.trans (hi i)).const_mul (c i)]
      simp only [hI, ← Finset.sum_sub_distrib, intervalIntegral.integral_const_mul, ← mul_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_interval_sub_left (hi i) (hi' i)]
    have hneg : ∫ s in (σ ω : ℝ)..(τ ω),
        ∑ i, c i * dU κ ρ (e i) (dr T V ω) (rd T ω) δ x y s ≤ 0 := by
      rw [intervalIntegral.integral_of_le hle]
      refine integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
      filter_upwards [hp.ae_pos] with s hs hmem
      have hs0 : 0 ≤ s := (σ ω).coe_nonneg.trans hmem.1.le
      exact hdr ω s ⟨hs0, hmem.2⟩ (hs hs0)
    linarith
  have hMint : Integrable (fun ω => Z ω * (S (min N (τ ω)) ω - I (min N (τ ω)) ω -
      stoppedValue (fun t ω => S (min t (τ ω)) ω - I (min t (τ ω)) ω)
        (fun ω => (σ ω : WithTop ℝ≥0)) ω)) P := by
    have h1 := hM.integrable N
    have h2 : Integrable (stoppedValue (fun t ω => S (min t (τ ω)) ω - I (min t (τ ω)) ω)
        (fun ω => (σ ω : WithTop ℝ≥0))) P :=
      integrable_condExp.congr (Martingale.stoppedValue_ae_eq_condExp_of_rightContinuous hM
        (fun ω t => (hMc ω).continuousWithinAt) hσ (isStoppingTime_const 𝓕 N) hσN (T := N)
          (fun _ => le_rfl)).symm
    exact (h1.sub h2).bdd_mul hZm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  rw [← sub_nonpos, ← integral_sub (hSi hτ.st fun _ => le_rfl) (hSi hσ hστ), ← hos]
  refine integral_mono ((hSi hτ.st fun _ => le_rfl).sub (hSi hσ hστ)) hMint fun ω => ?_
  show Z ω * S (τ ω) ω - Z ω * S (σ ω) ω ≤ _
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hZ0 ω)
  rw [hstop, hN]
  linarith [hIle ω]

end IGBlueprint.Lib.ExtMillerWu
