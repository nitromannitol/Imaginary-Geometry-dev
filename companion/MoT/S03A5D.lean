import MoT.S03A5C
import MoT.S03A5G

/-!
# A5, part D: moments of the limit measure (abstract), and a lemma on limits of means
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.S03A2

theorem ofReal_integral_le {E : Type} [MeasurableSpace E] {μ : Measure E} (f : E → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  · rw [integral_undef hf]; simp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {dens : Ω → ℝ → X → ℝ} {A : Set X} {ν : Measure X} [IsLocallyFiniteMeasure ν] {R : X → ℝ} {b d : ℝ}

/-- The averaged density at `t`, written with the field. -/
def avd (Y : ℝ × X → Ω → ℝ) (m : ℝ × X → ℝ) (P : Measure Ω) (j : ℕ) (ω : Ω) (t : X) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (m (s, t)) * wk Y P (s, t) ω ∂kap j

section
variable {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ C : ℝ} {m : ℝ × X → ℝ}

theorem LF.meas_avd (H : LF P Y K s₀ b C) (hm : Measurable m) (j : ℕ) : Measurable fun p : Ω × X => avd Y m P j p.1 p.2 := by
  have h1 : Measurable fun p : (Ω × X) × ℝ => ENNReal.ofReal (m (p.2, p.1.2)) * wk Y P (p.2, p.1.2) p.1.1 :=
    (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ennreal_ofReal.mul
      (H.meas_wk.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  exact h1.lintegral_prod_right' (ν := kap j)

theorem LF.mass_avd (H : LF P Y K s₀ b C) (hm : Measurable m) (j : ℕ) (B : Set X) (ω : Ω) :
    mass Y m P ν (kap j) B ω = ∫⁻ t in B, avd Y m P j ω t ∂ν := by
  unfold mass avd
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact hm.ennreal_ofReal.mul (H.meas_wk.comp measurable_prodMk_left)

/-- The averaged density of the approximants: at most `avd`, and equal where `avd` is finite. -/
theorem avg_eq (H : LF P Y K s₀ b C) (hm : Measurable m) (hmC : ∀ i, 0 ≤ m i)
    (hd : ∀ s ≥ s₀, ∀ t ∈ K, ∀ ω, ENNReal.ofReal (dens ω s t) = ENNReal.ofReal (m (s, t)) * wk Y P (s, t) ω)
    {j : ℕ} (hj : s₀ ≤ 2 ^ j) {t : X} (ht : t ∈ K) (ω : Ω) (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t) :
    ENNReal.ofReal ((2 ^ j : ℝ)⁻¹ * ∫ s in (2 ^ j : ℝ)..(2 * 2 ^ j), dens ω s t) ≤ avd Y m P j ω t ∧
      (avd Y m P j ω t ≠ ⊤ → ENNReal.ofReal ((2 ^ j : ℝ)⁻¹ * ∫ s in (2 ^ j : ℝ)..(2 * 2 ^ j), dens ω s t) = avd Y m P j ω t) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have e : avd Y m P j ω t = ENNReal.ofReal (2 ^ j : ℝ)⁻¹ * ∫⁻ s in Ioc (2 ^ j : ℝ) (2 * 2 ^ j), ENNReal.ofReal (dens ω s t) := by
    unfold avd kap
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    exact (hd s (hj.trans hs.1.le) t ht ω).symm
  rw [intervalIntegral.integral_of_le (by linarith), ENNReal.ofReal_mul (by positivity), e]
  refine ⟨mul_le_mul' le_rfl (ofReal_integral_le _), fun hfin => ?_⟩
  congr 1
  have h3 : ∫⁻ s in Ioc (2 ^ j : ℝ) (2 * 2 ^ j), ENNReal.ofReal (dens ω s t) ≠ ⊤ := fun h => hfin (by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'])
  refine ofReal_integral_eq_lintegral_ofReal ⟨(hdm ω t).aestronglyMeasurable, ?_⟩ (ae_of_all _ fun s => hd0 ω s t)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => hd0 ω s t)]
  exact h3.lt_top

end

/-- **Moments of small balls**, uniformly on compact sets, for the approximants and for the limit. -/
theorem Kit.balls (H : Kit P dens A ν R b d) (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t)
    {q : ℝ} (hq : q ∈ Ioo 0 (qmax b d)) {K : Set X} (hKA : K ⊆ A) (hK : IsCompact K) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀, Metric.closedBall z r ⊆ A ∧
      (∀ s, Real.exp (-s) ≤ r → ∫⁻ ω, (∫⁻ w in Metric.ball z r, ENNReal.ofReal (dens ω s w) ∂ν) ^ q ∂P ≤ ENNReal.ofReal (C * r ^ expo b d q)) ∧
      ∀ M : Ω → Measure X, Lim P dens A ν M → ∫⁻ ω, M ω (Metric.ball z r) ^ q ∂P ≤ ENNReal.ofReal (C * r ^ expo b d q) := by
  have hP := H.prob
  obtain ⟨δ, hδ, hδA⟩ := hK.exists_cthickening_subset_open H.openA hKA
  obtain ⟨Y, m, s₀, C, hY, hm, hmC, hd, -⟩ := H.loc _ hδA hK.cthickening
  obtain ⟨C', hC', hmom⟩ := H.moment hq hY hm hmC
  refine ⟨C', min δ (Real.exp (-(s₀ + 1))), hC', by positivity, fun z hz r hr => ?_⟩
  set ρ := -Real.log r with hρ
  have hr' : r = Real.exp (-ρ) := by rw [hρ, neg_neg, Real.exp_log hr.1]
  have hsub : Metric.closedBall z r ⊆ Metric.cthickening δ K := fun y hy =>
    Metric.mem_cthickening_of_dist_le y z δ _ hz ((Metric.mem_closedBall.1 hy).trans (hr.2.le.trans (min_le_left _ _)))
  have hρ1 : s₀ + 1 ≤ ρ := by
    have := hr.2.le.trans (min_le_right _ _)
    rw [hr', Real.exp_le_exp] at this; linarith
  have hBm : MeasurableSet (Metric.ball z r) := Metric.isOpen_ball.measurableSet
  refine ⟨hsub.trans hδA, fun s hs => ?_, fun M hM => ?_⟩
  · have hs' : ρ ≤ s := by rw [hr', Real.exp_le_exp] at hs; linarith
    have h := hmom ρ hρ1 z (by rw [← hr']; exact hsub) (Measure.dirac s) inferInstance (by rw [ae_dirac_eq]; exact hs')
    rw [← hr'] at h
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
    unfold mass
    rw [lintegral_dirac]
    congr 1
    exact setLIntegral_congr_fun hBm fun t ht => hd s (by linarith) t (hsub (Metric.ball_subset_closedBall ht)) ω
  · obtain ⟨seq, h1, h2⟩ := hM
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, ρ ≤ 2 ^ j := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ρ (one_lt_two : (1 : ℝ) < 2)
      exact ⟨n, fun j hj => hn.le.trans (pow_le_pow_right₀ one_le_two hj)⟩
    have hle : ∀ᵐ ω ∂P, M ω (Metric.ball z r) ^ q ≤ liminf (fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω ^ q) atTop := by
      filter_upwards [h2] with ω hω
      have h3 := vg_open hω (G := Metric.ball z r) Metric.isOpen_ball
        ((isCompact_closedBall z r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
        (Metric.closure_ball_subset_closedBall.trans (hsub.trans hδA))
      have h4 : liminf (fun j => seq ω j (Metric.ball z r)) atTop = liminf (fun j => seq ω (j + j₀) (Metric.ball z r)) atTop :=
        (liminf_nat_add _ _).symm
      rw [h4] at h3
      have h5 : liminf (fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω ^ q) atTop =
          liminf (fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω) atTop ^ q := by
        have := (ENNReal.orderIsoRpow q hq.1).liminf_apply (f := atTop) (u := fun j => mass Y m P ν (kap (j + j₀)) (Metric.ball z r) ω)
        simpa using this.symm
      rw [h5]
      refine ENNReal.rpow_le_rpow (h3.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_))) hq.1.le
      have e1 := congrArg (fun μ : Measure X => μ (Metric.ball z r)) (h1 ω (j + j₀) _ (Metric.ball_subset_closedBall.trans (hsub.trans hδA)) hBm)
      simp only [Measure.restrict_apply_self, withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_self] at e1
      rw [e1, hY.mass_avd hm]
      refine setLIntegral_mono' hBm fun t ht => ?_
      exact (avg_eq hY hm (fun i => (hmC i).1) hd (by linarith [hj₀ (j + j₀) (by omega)]) (hsub (Metric.ball_subset_closedBall ht)) ω hdm hd0).1
    refine (lintegral_mono_ae hle).trans ((lintegral_liminf_le fun j => (hY.meas_mass hm _ _).pow_const q).trans ?_)
    refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
    obtain ⟨j, hj⟩ := hx.exists
    refine hj.trans ?_
    have h := hmom ρ hρ1 z (by rw [← hr']; exact hsub) (kap (j + j₀)) inferInstance
      ((kap_ae _).mono fun s hs => (hj₀ _ (by omega)).trans hs)
    rwa [← hr'] at h

/-- Limits of means with a bounded moment of order above one. -/
theorem lim_mean [IsFiniteMeasure P] {F : ℕ → Ω → ℝ≥0∞} {G : Ω → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) P)
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun j => F j ω) atTop (𝓝 (G ω))) {L C : ℝ≥0∞} (h2 : Tendsto (fun j => ∫⁻ ω, F j ω ∂P) atTop (𝓝 L))
    {q : ℝ} (hq : 1 < q) (hC : C ≠ ⊤) (h3 : ∀ j, ∫⁻ ω, F j ω ^ q ∂P ≤ C) : ∫⁻ ω, G ω ∂P = L := by
  refine le_antisymm ?_ ?_
  · calc _ = ∫⁻ ω, liminf (fun j => F j ω) atTop ∂P := lintegral_congr_ae (h1.mono fun ω h => h.liminf_eq.symm)
      _ ≤ _ := (lintegral_liminf_le' hF).trans h2.liminf_eq.le
  · have key : ∀ T : ℝ, 0 < T → L ≤ ∫⁻ ω, G ω ∂P + ENNReal.ofReal (T ^ (1 - q)) * C := by
      intro T hT
      have p1 : ∀ x : ℝ≥0∞, x ≤ min x (ENNReal.ofReal T) + ENNReal.ofReal (T ^ (1 - q)) * x ^ q := fun x => by
        rcases le_total x (ENNReal.ofReal T) with h | h
        · rw [min_eq_left h]; exact le_self_add
        · rcases eq_or_ne x ⊤ with rfl | hx
          · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; simp
          refine le_add_left ?_
          lift x to ℝ≥0 using hx
          have hx' : T ≤ x := (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg x)).1 (h.trans_eq (ENNReal.ofReal_coe_nnreal (p := x)).symm)
          have hx0 : 0 < (x : ℝ) := hT.trans_le hx'
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hx0, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : (x : ℝ) = (x : ℝ) ^ (1 - q) * (x : ℝ) ^ q := by rw [← Real.rpow_add hx0]; simp
          have e2 : (x : ℝ) ^ (1 - q) ≤ T ^ (1 - q) := Real.rpow_le_rpow_of_nonpos hT hx' (by linarith)
          calc (x : ℝ) = (x : ℝ) ^ (1 - q) * (x : ℝ) ^ q := e1
            _ ≤ _ := mul_le_mul_of_nonneg_right e2 (by positivity)
      have t1 : Tendsto (fun j => ∫⁻ ω, min (F j ω) (ENNReal.ofReal T) ∂P) atTop (𝓝 (∫⁻ ω, min (G ω) (ENNReal.ofReal T) ∂P)) := by
        refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal T) (fun j => (hF j).min aemeasurable_const)
          (fun j => ae_of_all _ fun ω => min_le_right _ _) ?_ (h1.mono fun ω h => h.min tendsto_const_nhds)
        rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      refine (le_of_tendsto_of_tendsto' h2 (t1.add_const (ENNReal.ofReal (T ^ (1 - q)) * C)) fun j => ?_).trans
        (add_le_add (lintegral_mono fun ω => min_le_left _ _) le_rfl)
      calc _ ≤ ∫⁻ ω, (min (F j ω) (ENNReal.ofReal T) + ENNReal.ofReal (T ^ (1 - q)) * F j ω ^ q) ∂P := lintegral_mono fun ω => p1 _
        _ = ∫⁻ ω, min (F j ω) (ENNReal.ofReal T) ∂P + ENNReal.ofReal (T ^ (1 - q)) * ∫⁻ ω, F j ω ^ q ∂P := by
            rw [lintegral_add_left' ((hF j).min aemeasurable_const), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (h3 j))
    have t2 : Tendsto (fun T : ℝ => ∫⁻ ω, G ω ∂P + ENNReal.ofReal (T ^ (1 - q)) * C) atTop (𝓝 (∫⁻ ω, G ω ∂P + 0)) := by
      refine tendsto_const_nhds.add ?_
      have t3 : Tendsto (fun T : ℝ => T ^ (1 - q)) atTop (𝓝 0) := by
        have := tendsto_rpow_neg_atTop (y := q - 1) (by linarith)
        simpa [neg_sub] using this
      have t4 := (ENNReal.continuous_ofReal.tendsto _).comp t3
      have t5 := ENNReal.Tendsto.mul_const t4 (Or.inr hC)
      rwa [ENNReal.ofReal_zero, zero_mul] at t5
    rw [add_zero] at t2
    exact ge_of_tendsto t2 (eventually_atTop.2 ⟨1, fun T hT => key T (by linarith)⟩)

end MoT.S03A5
