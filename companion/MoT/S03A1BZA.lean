import MoT.S03A1BY
import MoT.S03A1BU

/-!
# A1b, part ZA: the density along true circles, in mean

`cd`: the density of DMS (1.1), (1.2) at the scale `e^{-s}`. `alt_circle`: a comparison of the mollified circles with other densities,
uniform in the mollification, passes to the true circles.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CirclePatch
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ Λ s₀ s lam C r : ℝ}
  {ι : X → ℂ} {K : Set X} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {ν : Measure X}

/-- The density along circles of radius `e^{-s}`. -/
def cd (lam σ : ℝ) (ι : X → ℂ) (h : Fld U) (s : ℝ) (t : X) : ℝ :=
  Real.exp (-(lam ^ 2 / 2) * ((1 + σ) * s)) * Real.exp (lam * quantumCircle h (ι t) (Real.exp (-s)))

theorem cd_meas (hι : Continuous ι) (hm : Measurable h) (s : ℝ) : Measurable fun p : Ω × X => cd lam σ ι (h p.1) s p.2 := by
  have h1 : Measurable fun p : Ω × X => quantumCircle (h p.1) (ι p.2) (Real.exp (-s)) :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp
      ((hm.comp measurable_fst).prodMk ((hι.measurable.comp measurable_snd).prodMk measurable_const))
  exact measurable_const.mul ((h1.const_mul lam).exp)

/-- The mollified circles. -/
def an (s : ℝ) (n : ℕ) : ℝ := Real.exp s * ((n : ℝ) + 1)⁻¹

theorem an_pos (s : ℝ) (n : ℕ) : 0 < an s n := ck_seq_pos s n

theorem an_zero (s : ℝ) : Tendsto (an s) atTop (𝓝 0) := by
  have := scales_limit.const_mul (Real.exp s)
  rwa [mul_zero] at this

theorem nd_lim (G : Geo σ U g ι K Λ s₀) (hg : LipOn2 g (points U)) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) {t : X} (ht : t ∈ K)
    (hU : Metric.closedBall (ι t) (Real.exp (-s)) ⊆ points U) :
    ∀ᵐ ω ∂P, Tendsto (fun n => nd lam σ ι K (ck (an s n)) (h ω) s t) atTop (𝓝 (cd lam σ ι (h ω) s t)) := by
  filter_upwards [circ_ae G.σ0 G.σ1 hg H hm (G.refl.imp_right fun q => q t) (Real.exp_pos (-s)) hU] with ω hω
  have h1 : Tendsto (fun n => Es σ (ck (an s n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (an_zero s).const_mul 4)
    filter_upwards [ck_ev (s := s) one_pos] with n hn using es_ck (an_pos s n) hn G.σ0 G.σ1
  have h2 := (((h1.const_sub ((1 + σ) * s)).const_mul (-(lam ^ 2 / 2))).rexp).mul ((hω.const_mul lam).rexp)
  rw [sub_zero] at h2
  refine h2.congr fun n => ?_
  unfold nd tst
  rw [ite_eq_left ht, circ_test]; rfl

/-- The second moment. -/
theorem nd_sq (G : Geo σ U g ι K Λ s₀) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) {φ : ℂ → ℝ} (ha : Adm U ι K s₀ φ) (hp : Prof 204 φ)
    (hE : |Es σ φ| ≤ 4) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (nd lam σ ι K φ (h ω) s t ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * (|(1 + σ) * s| + 4)) * Real.exp (2 * lam ^ 2 * (|(1 + σ) * s| + (160 * 204 + 1600 * Λ + 200)))) := by
  have e : ∀ ω, ENNReal.ofReal (nd lam σ ι K φ (h ω) s t ^ 2) =
      ENNReal.ofReal (Real.exp (lam ^ 2 * -((1 + σ) * s - Es σ φ))) * ENNReal.ofReal (Real.exp (2 * lam * h ω (tst U ι K φ s t))) := fun ω => by
    unfold nd
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 3 <;> push_cast <;> ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_exp G.cts H hm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hsq := sq_nonneg lam
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le)
  · have h1 := (abs_le.1 hE).2
    have h3 := neg_abs_le ((1 + σ) * s)
    exact mul_le_mul_of_nonneg_left (by linarith) hsq
  · have h1 := (abs_le.1 (G.diag ha ha hp hp ht hs)).2
    have h3 := le_abs_self ((1 + σ) * s)
    set q := S03F1.pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K φ s t)
    calc (2 * lam) ^ 2 * q / 2 = 2 * lam ^ 2 * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem nd_l1_aux (G : Geo σ U g ι K Λ s₀) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) {φ : ℕ → ℂ → ℝ}
    (ha : ∀ n, Adm U ι K s₀ (φ n)) (hp : ∀ n, Prof 204 (φ n)) (hE : ∀ n, |Es σ (φ n)| ≤ 4) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => nd lam σ ι K (φ n) (h ω) s t) atTop (𝓝 (cd lam σ ι (h ω) s t))) :
    Tendsto (fun n => ∫⁻ ω, ‖nd lam σ ι K (φ n) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂P) atTop (𝓝 0) := by
  have := H.prob
  have mn : ∀ n, Measurable fun p : Ω × X => nd lam σ ι K (φ n) (h p.1) s p.2 := fun n =>
    nd_meas (ha n) G.iso.continuous G.comp.measurableSet hs hm
  have mc : Measurable fun p : Ω × X => cd lam σ ι (h p.1) s p.2 := cd_meas G.iso.continuous hm s
  have h1 : ∀ n, Measurable fun ω => nd lam σ ι K (φ n) (h ω) s t := fun n => by
    have h0 := (mn n).comp (measurable_prodMk_right (y := t))
    exact h0
  have h2 : Measurable fun ω => cd lam σ ι (h ω) s t := by
    have h0 := mc.comp (measurable_prodMk_right (y := t))
    exact h0
  have h3 := fun n => nd_sq (lam := lam) G H hm (ha n) (hp n) (hE n) ht hs
  exact ae_l1 h1 h2 hl ENNReal.ofReal_ne_top (Eventually.of_forall h3)

/-- Convergence in mean at one point. -/
theorem nd_l1 (G : Geo σ U g ι K Λ s₀) (hg : LipOn2 g (points U)) (H : IsGauss U (lk σ g) P h) (hm : Measurable h)
    (adm : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 10) → Adm U ι K s₀ φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s)
    (hU : Metric.closedBall (ι t) (Real.exp (-s)) ⊆ points U) :
    Tendsto (fun n => ∫⁻ ω, ‖nd lam σ ι K (ck (an s n)) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂P) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ck_ev (s := s) one_pos)
  have hN' : ∀ n, an s (n + N) ≤ 1 := fun n => hN (n + N) (Nat.le_add_left N n)
  have hp : ∀ n, 0 < an s (n + N) := fun n => an_pos s _
  have key := nd_l1_aux (lam := lam) (φ := fun n => ck (an s (n + N))) G H hm
    (fun n => adm _ (ck_smooth (hp n)) fun z hz => (ck_ne (hp n) hz).trans (by linarith [hN' n]))
    (fun n => ck_prof (hp n) (hN' n)) (fun n => (es_ck (hp n) (hN' n) G.σ0 G.σ1).trans (by linarith [hN' n])) ht hs
    ((nd_lim (lam := lam) G hg H hm ht hU).mono fun ω hω => hω.comp (tendsto_add_atTop_nat N))
  exact (tendsto_add_atTop_iff_nat N).1 key

theorem nd_enorm (φ : ℂ → ℝ) (h : Fld U) (t : X) : ‖nd lam σ ι K φ h s t‖ₑ = ENNReal.ofReal (nd lam σ ι K φ h s t) := by
  rw [← ofReal_norm, Real.norm_of_nonneg (nd_pos _ _ _).le]

/-- **The circles compare to the other densities**, with the same bound. -/
theorem alt_circle [SFinite ν] (G : Geo σ U g ι K Λ s₀) (hK : ν K < ⊤) (hg : LipOn2 g (points U)) (H : IsGauss U (lk σ g) P h) (hm : Measurable h)
    (adm : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 10) → Adm U ι K s₀ φ) (hs : s₀ ≤ s)
    (hU : ∀ t ∈ K, Metric.closedBall (ι t) (Real.exp (-s)) ⊆ points U) {D : Ω → X → ℝ} (hD : ∀ᵐ ω ∂P, IntegrableOn (fun t => D ω t) K ν)
    (hA : ∀ a, 0 < a → a ≤ 1 → Alt P ν K C r s (fun ω t => nd lam σ ι K (ck a) (h ω) s t) D) :
    Alt P ν K C r s (fun ω t => cd lam σ ι (h ω) s t) D := by
  have := H.prob
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ck_ev (s := s) one_pos)
  have hN' : ∀ n, an s (n + N) ≤ 1 := fun n => hN _ (Nat.le_add_left _ _)
  have ha : ∀ n, Adm U ι K s₀ (ck (an s (n + N))) := fun n => adm _ (ck_smooth (an_pos _ _)) fun z hz =>
    (ck_ne (an_pos _ _) hz).trans (by linarith [hN' n])
  have hd : ∀ n, Dns (ck (an s (n + N))) := fun n => ck_dns (an_pos _ _) (hN' n)
  have mc : Measurable fun p : Ω × X => cd lam σ ι (h p.1) s p.2 := cd_meas G.iso.continuous hm s
  have mn : ∀ n, Measurable fun p : Ω × X => nd lam σ ι K (ck (an s (n + N))) (h p.1) s p.2 := fun n =>
    nd_meas (ha n) G.iso.continuous G.comp.measurableSet hs hm
  have l1 : ∀ t ∈ K, Tendsto (fun n => ∫⁻ ω, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂P) atTop (𝓝 0) := fun t ht =>
    (tendsto_add_atTop_iff_nat N).2 (nd_l1 G hg H hm adm ht hs (hU t ht))
  have me : ∀ n, Measurable fun p : Ω × X => ‖nd lam σ ι K (ck (an s (n + N))) (h p.1) s p.2 - cd lam σ ι (h p.1) s p.2‖ₑ := fun n =>
    ((mn n).sub mc).enorm
  -- the mean of the true circles
  have cm : ∀ t ∈ K, ∫⁻ ω, ‖cd lam σ ι (h ω) s t‖ₑ ∂P ≤ ENNReal.ofReal (cN lam Λ) := fun t ht => by
    have h1 : ∀ n, ∫⁻ ω, ‖cd lam σ ι (h ω) s t‖ₑ ∂P ≤ ENNReal.ofReal (cN lam Λ) +
        ∫⁻ ω, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂P := fun n => by
      refine le_trans ?_ (add_le_add_left (G.mean (lam := lam) H hm (ha n) (hd n) ht hs) _)
      have m1 : Measurable fun ω => ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t‖ₑ := ((mn n).comp (measurable_prodMk_right (y := t))).enorm
      rw [← lintegral_add_left m1]
      refine lintegral_mono fun ω => ?_
      have : cd lam σ ι (h ω) s t = nd lam σ ι K (ck (an s (n + N))) (h ω) s t - (nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t) := by ring
      conv_lhs => rw [this]
      exact enorm_sub_le
    have h2 := (l1 t ht).const_add (ENNReal.ofReal (cN lam Λ))
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 h1
  have ci : ∀ᵐ ω ∂P, IntegrableOn (fun t => cd lam σ ι (h ω) s t) K ν := by
    have h1 : ∫⁻ ω, ∫⁻ t in K, ‖cd lam σ ι (h ω) s t‖ₑ ∂ν ∂P ≠ ⊤ := by
      rw [lintegral_lintegral_swap (f := fun ω t => ‖cd lam σ ι (h ω) s t‖ₑ) mc.enorm.aemeasurable]
      refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' G.comp.measurableSet cm)
      rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.ne
    filter_upwards [ae_lt_top mc.enorm.lintegral_prod_right' h1] with ω hω
    exact ⟨(mc.comp measurable_prodMk_left).aestronglyMeasurable, hω⟩
  refine ⟨mc, ci, fun f hf hf1 => ?_⟩
  -- the mean over `K` of the difference tends to `0`
  have l2 : Tendsto (fun n => ∫⁻ ω, ∫⁻ t in K, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂ν ∂P) atTop (𝓝 0) := by
    have e : ∀ n, ∫⁻ ω, ∫⁻ t in K, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂ν ∂P =
        ∫⁻ t in K, ∫⁻ ω, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂P ∂ν := fun n =>
      lintegral_lintegral_swap (f := fun ω t => ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ) (me n).aemeasurable
    simp only [e]
    have := tendsto_lintegral_of_dominated_convergence (μ := ν.restrict K)
      (F := fun n t => ∫⁻ ω, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂P) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (cN lam Λ) + ENNReal.ofReal (cN lam Λ)) (fun n => (me n).lintegral_prod_left') (fun n => by
        refine (ae_restrict_iff' G.comp.measurableSet).2 (ae_of_all _ fun t ht => ?_)
        refine le_trans ?_ (add_le_add (G.mean (lam := lam) H hm (ha n) (hd n) ht hs) (cm t ht))
        have m1 : Measurable fun ω => ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t‖ₑ := ((mn n).comp (measurable_prodMk_right (y := t))).enorm
        rw [← lintegral_add_left m1]
        exact lintegral_mono fun ω => enorm_sub_le)
      (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top (by finiteness) hK.ne)
      ((ae_restrict_iff' G.comp.measurableSet).2 (ae_of_all _ l1))
    simpa using this
  have h3 : ∀ n, ∫⁻ ω, ‖∫ t in K, f t * (cd lam σ ι (h ω) s t - D ω t) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s))) +
      ∫⁻ ω, ∫⁻ t in K, ‖nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t‖ₑ ∂ν ∂P := fun n => by
    have A := hA (an s (n + N)) (an_pos _ _) (hN' n)
    refine le_trans ?_ (add_le_add_left (A.close f hf hf1) _)
    rw [← lintegral_add_right _ (me n).lintegral_prod_right']
    refine lintegral_mono_ae ?_
    filter_upwards [A.int, ci, hD] with ω i1 i2 i3
    have bf : ∀ᵐ t ∂ν.restrict K, ‖f t‖ ≤ 1 := ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hf1 t
    have j1 : IntegrableOn (fun t => f t * (nd lam σ ι K (ck (an s (n + N))) (h ω) s t - D ω t)) K ν :=
      Integrable.bdd_mul (i1.sub i3) hf.aestronglyMeasurable bf
    have j2 : IntegrableOn (fun t => f t * (nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t)) K ν :=
      Integrable.bdd_mul (i1.sub i2) hf.aestronglyMeasurable bf
    have e : ∫ t in K, f t * (cd lam σ ι (h ω) s t - D ω t) ∂ν = (∫ t in K, f t * (nd lam σ ι K (ck (an s (n + N))) (h ω) s t - D ω t) ∂ν) -
        ∫ t in K, f t * (nd lam σ ι K (ck (an s (n + N))) (h ω) s t - cd lam σ ι (h ω) s t) ∂ν := by
      rw [← integral_sub j1 j2]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rw [e]
    refine enorm_sub_le.trans (add_le_add_right ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)) _)
    rw [enorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_one.2 (hf1 t)
  have h4 := l2.const_add (ENNReal.ofReal (C * Real.exp (-(r * s))))
  rw [add_zero] at h4
  exact ge_of_tendsto' h4 h3

end MoT.S03A1B
