import LQGMetric.Dimension.GMCMomentPos2
import MoT.S03A5A

/-!
# A9b, part A: Kahane's inequality for `(y + δ)^{-p}` and integrals of Wick exponentials

The library has Kahane's inequality for finite sums. An integral against a probability measure `m` is the almost sure limit of means over
independent points with the law `m` (strong law of large numbers), and `(y + δ)^{-p}` is bounded; so no regularity of the processes is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin LQGMetric LQGMetric.Kahane
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.S03A5

/-- `(y + δ)^{-p}` on `[0, ∞]`. -/
def Ph (p δ : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ := (x + ENNReal.ofReal δ) ^ (-p)

variable {p δ : ℝ}

theorem Ph_cont (p δ : ℝ) : Continuous (Ph p δ) := (ENNReal.continuous_rpow_const).comp (continuous_id.add continuous_const)

theorem Ph_anti (hp : 0 < p) : Antitone (Ph p δ) := fun x y h => by
  unfold Ph; rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (add_le_add h le_rfl) hp.le)

theorem Ph_le (hp : 0 < p) (x : ℝ≥0∞) : Ph p δ x ≤ ENNReal.ofReal δ ^ (-p) := by
  refine (Ph_anti hp (zero_le : 0 ≤ x)).trans_eq ?_
  unfold Ph; rw [zero_add]

theorem Ph_bd_top (hδ : 0 < δ) : ENNReal.ofReal δ ^ (-p) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top

theorem Ph_real (hδ : 0 < δ) {y : ℝ} (hy : 0 ≤ y) : Ph p δ (ENNReal.ofReal y) = ENNReal.ofReal ((y + δ) ^ (-p)) := by
  unfold Ph; rw [← ENNReal.ofReal_add hy hδ.le, ENNReal.ofReal_rpow_of_pos (by linarith)]

/-- `(y + δ)^{-p}` is admissible in Kahane's inequality. -/
theorem kahaneFun_shift (hp : 0 < p) (hδ : 0 < δ) : KahaneFun (fun y => (y + δ) ^ (-p)) (fun y => -p * (y + δ) ^ (-p - 1))
    (fun y => -p * ((-p - 1) * (y + δ) ^ (-p - 2))) (δ ^ (-p) + p * δ ^ (-p - 1) + p * (p + 1) * δ ^ (-p - 2)) 0 := by
  have hb : ∀ q : ℝ, q ≤ 0 → ∀ y, 0 < y → 0 < (y + δ) ^ q ∧ (y + δ) ^ q ≤ δ ^ q := fun q hq y hy =>
    ⟨by positivity, Real.rpow_le_rpow_of_nonpos hδ (by linarith) hq⟩
  have h1 : 0 < δ ^ (-p) := by positivity
  have h2 : 0 < δ ^ (-p - 1) := by positivity
  have h3 : 0 < δ ^ (-p - 2) := by positivity
  have hd : ∀ (q y : ℝ), 0 < y → HasDerivAt (fun y => (y + δ) ^ q) (q * (y + δ) ^ (q - 1)) y := fun q y hy => by
    have := ((hasDerivAt_id' y).add_const δ).rpow_const (p := q) (Or.inl (by linarith : y + δ ≠ 0))
    simpa using this
  refine ⟨fun y hy => hd _ y hy, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have := (hd (-p - 1) y hy).const_mul (-p)
    rwa [show -p - 1 - 1 = -p - 2 by ring] at this
  · intro y hy
    have hy' : 0 < y := hy
    refine ContinuousAt.continuousWithinAt ?_
    exact (((continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by show y + δ ≠ 0; linarith))).const_mul _).const_mul _
  · have := (hb (-p - 2) (by linarith) y hy).1
    rw [show -p * ((-p - 1) * (y + δ) ^ (-p - 2)) = p * (p + 1) * (y + δ) ^ (-p - 2) by ring]
    positivity
  · obtain ⟨a, b⟩ := hb (-p) (by linarith) y hy
    rw [pow_zero, mul_one, abs_of_pos a]
    nlinarith [mul_pos hp h2, mul_pos (mul_pos hp (by linarith : 0 < p + 1)) h3]
  · obtain ⟨a, b⟩ := hb (-p - 1) (by linarith) y hy
    rw [pow_zero, mul_one, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos a]
    nlinarith [mul_le_mul_of_nonneg_left b hp.le, mul_pos (mul_pos hp (by linarith : 0 < p + 1)) h3]
  · obtain ⟨a, b⟩ := hb (-p - 2) (by linarith) y hy
    have hpp : 0 < p * (p + 1) := by positivity
    rw [pow_zero, mul_one, show -p * ((-p - 1) * (y + δ) ^ (-p - 2)) = p * (p + 1) * (y + δ) ^ (-p - 2) by ring,
      abs_of_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left b hpp.le, mul_pos hp h2]

variable {I : Type} [MeasurableSpace I] {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {X : I → Ω → ℝ} {Y : I → Ω' → ℝ}

/-- The mean over the first `n + 1` points. -/
def smp (f : I → Ω → ℝ≥0∞) (n : ℕ) (τ : ℕ → I) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), f (τ k) ω

/-- Kahane's inequality for the mean over finitely many points. -/
theorem finite_step (hp : 0 < p) (hδ : 0 < δ) (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P') (hX0 : ∀ i, P[X i] = 0)
    (hY0 : ∀ i, P'[Y i] = 0) (c : ℝ≥0) (n : ℕ) (τ : ℕ → I) (hcov : ∀ k l, covK X P (τ k) (τ l) ≤ covK Y P' (τ k) (τ l) + c) :
    ∫⁻ ω, Ph p δ (smp (wk X P) n τ ω) ∂P ≤
      ∫⁻ z, Ph p δ (ex (z.2 - c / 2) * smp (wk Y P') n τ z.1) ∂(P'.prod (gaussianReal 0 c)) := by
  have hXv : HasGaussianLaw (fun ω (k : Fin (n + 1)) => X (τ k) ω) P := DGMC.hasGaussianLaw_fintype hX fun k : Fin (n + 1) => τ k
  have hYv : HasGaussianLaw (fun ω (k : Fin (n + 1)) => Y (τ k) ω) P' := DGMC.hasGaussianLaw_fintype hY fun k : Fin (n + 1) => τ k
  have hP := hXv.isProbabilityMeasure
  have hP' := hYv.isProbabilityMeasure
  have hw : ∀ _ : Fin (n + 1), 0 < (((n + 1 : ℕ) : ℝ))⁻¹ := fun _ => by positivity
  have hK := kahane_convexity (kahaneFun_shift hp hδ) hw hXv (hasGaussianLaw_shiftVec hYv c) (fun k => hX0 _)
    (integral_shiftVec hYv (fun k => hY0 _) c) fun k l => by
      rw [cov_shiftVec hYv (fun k => hY0 _) c]; exact hcov k l
  have vX : ∀ k : Fin (n + 1), Var[fun ω => X (τ k) ω; P] = covK X P (τ k) (τ k) := fun k =>
    (covariance_self (hXv.aemeasurable.eval k)).symm
  have vY : ∀ k : Fin (n + 1), Var[fun ω => Y (τ k) ω; P'] = covK Y P' (τ k) (τ k) := fun k =>
    (covariance_self (hYv.aemeasurable.eval k)).symm
  set S : Ω → ℝ := fun ω => ∑ k : Fin (n + 1), (((n + 1 : ℕ) : ℝ))⁻¹ * Real.exp (X (τ k) ω - Var[fun ω => X (τ k) ω; P] / 2) with hS
  set T : Ω' × ℝ → ℝ := fun z => ∑ k : Fin (n + 1), (((n + 1 : ℕ) : ℝ))⁻¹ * Real.exp (shiftVec (fun ω (k : Fin (n + 1)) => Y (τ k) ω) z k -
    Var[fun z => shiftVec (fun ω (k : Fin (n + 1)) => Y (τ k) ω) z k; shiftMeas P' c] / 2) with hT
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun k _ => by positivity
  have hT0 : ∀ z, 0 ≤ T z := fun z => Finset.sum_nonneg fun k _ => by positivity
  have eS : ∀ ω, Ph p δ (smp (wk X P) n τ ω) = ENNReal.ofReal ((S ω + δ) ^ (-p)) := fun ω => by
    rw [← Ph_real hδ (hS0 ω)]
    congr 1
    rw [hS, smp]
    simp only [← Finset.mul_sum]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ => (Real.exp_pos _).le]
    simp only [vX, wk, ex]
  have eT : ∀ z, Ph p δ (ex (z.2 - c / 2) * smp (wk Y P') n τ z.1) = ENNReal.ofReal ((T z + δ) ^ (-p)) := fun z => by
    rw [← Ph_real hδ (hT0 z)]
    congr 1
    have e : T z = Real.exp (z.2 - c / 2) * ((((n + 1 : ℕ) : ℝ))⁻¹ * ∑ k : Fin (n + 1), Real.exp (Y (τ k) z.1 - covK Y P' (τ k) (τ k) / 2)) := by
      simp only [hT]
      rw [← Finset.mul_sum, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [variance_shiftVec hYv (fun k => hY0 _) c, vY, ← Real.exp_add]
      congr 1; simp only [shiftVec]; ring
    rw [e, smp, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun k _ => (Real.exp_pos _).le]
    rfl
  have bd : ∀ y : ℝ, 0 ≤ y → ‖(y + δ) ^ (-p)‖ ≤ δ ^ (-p) := fun y hy => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
  have mS : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun k _ => ((hXv.aemeasurable.eval k).sub_const _).exp.const_mul _
  have mT : AEMeasurable T (shiftMeas P' c) :=
    Finset.aemeasurable_fun_sum _ fun k _ => (((hasGaussianLaw_shiftVec hYv c).aemeasurable.eval k).sub_const _).exp.const_mul _
  have iS : Integrable (fun ω => (S ω + δ) ^ (-p)) P :=
    Integrable.of_bound ((mS.add_const δ).pow_const (-p)).aestronglyMeasurable (δ ^ (-p)) (ae_of_all _ fun ω => bd _ (hS0 ω))
  have iT : Integrable (fun z => (T z + δ) ^ (-p)) (shiftMeas P' c) :=
    Integrable.of_bound ((mT.add_const δ).pow_const (-p)).aestronglyMeasurable (δ ^ (-p)) (ae_of_all _ fun ω => bd _ (hT0 ω))
  simp only [eS, eT]
  rw [← ofReal_integral_eq_lintegral_ofReal iS (ae_of_all _ fun ω => by have := hS0 ω; positivity)]
  change _ ≤ ∫⁻ z, _ ∂(shiftMeas P' c)
  rw [← ofReal_integral_eq_lintegral_ofReal iT (ae_of_all _ fun ω => by have := hT0 ω; positivity)]
  exact ENNReal.ofReal_le_ofReal hK

/-- Means over independent points converge to the integral. -/
theorem sample_tendsto {m : Measure I} [IsProbabilityMeasure m] {f : I → ℝ≥0∞} (hf : Measurable f) (h0 : ∀ i, f i ≠ ⊤)
    (hfin : ∫⁻ i, f i ∂m ≠ ⊤) : ∀ᵐ τ ∂Measure.infinitePi (fun _ : ℕ => m),
      Tendsto (fun n : ℕ => ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), f (τ k)) atTop (𝓝 (∫⁻ i, f i ∂m)) := by
  set g : I → ℝ := fun i => (f i).toReal
  have hg : Measurable g := hf.ennreal_toReal
  have hgi : Integrable g m := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have hmp : ∀ k : ℕ, MeasurePreserving (fun τ : ℕ → I => τ k) (Measure.infinitePi fun _ : ℕ => m) m := fun k =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => m) k
  have hind : iIndepFun (fun (k : ℕ) (τ : ℕ → I) => g (τ k)) (Measure.infinitePi fun _ : ℕ => m) :=
    iIndepFun_infinitePi (X := fun _ => g) fun _ => hg
  have hS := strong_law_ae_real (fun (k : ℕ) (τ : ℕ → I) => g (τ k)) ((hmp 0).integrable_comp_of_integrable hgi)
    (fun i j hij => hind.indepFun hij) fun k => by
      refine ⟨(hg.comp (measurable_pi_apply k)).aemeasurable, (hg.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
      rw [show (fun τ : ℕ → I => g (τ k)) = g ∘ fun τ => τ k from rfl, show (fun τ : ℕ → I => g (τ 0)) = g ∘ fun τ => τ 0 from rfl,
        ← Measure.map_map hg (measurable_pi_apply k), ← Measure.map_map hg (measurable_pi_apply 0), (hmp k).map_eq, (hmp 0).map_eq]
  have e0 : ∫ τ, g (τ 0) ∂(Measure.infinitePi fun _ : ℕ => m) = ∫ i, g i ∂m := by
    have := integral_map (μ := Measure.infinitePi fun _ : ℕ => m) (measurable_pi_apply (0 : ℕ)).aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [(hmp 0).map_eq] at this; exact this.symm
  filter_upwards [hS] with τ hτ
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_add_atTop_iff_nat 1).2 hτ)
  rw [e0, integral_toReal hf.aemeasurable (ae_of_all _ fun i => (h0 i).lt_top), ENNReal.ofReal_toReal hfin] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ => ENNReal.toReal_nonneg,
    ← Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal (g (τ k)))]
  congr 1
  exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_toReal (h0 _)

/-- The same in the mean, with a factor `w`. -/
theorem sample_mean (hp : 0 < p) (hδ : 0 < δ) {m : Measure I} [IsProbabilityMeasure m] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : I → Ω → ℝ≥0∞} (hf : Measurable fun q : I × Ω => f q.1 q.2) (h0 : ∀ i ω, f i ω ≠ ⊤) (hfin : ∫⁻ ω, ∫⁻ i, f i ω ∂m ∂Q ≠ ⊤)
    {w : Ω → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ ω, w ω ≠ ⊤) :
    Tendsto (fun n => ∫⁻ τ, ∫⁻ ω, Ph p δ (w ω * smp f n τ ω) ∂Q ∂Measure.infinitePi (fun _ : ℕ => m)) atTop
      (𝓝 (∫⁻ ω, Ph p δ (w ω * ∫⁻ i, f i ω ∂m) ∂Q)) := by
  have mI : Measurable fun ω => ∫⁻ i, f i ω ∂m := (hf.comp measurable_swap).lintegral_prod_right'
  have mS : ∀ n, Measurable fun q : (ℕ → I) × Ω => Ph p δ (w q.2 * smp f n q.1 q.2) := fun n => by
    refine (Ph_cont p δ).measurable.comp ((hw.comp measurable_snd).mul (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => ?_)))
    exact hf.comp (f := fun q : (ℕ → I) × Ω => (q.1 k, q.2)) (((measurable_pi_apply (k : ℕ)).comp measurable_fst).prodMk measurable_snd)
  have e : ∀ n, ∫⁻ τ, ∫⁻ ω, Ph p δ (w ω * smp f n τ ω) ∂Q ∂Measure.infinitePi (fun _ : ℕ => m) =
      ∫⁻ ω, ∫⁻ τ, Ph p δ (w ω * smp f n τ ω) ∂Measure.infinitePi (fun _ : ℕ => m) ∂Q := fun n =>
    lintegral_lintegral_swap (mS n).aemeasurable
  simp only [e]
  have cB : ENNReal.ofReal δ ^ (-p) ≠ ⊤ := Ph_bd_top hδ
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal δ ^ (-p)) (fun n => ?_) (fun n => ae_of_all _ fun ω => ?_)
    (by rw [lintegral_const, measure_univ, mul_one]; exact cB) ?_
  · exact ((mS n).comp measurable_swap).lintegral_prod_right'.aemeasurable
  · refine (lintegral_mono fun τ => Ph_le hp _).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  · filter_upwards [ae_lt_top mI hfin] with ω hω
    have hl : ∫⁻ _, Ph p δ (w ω * ∫⁻ i, f i ω ∂m) ∂Measure.infinitePi (fun _ : ℕ => m) = Ph p δ (w ω * ∫⁻ i, f i ω ∂m) := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [← hl]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal δ ^ (-p))
      (fun n => ((mS n).comp measurable_prodMk_right).aemeasurable) (fun n => ae_of_all _ fun τ => Ph_le hp _)
      (by rw [lintegral_const, measure_univ, mul_one]; exact cB) ?_
    filter_upwards [sample_tendsto (hf.comp measurable_prodMk_right) (fun i => h0 i ω) hω.ne] with τ hτ
    exact ((Ph_cont p δ).tendsto _).comp (ENNReal.Tendsto.const_mul hτ (Or.inr (hw0 ω)))

/-- **Kahane's inequality for integrals of Wick exponentials.** If `Cov X ≤ Cov Y + c` on a set `S` of full measure `m`, then
`E ((∫ e^{X_i - Var/2} dm) + δ)^{-p} ≤ E (e^{N - c/2} (∫ e^{Y_i - Var/2} dm) + δ)^{-p}` with an independent `N` of variance `c`. -/
theorem kahane_int (hp : 0 < p) (hδ : 0 < δ) {m : Measure I} [IsProbabilityMeasure m] (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P') (hX0 : ∀ i, P[X i] = 0) (hY0 : ∀ i, P'[Y i] = 0) (mX : Measurable fun q : I × Ω => wk X P q.1 q.2)
    (mY : Measurable fun q : I × Ω' => wk Y P' q.1 q.2) (c : ℝ≥0) {S : Set I} (hS : ∀ᵐ i ∂m, i ∈ S)
    (hcov : ∀ i ∈ S, ∀ j ∈ S, covK X P i j ≤ covK Y P' i j + c) :
    ∫⁻ ω, Ph p δ (∫⁻ i, wk X P i ω ∂m) ∂P ≤
      ∫⁻ z, Ph p δ (ex (z.2 - c / 2) * ∫⁻ i, wk Y P' i z.1 ∂m) ∂(P'.prod (gaussianReal 0 c)) := by
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  have fX : ∫⁻ ω, ∫⁻ i, wk X P i ω ∂m ∂P ≠ ⊤ := by
    rw [lintegral_lintegral_swap (f := fun ω i => wk X P i ω) (mX.comp measurable_swap).aemeasurable]
    simp only [lintegral_wk hX hX0, lintegral_one, measure_univ]; exact ENNReal.one_ne_top
  have fY : ∫⁻ z : Ω' × ℝ, ∫⁻ i, wk Y P' i z.1 ∂m ∂(P'.prod (gaussianReal 0 c)) ≠ ⊤ := by
    have h1 : Measurable fun ω => ∫⁻ i, wk Y P' i ω ∂m := (mY.comp measurable_swap).lintegral_prod_right'
    rw [lintegral_prod (fun z : Ω' × ℝ => ∫⁻ i, wk Y P' i z.1 ∂m) (h1.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_lintegral_swap (f := fun ω i => wk Y P' i ω) (mY.comp measurable_swap).aemeasurable]
    simp only [lintegral_wk hY hY0, lintegral_one, measure_univ]; exact ENNReal.one_ne_top
  have t1 := sample_mean hp hδ (m := m) (Q := P) mX (fun i ω => ex_ne_top _) fX (w := fun _ => 1) measurable_const fun _ => ENNReal.one_ne_top
  have t2 := sample_mean hp hδ (m := m) (Q := P'.prod (gaussianReal 0 c)) (f := fun i z => wk Y P' i z.1)
    (mY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) (fun i ω => ex_ne_top _) fY (w := fun z => ex (z.2 - c / 2))
    (measurable_ex.comp (measurable_snd.sub_const _)) fun _ => ex_ne_top _
  simp only [one_mul] at t1
  refine le_of_tendsto_of_tendsto' t1 t2 fun n => lintegral_mono_ae ?_
  have hall : ∀ᵐ τ ∂Measure.infinitePi (fun _ : ℕ => m), ∀ k : ℕ, τ k ∈ S := ae_all_iff.2 fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => m) k).quasiMeasurePreserving.ae hS
  filter_upwards [hall] with τ hτ
  exact finite_step hp hδ hX hY hX0 hY0 c n τ fun k l => hcov _ (hτ k) _ (hτ l)

end MoT.S03A9B
