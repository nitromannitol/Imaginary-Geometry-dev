import IGBlueprint.Lib.N76_9FinDefs
import IGBlueprint.Lib.N75_0Fin
import IGBlueprint.Lib.N75_0FinDir
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N23_1FinCode
import QuantumZipper.Proofs.Probability.BMLLN

/-! # Node 76.9: the winding rate and its sign

At the first visit of the circle of radius `R` the angle of the ray differs from the center of the driver by a bounded amount (node 75.0), the
capacity time is `log R` up to a constant, and the center is a Brownian motion with a drift. The law of large numbers gives the rate. The rate is
read from the trace, and it is different for `μ` and `-μ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_9Fin

open IGBlueprint IGBlueprint.Lib.N75_0Fin IGBlueprint.Lib.CurveBorel

attribute [-instance] curveTopology

variable {q ρ μ : ℝ}

/-- The rate of the winding. -/
def Rate (L : ℝ) (e : PlaneRay) : Prop :=
  ∀ θ, e.physicalArg θ → Tendsto (fun R => θ (e.firstRadius R)/Real.log R) atTop (𝓝 L)

/-- **The rate of the winding of a stationary ray.** -/
theorem ae_rate (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ, Rate (2*q*μ/(ρ+2)) e := by
  have hn : 0 < ρ+2 := by linarith
  obtain ⟨B, -, hB, he⟩ := driftStep q ρ μ hq hρ 0
  obtain ⟨-, C, -, H⟩ := N75_0Fin.corrected q ρ μ hq hρ
  filter_upwards [H, QuantumZipper.BMLLN.ae_tendsto_div_atTop hB] with e ⟨h1, h2⟩ h3 θ hθ
  obtain ⟨b₀, -, h4⟩ := h2 (-θ) (by unfold negativeAngle; rwa [neg_neg])
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hT0 : ∀ᶠ R : ℝ in atTop, 0 < Real.log R ∧ 0 ≤ e.firstRadius R ∧ |e.firstRadius R - Real.log R| ≤ Real.log 4 := by
    filter_upwards [eventually_ge_atTop (4:ℝ)] with R hR
    have hR0 : (0:ℝ) < R := by linarith
    obtain ⟨a1, a2, -⟩ := h4 R hR0
    have a3 := Real.log_nonneg (show (1:ℝ) ≤ R/4 by linarith)
    refine ⟨Real.log_pos (by linarith), a3.trans a1, ?_⟩
    rw [Real.log_div hR0.ne' (by norm_num)] at a1
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  -- the time over the logarithm
  have hr : Tendsto (fun R => e.firstRadius R / Real.log R) atTop (𝓝 1) := by
    have a1 : Tendsto (fun R => Real.log 4 / Real.log R) atTop (𝓝 0) := hlog.const_div_atTop _
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a1)
    filter_upwards [hT0] with R ⟨b1, _, b3⟩
    rw [Real.norm_eq_abs, div_sub_one b1.ne', abs_div, abs_of_pos b1]
    gcongr
  have hTt : Tendsto (fun R => e.firstRadius R) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-Real.log 4) hlog)
    filter_upwards [hT0] with R ⟨_, _, b3⟩
    linarith [(abs_le.1 b3).1]
  have hTn : Tendsto (fun R => (e.firstRadius R).toNNReal) atTop atTop := tendsto_real_toNNReal_atTop.comp hTt
  have hBT := (h3.comp hTn).mul hr
  -- the bounded part
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ R : ℝ in atTop, |θ (e.firstRadius R) - 2*(Real.sqrt q*B (e.firstRadius R).toNNReal e+q*μ*e.firstRadius R)/(ρ+2)| ≤ M := by
    refine ⟨C + |b₀| + fullTurn*|ρ|/(ρ+2) + |e.reciprocalCenter ρ 0|, ?_⟩
    filter_upwards [hT0, eventually_gt_atTop (0:ℝ)] with R ⟨_, b2, _⟩ hR
    obtain ⟨-, -, a3⟩ := h4 R hR
    have a4 := h1 (e.firstRadius R)
    have a5 := he e (e.firstRadius R).toNNReal
    rw [Real.coe_toNNReal _ b2, zero_add] at a5
    set T := e.firstRadius R
    set c := Real.sqrt q*B T.toNNReal e+q*μ*T
    have a6 : θ T - 2*c/(ρ+2) = -((-θ) T-e.reciprocalU T-b₀) - b₀ + (e.reciprocalCenter ρ T-e.reciprocalU T) - e.reciprocalCenter ρ 0 := by
      have : -2*c/(ρ+2) = -(2*c/(ρ+2)) := by ring
      rw [this] at a5
      simp only [Pi.neg_apply]
      linarith
    rw [a6]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) a4)) le_rfl)
    rwa [abs_neg]
  have hbd : Tendsto (fun R => (θ (e.firstRadius R) - 2*(Real.sqrt q*B (e.firstRadius R).toNNReal e+q*μ*e.firstRadius R)/(ρ+2))/Real.log R)
      atTop (𝓝 0) := by
    have a1 : Tendsto (fun R => M / Real.log R) atTop (𝓝 0) := hlog.const_div_atTop _
    refine squeeze_zero_norm' ?_ a1
    filter_upwards [hM, hT0] with R b1 ⟨b2, _, _⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos b2]
    gcongr
  have hall := (hbd.add ((hBT.const_mul (2*Real.sqrt q/(ρ+2))).add (hr.const_mul (2*q*μ/(ρ+2)))))
  simp only [mul_zero, mul_one, zero_add] at hall
  refine hall.congr' ?_
  filter_upwards [hT0, hTt.eventually_gt_atTop 0] with R ⟨b1, b2, _⟩ b3
  simp only [Function.comp, Real.coe_toNNReal _ b2]
  field_simp
  ring

/-- A generated ray which avoids the origin has a continuous angle. -/
theorem exists_physicalArg {e : PlaneRay} (hc : Continuous e.η) (hn : ∀ t, e.η t ≠ 0) : ∃ θ, e.physicalArg θ := by
  obtain ⟨L, hL, h⟩ := N23_1.exists_logLift hc hn
  refine ⟨fun t => (L t).im, Complex.continuous_im.comp hL, fun t => ⟨hn t, ?_⟩⟩
  have h5 : Complex.exp (L t) = Complex.exp ((L t).re : ℂ) * Complex.exp (((L t).im : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, Complex.re_add_im]
  rw [← h t, Complex.norm_exp, h5, Complex.ofReal_exp, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rfl

/-- The regular rays with rate `L`. -/
def RateSet (L : ℝ) : Set PlaneRay :=
  {e | (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ ∀ t, e.η t ≠ 0) ∧ Rate L e}

/-- The path determines the rate. -/
theorem rate_unique {L L' : ℝ} {e e' : PlaneRay} (h : e ∈ RateSet L) (h' : e' ∈ RateSet L') (hp : e.path = e'.path) : L = L' := by
  have hη := N24_5.eta_eq_of_path h.1.1 h'.1.1 h.1.2.1 h'.1.2.1 hp
  obtain ⟨θ, hθ⟩ := exists_physicalArg (N24_5.continuous_η_of_generated h.1.1) h.1.2.2
  have hθ' : e'.physicalArg θ := ⟨hθ.1, fun t => by rw [← hη]; exact hθ.2 t⟩
  have h1 := h.2 θ hθ
  have h2 := h'.2 θ hθ'
  have h3 : ∀ R, e.firstRadius R = e'.firstRadius R := fun R => by unfold PlaneRay.firstRadius; rw [hη]
  simp only [h3] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Different rates give different laws of the path.** -/
theorem map_path_ne {L L' : ℝ} (hL : L ≠ L') {P P' : Measure PlaneRay} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : ∀ᵐ e ∂P, e ∈ RateSet L ∧ Continuous e.X) (h' : ∀ᵐ e ∂P', e ∈ RateSet L' ∧ Continuous e.X) :
    P.map PlaneRay.path ≠ P'.map PlaneRay.path := by
  have key : ∀ {K : ℝ} {Q : Measure PlaneRay} [IsProbabilityMeasure Q], (∀ᵐ e ∂Q, e ∈ RateSet K ∧ Continuous e.X) →
      ∃ A : Set N23_1Fin.RayCode, MeasurableSet A ∧ (∀ c ∈ A, N23_1Fin.decodeRay c ∈ RateSet K) ∧
        (∀ᵐ e ∂Q, ∃ c ∈ A, N23_1Fin.decodeRay c = e) ∧ Q.map PlaneRay.path = Q.map N24_5.pathM := by
    intro K Q _ hQ
    set N := toMeasurable Q {e | ¬(e ∈ RateSet K ∧ Continuous e.X)}
    have hN : Q N = 0 := by rw [measure_toMeasurable]; exact hQ
    have hsub : ∀ e ∉ N, e ∈ RateSet K ∧ Continuous e.X := fun e he => not_not.1 fun hh => he (subset_toMeasurable _ _ hh)
    refine ⟨N23_1Fin.decodeRay ⁻¹' Nᶜ, N23_1Fin.measurable_decodeRay (measurableSet_toMeasurable _ _).compl, fun c hc => (hsub _ hc).1, ?_, ?_⟩
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with e he
      obtain ⟨h1, h2⟩ := hsub e he
      have h3 : N23_1Fin.decodeRay (N23_1Fin.encodeRay e) = e :=
        N23_1Fin.decode_encode ⟨N24_5.continuous_U_of_generated h1.1.1, N24_5.continuous_η_of_generated h1.1.1, h2⟩
      exact ⟨N23_1Fin.encodeRay e, by rw [mem_preimage, h3]; exact he, h3⟩
    · exact Measure.map_congr (hQ.mono fun e he => N24_5.path_eq_pathM (N24_5.mem_regSet he.1.1.1 he.1.1.2.1))
  obtain ⟨A, hA, hA1, hA2, hA3⟩ := key h
  obtain ⟨A', hA', hA1', hA2', hA3'⟩ := key h'
  have hf : Measurable (N24_5.pathM ∘ N23_1Fin.decodeRay) := N24_5.measurable_pathM.comp N23_1Fin.measurable_decodeRay
  have hdis : Disjoint ((N24_5.pathM ∘ N23_1Fin.decodeRay) '' A) ((N24_5.pathM ∘ N23_1Fin.decodeRay) '' A') := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', he⟩
    have h1 := hA1 c hc
    have h2 := hA1' c' hc'
    refine hL (rate_unique h1 h2 ?_)
    rw [N24_5.path_eq_pathM (N24_5.mem_regSet h1.1.1 h1.1.2.1), N24_5.path_eq_pathM (N24_5.mem_regSet h2.1.1 h2.1.2.1)]
    exact he.symm
  obtain ⟨u, hu1, hu2, hu⟩ := (hA.analyticSet_image hf).measurablySeparable (hA'.analyticSet_image hf) hdis
  intro he
  rw [hA3, hA3'] at he
  have h1 : ∀ᵐ c ∂P.map N24_5.pathM, c ∈ u := by
    refine (ae_map_iff N24_5.measurable_pathM.aemeasurable hu).2 ?_
    filter_upwards [hA2] with e ⟨c, hc, hce⟩
    rw [← hce]
    exact hu1 (mem_image_of_mem (N24_5.pathM ∘ N23_1Fin.decodeRay) hc)
  rw [he] at h1
  have h2 := ae_of_ae_map N24_5.measurable_pathM.aemeasurable h1
  obtain ⟨e, ⟨c, hc, hce⟩, h3⟩ := (hA2'.and h2).exists
  rw [← hce] at h3
  exact Set.disjoint_left.1 hu2 (mem_image_of_mem (N24_5.pathM ∘ N23_1Fin.decodeRay) hc) h3

theorem ae_rateSet (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ, e ∈ RateSet (2*q*μ/(ρ+2)) ∧ Continuous e.X := by
  filter_upwards [N38_6Fin.wp_reg μ hq hρ, ae_rate μ hq hρ, (N38_6Fin.wp_law' μ hq hρ).2.1] with e h1 h2 h3 using ⟨⟨h1, h2⟩, h3.2.1⟩

/-- **The traces for `μ` and `-μ` have different laws** if `μ ≠ 0`. -/
theorem wpTrace_ne (hq : 0 < q) (hρ : -2 < ρ) (hμ : μ ≠ 0) : wpTrace q ρ μ ≠ wpTrace q ρ (-μ) := by
  have := (N38_6Fin.wp_law' μ hq hρ).1
  have := (N38_6Fin.wp_law' (-μ) hq hρ).1
  have hn : ρ+2 ≠ 0 := by linarith
  refine map_path_ne ?_ (ae_rateSet μ hq hρ) (ae_rateSet (-μ) hq hρ)
  intro h
  field_simp at h
  have h1 : q*μ = 0 := by nlinarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hq.ne' h2
  · exact hμ h2

/-- **The first clause of 76.9.** -/
theorem winding {p : Seed} (hp : p.good) : ∀ᵐ e ∂p.rayLaw, ∀ θ, e.physicalArg θ →
    Tendsto (fun R => θ (e.firstRadius R)/Real.log R) atTop (𝓝 (-(2*Real.sqrt p.q*p.b)/(p.ρ+2))) ∧
      -(2*Real.sqrt p.q*p.b)/(p.ρ+2) = -p.b/(chi p.q+p.A) := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
  have hn : p.ρ+2 ≠ 0 := by linarith [hp.2]
  have e1 : 2*p.q*p.μ/(p.ρ+2) = -(2*Real.sqrt p.q*p.b)/(p.ρ+2) := by
    unfold Seed.μ
    congr 1
    field_simp
    rw [Real.sq_sqrt hp.1.le]
    ring
  have e2 : chi p.q+p.A = (p.ρ+2)/(2*Real.sqrt p.q) := by
    unfold Seed.A Seed.r Seed.σ fullTurn
    have : lam p.q = π/Real.sqrt p.q := rfl
    rw [this]
    field_simp
    ring
  filter_upwards [ae_rate p.μ hp.1 hp.2] with e he θ hθ
  refine ⟨?_, ?_⟩
  · rw [← e1]; exact he θ hθ
  · rw [e2]; field_simp

/-- **The second clause of 76.9.** -/
theorem sign {p : Seed} (hp : p.good) (hb : p.b ≠ 0) : wpTrace p.q p.ρ p.μ ≠ wpTrace p.q p.ρ (-p.μ) :=
  wpTrace_ne hp.1 hp.2 (div_ne_zero (neg_ne_zero.2 hb) (Real.sqrt_pos.2 hp.1).ne')

end IGBlueprint.Lib.N76_9Fin
