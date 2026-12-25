import MoT.S04B1A
import MoT.S04B1Def
import MoT.SrfRad

/-!
# B1, part E: two facts on Brownian paths

* `map_toPath_eq_wiener`: the law on `HalfPath` of a Brownian motion is `wiener`;
* `ae_tendsto_integral_exp`: `∫₀^∞ e^{λ w} = ∞` almost surely, `λ ≠ 0` (zero-one law for the tail, and symmetry);
* `integrableOn_exp_of_drift`: a path with `g(x)/x → d < 0` has `∫₀^∞ e^{κ g} < ∞` and `e^{κ g} → 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_id_of_eval (m : MeasurableSpace Ω) {F : Ω → HalfPath} (h : ∀ t : ℝ≥0, Measurable fun x => F x t) : Measurable F :=
  ContinuousMap.measurable_iff_eval.2 h

theorem isProjectiveLimit_path {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X Q)
    (hXm : ∀ t, Measurable (X t)) : IsProjectiveLimit (Q.map fun ω t => X t ω) ProbabilityTheory.BrownianReal.projectiveFamily := by
  intro I
  rw [← (hX.hasLaw I).map_eq, Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.2 hXm)]
  rfl

/-- Two finite measures on `HalfPath` with the same law of the coordinates agree. -/
theorem halfPath_ext {μ ν : Measure HalfPath}
    (h : μ.map (fun w (t : ℝ≥0) => w t) = ν.map (fun w (t : ℝ≥0) => w t)) : μ = ν := by
  have hj : Measurable fun (w : HalfPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  have hle : (inferInstance : MeasurableSpace HalfPath) ≤ MeasurableSpace.comap (fun (w : HalfPath) (t : ℝ≥0) => w t) MeasurableSpace.pi := by
    have : @Measurable HalfPath HalfPath (MeasurableSpace.comap (fun (w : HalfPath) (t : ℝ≥0) => w t) MeasurableSpace.pi) _ id :=
      measurable_id_of_eval _ fun t => (measurable_pi_apply t).comp (comap_measurable _)
    simpa using this.comap_le
  refine Measure.ext fun A hA => ?_
  obtain ⟨S, hS, rfl⟩ := hle A hA
  rw [← Measure.map_apply hj hS, h, Measure.map_apply hj hS]

theorem isPreBrownianReal_coord : IsPreBrownianReal (fun (t : ℝ≥0) (w : HalfPath) => w t) wiener := isWiener_wiener.toIsPreBrownianReal

/-- **The law of a Brownian path is Wiener measure.** -/
theorem map_toPath_eq_wiener {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) {F : Ω → HalfPath}
    (hF : ∀ ω t, F ω t = B t ω) : Measurable F ∧ P.map F = wiener := by
  have hFm : Measurable F := ContinuousMap.measurable_iff_eval.2 fun t => by simpa only [hF] using hBm t
  have hj : Measurable fun (w : HalfPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  refine ⟨hFm, halfPath_ext ?_⟩
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hBp : Measurable fun ω (t : ℝ≥0) => B t ω := measurable_pi_iff.2 hBm
  rw [Measure.map_map hj hFm]
  have e : (fun (w : HalfPath) (t : ℝ≥0) => w t) ∘ F = fun ω t => B t ω := by funext ω t; exact hF ω t
  rw [e]
  have hfin : ∀ I, IsFiniteMeasure (ProbabilityTheory.BrownianReal.projectiveFamily I) := fun I => by infer_instance
  exact IsProjectiveLimit.unique (isProjectiveLimit_path hB hBm) (isProjectiveLimit_path isPreBrownianReal_coord fun t => ContinuousMap.measurable_eval t)

/-- The path of a process with continuous paths. -/
def toPath (B : ℝ≥0 → Ω → ℝ) (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : HalfPath := ⟨(B · ω), hBc ω⟩

theorem ae_of_ae_wiener {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    {p : HalfPath → Prop} (h : ∀ᵐ w ∂wiener, p w) : ∀ᵐ ω ∂P, p (toPath B hBc ω) := by
  obtain ⟨h1, h2⟩ := map_toPath_eq_wiener hB hBm (F := toPath B hBc) fun _ _ => rfl
  rw [← h2] at h
  exact ae_of_ae_map h1.aemeasurable h

theorem ae_wiener_neg {p : HalfPath → Prop} (h : ∀ᵐ w ∂wiener, p w) : ∀ᵐ w ∂wiener, p (-w) := by
  have := ae_of_ae_wiener (B := fun t (w : HalfPath) => -w t) isPreBrownianReal_coord.neg (fun w => w.continuous.neg)
    (fun t => (ContinuousMap.measurable_eval t).neg) h
  exact this

/-- The path `r ↦ e^{l w(r⁺)}` is continuous. -/
theorem continuous_expPath (l : ℝ) (w : HalfPath) : Continuous fun r : ℝ => Real.exp (l * w r.toNNReal) :=
  (continuous_const.mul (w.continuous.comp continuous_real_toNNReal)).rexp

theorem monotone_integral {q : ℝ → ℝ} (hq : Continuous q) (h0 : ∀ r, 0 ≤ q r) : Monotone fun x : ℝ => ∫ r in (0 : ℝ)..x, q r := by
  intro s t hst
  have := intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 s) (hq.intervalIntegrable s t) (μ := volume)
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hst fun r _ => h0 r
  simp only; linarith

/-- `∫₀^∞ e^{l w} = ∞`. -/
theorem ae_tendsto_integral_exp (l : ℝ) :
    ∀ᵐ w ∂wiener, Tendsto (fun x : ℝ => ∫ r in (0 : ℝ)..x, Real.exp (l * w r.toNNReal)) atTop atTop := by
  set F : ℝ → HalfPath → Prop := fun l w => ∀ m : ℕ, ∃ N : ℕ, (m : ℝ) ≤ ∫ r in (0 : ℝ)..N, Real.exp (l * w r.toNNReal) with hF
  have hFt : ∀ l w, F l w → Tendsto (fun x : ℝ => ∫ r in (0 : ℝ)..x, Real.exp (l * w r.toNNReal)) atTop atTop := by
    intro l w h
    refine tendsto_atTop_atTop_of_monotone (monotone_integral (continuous_expPath l w) fun r => (Real.exp_pos _).le) fun b => ?_
    obtain ⟨N, hN⟩ := h ⌈b⌉₊
    exact ⟨N, (Nat.le_ceil b).trans hN⟩
  suffices h : ∀ᵐ w ∂wiener, F l w from h.mono fun w hw => hFt l w hw
  -- tail measurability
  have htail : MeasurableSet[QuantumZipper.TailTrivial.tailFar fun (t : ℝ≥0) (w : HalfPath) => w t] {w | F l w} := by
    refine MeasurableSpace.measurableSet_iInf.2 fun t => ?_
    set 𝒯 := MeasurableSpace.comap (fun (w : HalfPath) (u : Set.Ici t) => w u) inferInstance
    have e : {w | F l w} = {w | ∀ m : ℕ, ∃ N : ℕ, (m : ℝ) ≤ ∫ r in (t : ℝ)..(max N t : ℝ), Real.exp (l * w (max r.toNNReal t))} := by
      ext w
      have hc := continuous_expPath l w
      have hmono := monotone_integral hc fun r => (Real.exp_pos _).le
      have hsplit : ∀ N : ℕ, ∫ r in (t : ℝ)..(max N t : ℝ), Real.exp (l * w (max r.toNNReal t)) =
          (∫ r in (0 : ℝ)..(max N t : ℝ), Real.exp (l * w r.toNNReal)) - ∫ r in (0 : ℝ)..t, Real.exp (l * w r.toNNReal) := fun N => by
        rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le (le_max_right _ _)] at hr
        rw [max_eq_left (NNReal.coe_le_coe.1 (hr.1.trans (Real.le_coe_toNNReal r)))]
      simp only [mem_ofPred_eq, hF, hsplit]
      set I := ∫ r in (0 : ℝ)..t, Real.exp (l * w r.toNNReal)
      constructor
      · intro h m
        obtain ⟨N, hN⟩ := h ⌈(m : ℝ) + I⌉₊
        refine ⟨N, ?_⟩
        have h1 := hmono (le_max_left (N : ℝ) t)
        have h2 := Nat.le_ceil ((m : ℝ) + I)
        simp only at h1; linarith
      · intro h m
        obtain ⟨N, hN⟩ := h m
        refine ⟨max N ⌈t⌉₊, ?_⟩
        have h1 := hmono (show (max N t : ℝ) ≤ ((max N ⌈t⌉₊ : ℕ) : ℝ) by
          push_cast; exact max_le_max le_rfl (NNReal.coe_le_coe.2 (Nat.le_ceil t)))
        have h2 : 0 ≤ I := intervalIntegral.integral_nonneg t.2 fun r _ => (Real.exp_pos _).le
        simp only at h1; linarith
    rw [e]
    have hm : ∀ N : ℕ, Measurable[𝒯] fun w : HalfPath => ∫ r in (t : ℝ)..(max N t : ℝ), Real.exp (l * w (max r.toNNReal t)) := fun N => by
      have h1 := measurable_integral_path (m := 𝒯) (ρ := fun r (w : HalfPath) => Real.exp (l * w (max r t))) (t := max (N : ℝ≥0) t)
        (fun r _ => ?_) (fun w => by have := w.continuous; fun_prop) t (le_max_right _ _)
      · simpa using h1
      · have h2 : Measurable[𝒯] fun w : HalfPath => w (max r t) := by
          have h3 : Measurable[𝒯] fun (w : HalfPath) (u : Set.Ici t) => w u := comap_measurable _
          exact (measurable_pi_apply (X := fun _ : Set.Ici t => ℝ) (⟨max r t, show t ≤ max r t from le_max_right r t⟩ : Set.Ici t)).comp h3
        exact (h2.const_mul l).exp
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => measurableSet_le measurable_const (hm N)
  have hp := QuantumZipper.TailTrivial.isTrivialSigma_tailFar isPreBrownianReal_coord (fun t => ContinuousMap.measurable_eval t) _ htail
  rcases hp with hp | hp
  · exfalso
    have h1 : ∀ᵐ w ∂wiener, ¬ F l w := measure_eq_zero_iff_ae_notMem.1 hp
    obtain ⟨w, h2, h3⟩ := (h1.and (ae_wiener_neg h1)).exists
    simp only [hF, not_forall, not_exists, not_le] at h2 h3
    obtain ⟨m, hm⟩ := h2
    obtain ⟨m', hm'⟩ := h3
    have h4 := hm (m + m')
    have h5 := hm' (m + m')
    have hc := continuous_expPath l w
    have hc' := continuous_expPath l (-w)
    have h6 : ((m + m' : ℕ) : ℝ) * 2 ≤ ∫ r in (0 : ℝ)..(m + m' : ℕ), (Real.exp (l * w r.toNNReal) + Real.exp (l * (-w) r.toNNReal)) := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := ((m + m' : ℕ) : ℝ)) (Nat.cast_nonneg _)
        (f := fun _ => (2 : ℝ)) (g := fun r => Real.exp (l * w r.toNNReal) + Real.exp (l * (-w) r.toNNReal))
        (continuous_const.intervalIntegrable _ _) ((hc.add hc').intervalIntegrable _ _) fun r _ => by
          have h7 := Real.add_one_le_exp (l * w r.toNNReal)
          have h8 := Real.add_one_le_exp (l * (-w) r.toNNReal)
          simp only [ContinuousMap.neg_apply, mul_neg] at h8 ⊢
          linarith
      simpa using this
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)] at h6
    push_cast at h4 h5 h6
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    have : (0 : ℝ) ≤ m' := m'.cast_nonneg
    linarith
  · have hle : QuantumZipper.TailTrivial.tailFar (fun (t : ℝ≥0) (w : HalfPath) => w t) ≤ (inferInstance : MeasurableSpace HalfPath) :=
      (iInf_le _ 0).trans (measurable_pi_iff.2 fun u => ContinuousMap.measurable_eval _).comap_le
    exact (mem_ae_iff_prob_eq_one (hle _ htail)).2 hp

theorem integrableOn_exp_of_drift {g : ℝ → ℝ} (hg : Continuous g) {d : ℝ} (hd : d < 0) (h : Tendsto (fun x => x⁻¹ * g x) atTop (𝓝 d))
    {κ : ℝ} (hκ : 0 < κ) : IntegrableOn (fun x => Real.exp (κ * g x)) (Ici 0) ∧ Tendsto (fun x => Real.exp (κ * g x)) atTop (𝓝 0) := by
  have h1 : ∀ᶠ x in atTop, κ * g x ≤ -(κ * (-d / 2)) * x := by
    filter_upwards [(tendsto_order.1 h).2 (d / 2) (by linarith), eventually_gt_atTop 0] with x hx hx0
    have : g x ≤ d / 2 * x := by
      have := mul_lt_mul_of_pos_right hx hx0
      rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one] at this
      exact this.le
    nlinarith
  have hpos : 0 < κ * (-d / 2) := mul_pos hκ (by linarith)
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrable_of_isBigO_exp_neg hpos (by fun_prop) (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [h1] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.2 hx
  · refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' _ h1 ?_)
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)

theorem ae_tendsto_div : ∀ᵐ w : HalfPath ∂wiener, ∀ v d x₀ : ℝ, Tendsto (fun x => x⁻¹ * driftPath v d x₀ w x) atTop (𝓝 d) := by
  filter_upwards [QuantumZipper.BMLLN.ae_tendsto_div_atTop (B := fun (t : ℝ≥0) (w : HalfPath) => w t) isWiener_wiener] with w hw v d x₀
  have h1 : Tendsto (fun x : ℝ => x⁻¹ * w x.toNNReal) atTop (𝓝 0) := by
    refine (hw.comp tendsto_real_toNNReal_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp [Real.coe_toNNReal x hx]
  have h2 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const x₀).add ((h1.const_mul (Real.sqrt v)).add_const d)
  simp only [zero_mul, mul_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [driftPath, Real.coe_toNNReal x hx.le]
  field_simp
  ring

end MoT.S04B1
