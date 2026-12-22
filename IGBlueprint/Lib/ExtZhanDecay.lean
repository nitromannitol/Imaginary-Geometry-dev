import IGBlueprint.Lib.ExtZhanGen

/-! # Decay of supermartingales with strictly negative drift, and a uniqueness lemma -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper

namespace IGBlueprint.Lib.ExtZhan

variable {κ : ℝ}

/-- The drift coefficient of the homogeneous two-point function of degree `d` and gap exponent `s`. -/
def Ng (κ d s : ℝ) : ℝ := (2 - κ / 2) * d + κ / 2 * d ^ 2 - 2 * s

theorem exists_perturb {f : ℝ → ℝ} (hf : Continuous f) (h : f 0 < 0) : ∃ δ : ℝ, 0 < δ ∧ f δ < 0 := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < 0 :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const h
  obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2⟩

/-- **Integrability of the supremum.** -/
theorem sup_int {r r' s : ℝ} (hκ : 0 < κ) (hneg : Ng κ (r + r') s < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≥ M, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}, Frame κ P 𝓕 B → ∀ {u v : ℝ}, 0 < u → 0 < v →
      ∫⁻ ω, supr (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v m r r' 0 0 s t) ω ∂P ≠ ⊤ := by
  obtain ⟨ε, hε, h1⟩ := exists_perturb (f := fun ε => Ng κ ((1 + ε) * (r + r')) ((1 + ε) * s))
    (by unfold Ng; fun_prop) (by simpa using hneg)
  have he : 0 < 1 + ε := by linarith
  obtain ⟨M, hM, c, hc, hsl⟩ := sl (κ := κ) (r := (1 + ε) * r) (r' := (1 + ε) * r') (e := 0) (e' := 0)
    (s := (1 + ε) * s) hκ (by unfold Ng at h1; rw [← mul_add]; linarith)
  refine ⟨M, hM, fun m hm Ω mΩ P 𝓕 B fr u v hu hv => ?_⟩
  have hP := fr.bm.isProbabilityMeasure'
  have hm0 : 0 ≤ m := hM.trans hm
  obtain ⟨p1, p2, p3⟩ := fr.V2_props hu hv ((1 + ε) * m) ((1 + ε) * r) ((1 + ε) * r') 0 0 ((1 + ε) * s)
  have hSM : SM P 𝓕 (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v ((1 + ε) * m) ((1 + ε) * r) ((1 + ε) * r')
      0 0 ((1 + ε) * s) t) (mono ![(1 + ε) * r, (1 + ε) * r'] ![u, v]) := fun T τ hτ hτT =>
    le_self_add.trans (hsl ((1 + ε) * m) (by nlinarith) fr hu hv hτ hτT)
  have hθ1 : 1 / (1 + ε) < 1 := by rw [div_lt_one he]; linarith
  have hθ0 : 0 < 1 / (1 + ε) := by positivity
  have hmax := max_rpow p1 p2 p3 (mono_pos _ _) hSM hθ0
  refine ((lintegral_mono fun ω => ?_).trans_lt (hmax.trans_lt
    (ENNReal.mul_lt_top (maxC_ne_top hθ1).lt_top ENNReal.ofReal_lt_top))).ne
  refine iSup_le fun t => ?_
  have h2 : ENNReal.ofReal (V2 (drive κ B ω) u v ((1 + ε) * m) ((1 + ε) * r) ((1 + ε) * r') 0 0
      ((1 + ε) * s) t) ≤ supr (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v ((1 + ε) * m) ((1 + ε) * r)
        ((1 + ε) * r') 0 0 ((1 + ε) * s) t) ω :=
    le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (V2 (drive κ B ω) u v ((1 + ε) * m) ((1 + ε) * r)
      ((1 + ε) * r') 0 0 ((1 + ε) * s) t)) t
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h2 hθ0.le)
  beta_reduce
  rw [ENNReal.ofReal_rpow_of_nonneg (p3 t ω) hθ0.le, (fr.alive ω).V2_eq hu hv t.coe_nonneg,
    (fr.alive ω).V2_eq hu hv t.coe_nonneg, ← Real.exp_mul]
  congr 2
  field_simp
  ring

/-- **Decay along some times.** -/
theorem decay {r r' s : ℝ} (hκ : 0 < κ) (hneg : Ng κ (r + r') s < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≥ M, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}, Frame κ P 𝓕 B → ∀ {u v : ℝ}, 0 < u → 0 < v →
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0,
        ∫⁻ ω, ENNReal.ofReal (V2 (drive κ B ω) u v m r r' 0 0 s t) ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h1⟩ := exists_perturb (f := fun δ => Ng κ (r + δ + r') s)
    (by unfold Ng; fun_prop) (by simpa using hneg)
  obtain ⟨M1, hM1, c, hc, hsl⟩ := sl (κ := κ) (r := r) (r' := r') (e := 0) (e' := 0) (s := s) hκ
    (by unfold Ng at hneg; linarith)
  obtain ⟨M2, hM2, c2, hc2, hsl2⟩ := sl (κ := κ) (r := r + δ) (r' := r') (e := 0) (e' := 0) (s := s) hκ
    (by unfold Ng at h1; linarith)
  refine ⟨max M1 M2, le_max_of_le_left hM1, fun m hm Ω mΩ P 𝓕 B fr u v hu hv ε hε => ?_⟩
  have hP := fr.bm.isProbabilityMeasure'
  obtain ⟨p1, p2, p3⟩ := fr.V2_props hu hv m r r' 0 0 s
  set V : ℝ → Ω → ℝ := fun t ω => V2 (drive κ B ω) u v m r r' 0 0 s t with hV
  set a' := mono ![r + δ, r'] ![u, v] with ha'
  have ha'0 : 0 < a' := mono_pos _ _
  set a := mono ![r, r'] ![u, v] with ha
  by_contra hcon
  push Not at hcon
  -- choose the radius
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ R ^ (-δ) * a' ≤ ε / 2 := by
    have h2 : Tendsto (fun R : ℝ => R ^ (-δ) * a') atTop (𝓝 (0 * a')) :=
      (tendsto_rpow_neg_atTop hδ).mul_const _
    rw [zero_mul] at h2
    obtain ⟨R, h3, h4⟩ := ((h2.eventually_le_const (half_pos hε)).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h4, h3⟩
  have hsplit : ∀ (t : ℝ≥0) ω, V t ω ≤ R ^ 2 * ((1 / X (drive κ B ω) u t) ^ 2 * V t ω) +
      R ^ (-δ) * V2 (drive κ B ω) u v m (r + δ) r' 0 0 s t := by
    intro t ω
    have hX := (fr.alive ω).X_pos hu t.coe_nonneg
    have hV0 : 0 ≤ V t ω := p3 t ω
    have e1 : V2 (drive κ B ω) u v m (r + δ) r' 0 0 s t = X (drive κ B ω) u t ^ δ * V t ω := by
      simp only [hV]
      rw [(fr.alive ω).V2_eq hu hv t.coe_nonneg, (fr.alive ω).V2_eq hu hv t.coe_nonneg,
        Real.rpow_def_of_pos hX, ← Real.exp_add]
      congr 1; ring
    rw [e1]
    rcases le_total (X (drive κ B ω) u t) R with h | h
    · have h2 : 1 ≤ R ^ 2 * (1 / X (drive κ B ω) u t) ^ 2 := by
        rw [← mul_pow, mul_one_div]; exact one_le_pow₀ ((one_le_div hX).2 h)
      have h3 : 0 ≤ R ^ (-δ) * (X (drive κ B ω) u t ^ δ * V t ω) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 hV0]
    · have h2 : 1 ≤ R ^ (-δ) * X (drive κ B ω) u t ^ δ := by
        rw [Real.rpow_neg hR0.le, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hR0.le h hδ.le
      have h3 : 0 ≤ R ^ 2 * ((1 / X (drive κ B ω) u t) ^ 2 * V t ω) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 hV0]
  let q : ℝ → Ω → ℝ := fun t ω => (1 / X (drive κ B ω) u t) ^ 2 * V t ω
  have hq0 : ∀ (t : ℝ≥0) ω, 0 ≤ q t ω := fun t ω => mul_nonneg (sq_nonneg _) (p3 t ω)
  have hqm : ∀ t : ℝ≥0, Measurable (q t) := fun t =>
    (((measurable_const.div ((fr.measurable_X hu t).mono (𝓕.le t) le_rfl)).pow_const 2).mul
      ((p1 t).mono (𝓕.le t) le_rfl))
  have hqc : ∀ ω, Continuous fun t : ℝ≥0 => q t ω := fun ω =>
    ((continuous_nn ((fr.alive ω).contOn_q hu)).pow 2).mul (p2 ω)
  -- lower bound at every time
  have hlow : ∀ t : ℝ≥0, ENNReal.ofReal (ε / 2 / R ^ 2) ≤ ∫⁻ ω, ENNReal.ofReal (q t ω) ∂P := by
    intro t
    have h2 := hsl2 m ((le_max_right _ _).trans hm) fr hu hv (T := t) (isStoppingTime_const 𝓕 t) fun _ => le_rfl
    have h3 : ENNReal.ofReal ε ≤ ENNReal.ofReal (R ^ 2) * ∫⁻ ω, ENNReal.ofReal (q t ω) ∂P +
        ENNReal.ofReal (ε / 2) := by
      calc ENNReal.ofReal ε ≤ ∫⁻ ω, ENNReal.ofReal (V t ω) ∂P := (hcon t).le
        _ ≤ ∫⁻ ω, (ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (q t ω) + ENNReal.ofReal (R ^ (-δ)) *
              ENNReal.ofReal (V2 (drive κ B ω) u v m (r + δ) r' 0 0 s t)) ∂P := lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hq0 t ω)) (mul_nonneg (by positivity)
                ((fr.V2_props hu hv m (r + δ) r' 0 0 s).2.2 t ω))]
            exact ENNReal.ofReal_le_ofReal (hsplit t ω)
        _ = ENNReal.ofReal (R ^ 2) * ∫⁻ ω, ENNReal.ofReal (q t ω) ∂P + ENNReal.ofReal (R ^ (-δ)) *
              ∫⁻ ω, ENNReal.ofReal (V2 (drive κ B ω) u v m (r + δ) r' 0 0 s t) ∂P := by
            rw [lintegral_add_left (((hqm t).ennreal_ofReal).const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            gcongr
            refine (mul_le_mul_right (le_self_add.trans h2) _).trans ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hR
    have hR2 : 0 < R ^ 2 := by positivity
    rw [ENNReal.ofReal_div_of_pos hR2]
    refine ENNReal.div_le_of_le_mul' ?_
    have e : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [e] at h3
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  -- upper bound of the time integral
  have hup : ∀ T : ℝ≥0, ENNReal.ofReal c * (ENNReal.ofReal T * ENNReal.ofReal (ε / 2 / R ^ 2)) ≤
      ENNReal.ofReal a := by
    intro T
    have h2 := hsl m ((le_max_left _ _).trans hm) fr hu hv (T := T) (isStoppingTime_const 𝓕 T) fun _ => le_rfl
    refine le_trans (mul_le_mul_right ?_ _) (le_add_self.trans h2)
    let q' : ℝ → Ω → ℝ := fun t ω => q (t.toNNReal : ℝ) ω
    have hj : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => ENNReal.ofReal (q' t ω)) := by
      have h3 : Measurable (Function.uncurry q') := measurable_uncurry_of_continuous_of_measurable
        (fun ω => (hqc ω).comp continuous_real_toNNReal) fun t => hqm _
      exact (h3.comp measurable_swap).ennreal_ofReal
    have h4 : ∀ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..T, (1 / X (drive κ B ω) u t) ^ 2 * V t ω) =
        ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (q' t ω) := by
      intro ω
      have hq'c : Continuous fun t => q' t ω := (hqc ω).comp continuous_real_toNNReal
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((hq'c.intervalIntegrable 0 T).1) (ae_of_all _ fun t => hq0 _ ω),
        ← intervalIntegral.integral_of_le T.coe_nonneg]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le T.coe_nonneg] at ht
      simp only [q', q, Real.coe_toNNReal t ht.1]
    calc ENNReal.ofReal T * ENNReal.ofReal (ε / 2 / R ^ 2)
        = ∫⁻ _ in Ioc (0 : ℝ) T, ENNReal.ofReal (ε / 2 / R ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ ω, ENNReal.ofReal (q' t ω) ∂P := lintegral_mono fun t => hlow _
      _ = ∫⁻ ω, (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (q' t ω)) ∂P :=
          (lintegral_lintegral_swap hj.aemeasurable).symm
      _ = _ := lintegral_congr fun ω => (h4 ω).symm
  have hb : 0 < c * (ε / 2 / R ^ 2) := by positivity
  set T : ℝ≥0 := ⟨(|a| + 1) / (c * (ε / 2 / R ^ 2)), by positivity⟩ with hT
  have h5 := hup T
  rw [← ENNReal.ofReal_mul T.coe_nonneg, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_le_ofReal_iff (mono_pos _ _).le] at h5
  have e : c * ((T : ℝ) * (ε / 2 / R ^ 2)) = |a| + 1 := by
    change c * ((|a| + 1) / (c * (ε / 2 / R ^ 2)) * (ε / 2 / R ^ 2)) = _
    field_simp
  rw [e] at h5
  linarith [le_abs_self a]

end IGBlueprint.Lib.ExtZhan
