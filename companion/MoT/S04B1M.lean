import MoT.S04B1K
import MoT.S04B1L
import MoT.S04B1H
import MoT.S04B1J

/-!
# B1, part M: (c), from the statement of Lemma 4.1

`bessel_clock_entrance_of`: if Lemma 4.1, first part, holds at all levels (`LastPassage`), then `U` of the first-hit chart in the time of the
clock is the Bessel process from zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {γ v d : ℝ}

theorem firstHit_of_nonneg (b : TwoSided) {x : ℝ} (hx : 0 ≤ x) : firstHit v d b x = driftPath v d 0 b.1 x := by
  rw [firstHit, ite_eq_left hx, driftPath, zero_add, Real.coe_toNNReal x hx]

theorem firstHit_of_nonpos {b : TwoSided} (hb : b.1 0 = 0 ∧ condPos v d b.2.1 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    firstHit v d b x = -condPos v d b.2.1 (-x).toNNReal := by
  rcases hx.lt_or_eq with h | rfl
  · rw [firstHit, ite_eq_right (not_le.2 h)]
  · rw [firstHit, ite_eq_left le_rfl]; simp [hb.1, hb.2]

theorem continuous_firstHit {b : TwoSided} (hb : b.1 0 = 0 ∧ condPos v d b.2.1 0 = 0) : Continuous (firstHit v d b) := by
  have h1 : Continuous fun x : ℝ => driftPath v d 0 b.1 x := continuous_driftPath b.1.continuous
  have h2 : Continuous fun x : ℝ => -condPos v d b.2.1 (-x).toNNReal :=
    ((continuous_condPos v d b.2.1).comp (continuous_real_toNNReal.comp continuous_neg)).neg
  have e : firstHit v d b = fun x => if x ≤ 0 then -condPos v d b.2.1 (-x).toNNReal else driftPath v d 0 b.1 x := by
    funext x
    split_ifs with h
    · exact firstHit_of_nonpos hb h
    · exact firstHit_of_nonneg b (not_le.1 h).le
  rw [e]
  refine Continuous.if_le h2 h1 continuous_id continuous_const fun x hx => ?_
  rw [hx]; simp [driftPath, hb.1, hb.2]

theorem measurePreserving_fst₃ : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
  (measurePreserving_fst (μ := Measure.pi fun _ : Fin 3 => wiener) (ν := Measure.pi fun _ : Fin 3 => wiener)).comp
    (measurePreserving_snd (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)))

theorem measurePreserving_fst₁ : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener :=
  measurePreserving_fst (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))

/-- The first-hit chart is a path from `-∞` as in part L. -/
theorem ae_twoGood (hL : ∀ m, 0 < m → LastPassage v d m) (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) :
    ∀ᵐ b ∂twoSided, TwoGood γ v (firstHit v d b) := by
  filter_upwards [ae_zero v d, measurePreserving_fst₃.quasiMeasurePreserving.ae (ae_integrableOn_exp_condPos hv d hγ),
    measurePreserving_fst₃.quasiMeasurePreserving.ae (ae_integrableOn_exp_condPos hv d (half_pos hγ)),
    measurePreserving_fst₃.quasiMeasurePreserving.ae (ae_tendsto_condPos hL hv),
    measurePreserving_fst₁.quasiMeasurePreserving.ae (ae_good hγ hv d 0)] with b h0 h1 h2 h3 h4
  have hX := continuous_firstHit h0
  have hneg : ∀ l : ℝ, IntegrableOn (fun t : ℝ => Real.exp (-l * condPos v d b.2.1 t.toNNReal)) (Ici 0) →
      ∀ x, IntegrableOn (fun t => Real.exp (l * firstHit v d b t)) (Iic x) := fun l hl x => by
    have h5 : IntegrableOn (fun t => Real.exp (l * firstHit v d b t)) (Iic 0) := by
      have h6 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ => Real.exp (-l * condPos v d b.2.1 t.toNNReal)) (s := Ici 0)).2 hl
      have e : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext x; simp
      rw [e] at h6
      refine h6.congr_fun (fun t ht => ?_) measurableSet_Iic
      simp only [Function.comp, firstHit_of_nonpos h0 (show t ≤ 0 from ht)]
      congr 1; ring
    have hc : Continuous fun t => Real.exp (l * firstHit v d b t) := (continuous_const.mul hX).rexp
    rcases le_total x 0 with hx | hx
    · exact h5.mono_set (Iic_subset_Iic.2 hx)
    · rw [← Iic_union_Icc_eq_Iic hx]
      exact h5.union hc.integrableOn_Icc
  have hI : ∀ x, IntegrableOn (speed γ v (firstHit v d b)) (Iic x) := fun x => (hneg γ h1 x).const_mul _
  refine ⟨hX, hI, hneg (γ / 2) h2, ?_, ?_⟩
  · have h5 : Tendsto (fun x : ℝ => -(γ / 2 * condPos v d b.2.1 (-x).toNNReal)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp ((h3.comp (tendsto_real_toNNReal_atTop.comp tendsto_neg_atBot_atTop)).const_mul_atTop (half_pos hγ))
    refine (Real.tendsto_exp_atBot.comp h5).congr' ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    simp only [Function.comp, uu, firstHit_of_nonpos h0 hx]
    congr 1; ring
  · have h5 := h4.1 hd
    refine tendsto_atTop_mono' _ ?_ (h5.comp tendsto_real_toNNReal_atTop)
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h6 : clk γ v (driftPath v d 0 b.1) x.toNNReal = ∫ r in (0 : ℝ)..x, speed γ v (firstHit v d b) r := by
      rw [clk, Real.coe_toNNReal x hx]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hx] at hr
      simp only [speed, firstHit_of_nonneg b hr.1]
    have h7 : 0 ≤ ∫ y in Iic 0, speed γ v (firstHit v d b) y := integral_nonneg fun y => (speed_pos hγ hv y).le
    rw [Function.comp, h6, ← intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI x), clock, univ_inter]
    linarith

/-- From the first hit of `-m` on, `U` is a Bessel path from `e^{-γm/2}`; its driving Brownian motion at the time `u`. -/
theorem exists_drive (hL : ∀ m, 0 < m → LastPassage v d m) (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) {m : ℝ} (hm : 0 < m) :
    ∃ β : ℝ≥0 → TwoSided → ℝ, IsPreBrownianReal β twoSided ∧ ∀ᵐ b ∂twoSided, ∀ u : ℝ≥0,
      inClock γ v (Ici 0) (sh (-(hitT v d m b : ℝ)) (firstHit v d b)) u = uu γ (firstHit v d b) (-(hitT v d m b : ℝ)) + β u b +
        ∫ r in (0 : ℝ)..u, coef γ v d / inClock γ v (Ici 0) (sh (-(hitT v d m b : ℝ)) (firstHit v d b)) r.toNNReal := by
  have hsv : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hW := isPreBrownianReal_shift (hL m hm) hv hd hm
  obtain ⟨W, hW1, hW2, hW3, hW4⟩ := exists_good_version hW (by
    filter_upwards [ae_zero v d] with b hb
    have := continuous_firstHit hb
    unfold undrift; fun_prop)
  obtain ⟨β, h1, -, -, h4⟩ := bessel_clock_forward_aux hW1 hW2 hW3 hγ hv hd (-m)
  refine ⟨β, h1, ?_⟩
  filter_upwards [h4, hW4, hW1.eval_zero_ae_eq_zero] with b hb' hWb hW0 u
  have hb := hb'.2
  have e : driftPath v d (-m) (W · b) = sh (-(hitT v d m b : ℝ)) (firstHit v d b) := by
    funext x
    simp only [driftPath, hWb, undrift, sh]
    field_simp; ring
  have e0 : uu γ (firstHit v d b) (-(hitT v d m b : ℝ)) = Real.exp (γ / 2 * -m) := by
    have h := congrFun e 0
    simp only [driftPath, sh, Real.toNNReal_zero, NNReal.coe_zero, mul_zero, add_zero] at h
    rw [show W 0 b = 0 from hW0, mul_zero, add_zero] at h
    rw [uu, ← h]
  rw [e] at hb
  rw [e0]
  exact hb.2.2.2.2 u

theorem tendsto_hitT (hL : ∀ m, 0 < m → LastPassage v d m) :
    ∀ᵐ b ∂twoSided, Tendsto (fun n : ℕ => -(hitT v d (n + 1) b : ℝ)) atTop atBot := by
  have h1 : ∀ᵐ b ∂twoSided, ∀ n : ℕ, condPos v d b.2.1 (hitT v d (n + 1) b) = n + 1 := ae_all_iff.2 fun n => by
    have h := (hL (n + 1) (by positivity)).1
    rw [← map_rPath] at h
    filter_upwards [measurePreserving_fst₃.quasiMeasurePreserving.ae (ae_of_ae_map (measurable_rPath v d).aemeasurable h)] with b hb
    exact (isClosed_eq (rPath v d b.2.1).continuous continuous_const).csSup_mem hb.1 hb.2
  filter_upwards [h1] with b hb
  refine tendsto_neg_atTop_atBot.comp (tendsto_coe_top.comp (tendsto_atTop.2 fun K => ?_))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := K)).bddAbove_image (continuous_condPos v d b.2.1).continuousOn
  filter_upwards [eventually_ge_atTop ⌈C⌉₊] with n hn
  by_contra hc
  have h2 := hC ⟨_, ⟨zero_le, (not_le.1 hc).le⟩, rfl⟩
  rw [hb n] at h2
  have h3 := (Nat.le_ceil C).trans (Nat.cast_le.2 hn)
  linarith

theorem coef_pos (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) : 0 < coef γ v d := by
  have : 0 ≤ 4 * d / (γ * v) := by positivity
  unfold coef dim; linarith

theorem bessel_clock_entrance_of (hL : ∀ m, 0 < m → LastPassage v d m) (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) :
    ∃ β : ℝ≥0 → TwoSided → ℝ, IsPreBrownianReal β twoSided ∧ (∀ b, Continuous (β · b)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ b ∂twoSided, (∀ x, IntegrableOn (speed γ v (firstHit v d b)) (Iic x)) ∧
        Tendsto (clock γ v univ (firstHit v d b)) atBot (𝓝 0) ∧ Tendsto (clock γ v univ (firstHit v d b)) atTop atTop ∧
        Tendsto (fun x => Real.exp (γ / 2 * firstHit v d b x)) atBot (𝓝 0) ∧
        InteractingSLE.Bessel.IsBesselPath (coef γ v d) 0 (β · b) (inClock γ v univ (firstHit v d b)) ∧
        ∀ t, inClock γ v univ (firstHit v d b) t = InteractingSLE.Bessel.besselProc (coef γ v d) 0 β t b := by
  have hG := ae_twoGood (γ := γ) hL hγ hv hd
  choose β' h1 h2 using fun n : ℕ => exists_drive (γ := γ) hL hγ hv hd (m := (n : ℝ) + 1) (by positivity)
  have hpre : IsPreBrownianReal (fun u b => drv2 γ v d (firstHit v d b) u) twoSided := by
    refine isPreBrownianReal_of_tendsto h1 fun u => ?_
    filter_upwards [hG, tendsto_hitT hL, ae_all_iff.2 h2] with b hb hT h
    exact tendsto_drv2 hγ hv hb hT u fun n => h n u
  obtain ⟨β, h3, h4, h5, h6⟩ := exists_good_version hpre (hG.mono fun b hb => continuous_drv2 hγ hv hb)
  have hBes : ∀ᵐ b ∂twoSided, InteractingSLE.Bessel.IsBesselPath (coef γ v d) 0 (β · b) (inClock γ v univ (firstHit v d b)) := by
    filter_upwards [hG, h6] with b hb hβ
    have hV0 := inClock_univ_zero hγ hv hb
    refine ⟨continuous_inClock_univ hγ hv hb, fun t => ?_, ?_, fun t => intervalIntegrable_inv hγ hv hb _ _, fun t => ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · exact hV0.ge
      · exact (inClock_univ_pos hγ hv hb (pos_iff_ne_zero.2 ht)).le
    · refine measure_mono_null (fun s hs => ?_) (measure_singleton (0 : ℝ))
      by_contra hc
      exact (inClock_univ_pos hγ hv hb (Real.toNNReal_pos.2 (lt_of_le_of_ne hs.1 (Ne.symm hc)))).ne' hs.2
    · simp only [div_eq_mul_inv]
      rw [hβ, drv2, intervalIntegral.integral_const_mul]; ring
  refine ⟨β, h3, h4, h5, ?_⟩
  filter_upwards [hG, hBes, InteractingSLE.Bessel.ae_eq_besselProc_of_isBesselPath h3 h4 h5 (coef_pos hγ hv hd) le_rfl hBes] with b hb hB hE
  exact ⟨hb.int, tendsto_clock_atBot hb, hb.top, hb.zero, hB, hE⟩

end MoT.S04B1
