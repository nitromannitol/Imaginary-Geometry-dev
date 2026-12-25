import MoT.S06O2P

/-!
# O2, part Q: the growth (6.2) for a Gaussian field on the strip with a rough kernel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

section
variable {K : ℂ → ℂ → ℝ} {C θ : ℝ} {H : Ω → Fld quantumStrip}

theorem thin_cut (n l : ℕ) : Thin (fun y => chi l y * wave n y) 1 :=
  ⟨abs_cut_le n l, fun y _ _ => dep_le_one y⟩

theorem subG_pre (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) (n k : ℕ) {x R : ℝ} (hR : 1 ≤ R)
    (hx : |x| + 1 ≤ R) : SubG P (fun ω => pre n k k (H ω) x) √(C * R * (I₀ + 1)) := by
  have h0 := I₀_nonneg
  have h1 := hK.one_le
  refine subG_avg hK hH (ver_chi k n) one_pos le_rfl (thin_cut n k) k hR hx ?_
  rw [Real.one_rpow, mul_one, Real.sq_sqrt (by positivity)]

theorem subG_pre_inc (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) (n k : ℕ) {x y R : ℝ} (hR : 1 ≤ R)
    (hx : |x| + 1 ≤ R) (hy : |y| + 1 ≤ R) (hxy : x < y) :
    SubG P (fun ω => pre n k k (H ω) y - pre n k k (H ω) x) (2 * √(lam C R) * (y - x) ^ (θ / 2)) := by
  have hθ := hK.pos
  have hl := lam_pos (R := R) hK.one_le
  set δ := y - x
  have hδ : 0 < δ := sub_pos.2 hxy
  have hδp : 0 < δ ^ (θ / 2) := Real.rpow_pos_of_pos hδ _
  have hsl : 0 < √(lam C R) := Real.sqrt_pos.2 hl
  rcases le_total δ 1 with hc | hc
  · have h := subG_dif (s := √(lam C R) * δ ^ (θ / 2)) hK hH (ver_chi k n) one_pos le_rfl (thin_cut n k) k k (x := y) (x' := x) hR hy hx
      (by rw [sub_self, abs_zero, add_zero, abs_of_pos hδ]) hδ hc (by
        rw [Real.one_rpow, mul_one, mul_pow, Real.sq_sqrt hl.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
        apply le_of_eq; congr 2; push_cast; ring)
    have e : (fun ω => H ω (prodTest (dif k k y x) fun y => chi k y * wave n y)) =
        fun ω => pre n k k (H ω) y - pre n k k (H ω) x := by
      funext ω
      rw [pre_eq, pre_eq, show dif k k y x = fun t => rho k (y - t) - rho k (x - t) from rfl,
        prodTest_sub_left ((fam_rho _).hor y) ((fam_rho _).hor x) (ver_chi k n), map_sub]
    rw [e] at h
    exact h.mono (by positivity) (by nlinarith [mul_pos hsl hδp])
  · have h1 := subG_sub hH _ _ (subG_pre hK hH n k hR hy) (subG_pre hK hH n k hR hx)
    refine h1.mono (by positivity) ?_
    have h2 : 1 ≤ δ ^ (θ / 2) := Real.one_le_rpow hc (by linarith)
    have h3 : √(C * R * (I₀ + 1)) ≤ √(lam C R) := Real.sqrt_le_sqrt (CR_le hK.one_le hR)
    calc 2 * √(C * R * (I₀ + 1)) ≤ 2 * √(lam C R) * 1 := by linarith
      _ ≤ _ := by gcongr

/-- Uniform in the mode and in the width; the size is `R^{3/2}`. -/
theorem lintegral_pre (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) :
    ∃ Z : ℝ≥0∞, Z ≠ ∞ ∧ ∀ (n k : ℕ) (j : ℤ), ∫⁻ ω, bandSup (pre n k k (H ω)) j ∂P ≤
      Z * ENNReal.ofReal ((|(j : ℝ)| + 3) * √(|(j : ℝ)| + 3)) := by
  have := hH.prob
  have hθ := hK.pos
  have hC := hK.one_le
  have h0 := I₀_nonneg
  set D := √(C * (I₀ + 1))
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  set E := 2 * C / θ + 9
  have hE : 0 < E := by positivity
  set Z₁ := ∑' m : ℕ, ENNReal.ofReal (2 * D * two (θ / 2) ^ (m + 1) * (m + 8))
  refine ⟨(ENNReal.ofReal D + Z₁) * ENNReal.ofReal E, ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, sum_geo (two_pos _).le (two_lt_one (by linarith))⟩) ENNReal.ofReal_ne_top, fun n k j => ?_⟩
  set R := |(j : ℝ)| + 3
  have hR : 1 ≤ R := by have := abs_nonneg (j : ℝ); simp only [R]; linarith
  have hR0 : 0 < R := by linarith
  have hsR : 1 ≤ √R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR
  have hl := lam_pos (R := R) hC
  set m₀ : ℕ := ⌈2 * C * R / θ⌉₊
  have hm1 : 2 * C * R / θ ≤ m₀ := Nat.le_ceil _
  have hm2 : (m₀ : ℝ) + 8 ≤ E * R := by
    have : (m₀ : ℝ) < 2 * C * R / θ + 1 := Nat.ceil_lt_add_one (by positivity)
    calc (m₀ : ℝ) + 8 ≤ 2 * C * R / θ + 9 * R := by linarith
      _ = E * R := by simp only [E]; ring
  have hsmall : √(lam C R) * two (θ / 2) ^ m₀ ≤ D := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hl.le]
    have h1 : (two (θ / 2) ^ m₀) ^ 2 = Real.exp (-(m₀ * θ * Real.log 2)) := by
      rw [two_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by positivity),
        Real.log_pow, one_div, Real.log_inv]
      congr 1; push_cast; ring
    have h2 : C * R ≤ m₀ * θ * Real.log 2 := by
      have h3 : 2 * C * R ≤ m₀ * θ := by rwa [div_le_iff₀ hθ] at hm1
      nlinarith [Real.log_two_gt_d9, mul_pos (show (0 : ℝ) < C by linarith) hR0]
    rw [h1]
    unfold lam
    calc C * Real.exp (C * R) * (I₀ + 1) * Real.exp (-(m₀ * θ * Real.log 2))
        = C * (I₀ + 1) * Real.exp (C * R - m₀ * θ * Real.log 2) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ C * (I₀ + 1) * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := mul_one _
  have h := lintegral_sup_le (P := P) (V := fun ω x => pre n k k (H ω) x) (fun ω => continuous_pre n k k (H ω)) (j : ℝ) m₀
    (s := √(C * R * (I₀ + 1))) (σ := 2 * √(lam C R)) (η := θ / 2) (Real.sqrt_pos.2 (by positivity))
    (by have := Real.sqrt_pos.2 hl; positivity)
    (fun x hx => subG_pre hK hH n k hR (abs_le_band hx))
    (fun x hx y hy hxy => subG_pre_inc hK hH n k hR (abs_le_band hx) (abs_le_band hy) hxy)
  refine h.trans ?_
  have e1 : √(C * R * (I₀ + 1)) = D * √R := by
    rw [show C * R * (I₀ + 1) = C * (I₀ + 1) * R by ring, Real.sqrt_mul (by positivity)]
  rw [mul_assoc (ENNReal.ofReal D + Z₁), ← ENNReal.ofReal_mul hE.le, add_mul, ← ENNReal.tsum_mul_right, ← ENNReal.ofReal_mul hD.le]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.tsum_le_tsum fun m => ?_)
  · rw [e1]
    calc D * √R * (m₀ + 8) ≤ D * √R * (E * R) := by gcongr
      _ = _ := by ring
  · have h2 : 0 < two (θ / 2) ^ (m + 1) := pow_pos (two_pos _) _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : ((1 / 2 : ℝ) ^ (m₀ + m + 1)) ^ (θ / 2) = two (θ / 2) ^ m₀ * two (θ / 2) ^ (m + 1) := by
      rw [← two_pow, ← pow_add, add_assoc]
    have h3 : (((m₀ + m : ℕ) : ℝ) + 8) ≤ (m + 8) * (E * R) := by
      push_cast
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      nlinarith
    rw [e2]
    calc 2 * √(lam C R) * (two (θ / 2) ^ m₀ * two (θ / 2) ^ (m + 1)) * (((m₀ + m : ℕ) : ℝ) + 8)
        = 2 * (√(lam C R) * two (θ / 2) ^ m₀) * two (θ / 2) ^ (m + 1) * (((m₀ + m : ℕ) : ℝ) + 8) := by ring
      _ ≤ 2 * D * two (θ / 2) ^ (m + 1) * ((m + 8) * (E * R)) := by gcongr
      _ = 2 * D * two (θ / 2) ^ (m + 1) * (m + 8) * (E * (R * 1)) := by ring
      _ ≤ 2 * D * two (θ / 2) ^ (m + 1) * (m + 8) * (E * (R * √R)) := by gcongr

/-- The weights `(1 + |j|)^{-3}`. -/
def wt (j : ℤ) : ℝ := ((1 + |(j : ℝ)|) ^ 3)⁻¹

theorem sum_wt : ∑' j : ℤ, ENNReal.ofReal (wt j) * ENNReal.ofReal ((|(j : ℝ)| + 3) * √(|(j : ℝ)| + 3)) ≠ ∞ := by
  have h1 : Summable fun n : ℕ => 6 * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow (p := -(3 / 2)).2 (by norm_num))
    simpa using this
  have h2 : Summable fun j : ℤ => 6 * (|(j : ℝ)| + 1) ^ (-(3 / 2) : ℝ) :=
    Summable.of_nat_of_neg (by simpa using h1) (by simpa using h1)
  refine ne_top_of_le_ne_top h2.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_)
  rw [← ENNReal.ofReal_mul (by unfold wt; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha := abs_nonneg (j : ℝ)
  set t := |(j : ℝ)| + 1
  have ht : 1 ≤ t := by simp only [t]; linarith
  have ht0 : 0 < t := by linarith
  have h3 : √(|(j : ℝ)| + 3) ≤ 2 * √t := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by simp only [t]; linarith)
  have h4 : |(j : ℝ)| + 3 ≤ 3 * t := by simp only [t]; linarith
  have h5 : t ^ (-(3 / 2) : ℝ) = (t ^ 3)⁻¹ * (t * √t) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht0.le (by norm_num), ← Real.rpow_natCast, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    norm_num
  rw [h5, wt, add_comm (1 : ℝ)]
  calc (t ^ 3)⁻¹ * ((|(j : ℝ)| + 3) * √(|(j : ℝ)| + 3)) ≤ (t ^ 3)⁻¹ * ((3 * t) * (2 * √t)) := by gcongr
    _ = _ := by ring

/-- **A Gaussian field with a rough kernel has good modes.** -/
theorem ae_modeGood_gauss (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) : ∀ᵐ ω ∂P, ModeGood (H ω) := by
  obtain ⟨Z, hZ, h⟩ := lintegral_pre hK hH
  let L : ℕ → ℤ → Fld quantumStrip → ℝ≥0∞ := fun n j h => liminf (fun k => bandSup (pre n k k h) j) atTop
  have hb : ∀ n j k, Measurable fun h : Fld quantumStrip => bandSup (pre n k k h) j := fun n j k =>
    measurable_bandSup (continuous_pre n k k) (fun x => S03F1.measurable_eval _) j
  have hLm : ∀ n j, Measurable (L n j) := fun n j => Measurable.liminf fun k => hb n j k
  have hLa : ∀ n j, AEMeasurable (fun ω => L n j (H ω)) P := fun n j => (hLm n j).comp_aemeasurable hH.meas
  have hL : ∀ n j, ∫⁻ ω, L n j (H ω) ∂P ≤ Z * ENNReal.ofReal ((|(j : ℝ)| + 3) * √(|(j : ℝ)| + 3)) := fun n j => by
    refine (lintegral_liminf_le' fun k => (hb n j k).comp_aemeasurable hH.meas).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb' => by
      obtain ⟨k, hk⟩ := hb'.exists
      exact hk.trans (h n k j)
  have hLe : ∀ g : Fld quantumStrip, (∀ n j, Tame g n j) → ∀ n j, bandSup (mode n g) j ≤ L n j g := fun g hg n j =>
    iSup₂_le fun x hx => by
      have h1 := (continuous_enorm.tendsto _).comp (tame_tendsto_mode (hg n) x)
      rw [← h1.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun k =>
        le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖pre n k k g x‖ₑ) x hx)
  let T : ℤ → Fld quantumStrip → ℝ≥0∞ := fun j h =>
    L 0 j h + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * L (n + 1) j h
  have hTm : ∀ j, Measurable (T j) := fun j => (hLm 0 j).add (Measurable.tsum fun n => (hLm (n + 1) j).const_mul _)
  have hTa : ∀ j, AEMeasurable (fun ω => T j (H ω)) P := fun j => (hTm j).comp_aemeasurable hH.meas
  set Y : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹
  have hY : Y ≠ ∞ := by
    refine Summable.tsum_ofReal_ne_top ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv (p := 2) |>.2 one_lt_two)
    simpa using this
  have hT : ∀ j, ∫⁻ ω, T j (H ω) ∂P ≤ (1 + Y) * Z * ENNReal.ofReal ((|(j : ℝ)| + 3) * √(|(j : ℝ)| + 3)) := fun j => by
    show ∫⁻ ω, (L 0 j (H ω) + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * L (n + 1) j (H ω)) ∂P ≤ _
    rw [lintegral_add_left' (hLa 0 j),
      lintegral_tsum fun n => (hLa (n + 1) j).const_mul _, mul_assoc, add_mul, one_mul,
      ← ENNReal.tsum_mul_right]
    refine add_le_add (hL 0 j) (ENNReal.tsum_le_tsum fun n => ?_)
    rw [lintegral_const_mul'' _ (hLa (n + 1) j)]
    exact mul_le_mul_right (hL (n + 1) j) _
  have hS : ∫⁻ ω, ∑' j : ℤ, ENNReal.ofReal (wt j) * T j (H ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun j => (hTa j).const_mul _]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hY⟩) hZ) sum_wt) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [lintegral_const_mul'' _ (hTa j), mul_left_comm]
    exact mul_le_mul_right (hT j) _
  filter_upwards [ae_tame hK hH,
    ae_lt_top' (AEMeasurable.tsum fun j => (hTa j).const_mul _) hS] with ω h1 h2
  refine ⟨h1, ?_⟩
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h2.ne
  refine ⟨N, fun j => ?_⟩
  have h3 : bandSize (H ω) j ≤ T j (H ω) :=
    add_le_add (hLe _ h1 0 j) (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hLe _ h1 (n + 1) j) _)
  have h4 : ENNReal.ofReal (wt j) * T j (H ω) ≤ N :=
    (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (wt j) * T j (H ω)) j).trans hN.le
  have h5 : ENNReal.ofReal (wt j) = ((1 + (j.natAbs : ℝ≥0∞)) ^ 3)⁻¹ := by
    have h6 : (1 + (j.natAbs : ℝ≥0∞)) ^ 3 = ENNReal.ofReal ((1 + |(j : ℝ)|) ^ 3) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
      congr 2
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
    rw [h6, wt, ENNReal.ofReal_inv_of_pos (by positivity)]
  refine h3.trans ?_
  have hne : (1 + (j.natAbs : ℝ≥0∞)) ^ 3 ≠ 0 := by positivity
  have hnt : (1 + (j.natAbs : ℝ≥0∞)) ^ 3 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top _⟩)
  rw [h5, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff hne hnt] at h4
  exact h4

end

end MoT.S06O2
