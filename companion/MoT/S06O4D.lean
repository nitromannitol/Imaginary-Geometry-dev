import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S06O2S

/-!
# 6.O4, part D: pairings with tests which contract to the cut from the left
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open S06O2

/-- The average over a short interval to the left of zero. -/
def hat (k : ℕ) (t : ℝ) : ℝ := rho k (0 - t)

theorem hat_hor (k : ℕ) : Hor (hat k) := (fam_rho k).hor 0

theorem hat_supp {k : ℕ} {t : ℝ} (h : hat k t ≠ 0) : t < 0 ∧ |t| ≤ 1 := by
  have h1 := rho_supp_le k h
  constructor
  · linarith [h1.1]
  · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

theorem prodTest_scale {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) {B : ℝ} (hB : B ≠ 0) (z : ℂ) :
    prodTest f q z = B * prodTest f (fun y => B⁻¹ * q y) z := by
  have hq' : Ver fun y => B⁻¹ * q y := by
    obtain ⟨a, ha, h⟩ := hq.edge
    exact ⟨contDiff_const.mul hq.smooth, a, ha, fun y hy => by rw [h y hy, mul_zero]⟩
  rw [prodTest_apply hf hq, prodTest_apply hf hq']
  field_simp

theorem ver_scale {q : ℝ → ℝ} (hq : Ver q) (c : ℝ) : Ver fun y => c * q y := by
  obtain ⟨a, ha, h⟩ := hq.edge
  exact ⟨contDiff_const.mul hq.smooth, a, ha, fun y hy => by rw [h y hy, mul_zero]⟩

/-! ## One variable -/

section
variable {ι : Type} {F : Filter ι} [F.IsCountablyGenerated] {κ : ι → ℕ} {q : ι → ℝ → ℝ} {s : ℝ → ℝ}

theorem lim_one_aux {m : ℂ → ℝ} {C : ℝ} (hm : MeanOK m C) (hκ : Tendsto κ F atTop) (hq : ∀ j, Ver (q j))
    (hb : ∀ᶠ j in F, ∀ y, |q j y| ≤ 1) (hl : ∀ y ∈ Ioo 0 π, Tendsto (fun j => q j y) F (𝓝 (s y))) :
    Tendsto (fun j => ∫ z, m z * prodTest (hat (κ j)) (q j) z) F (𝓝 (∫ y in Ioo 0 π, m (pt2 0 y) * s y)) := by
  have h1 : Tendsto (fun j => vert m (q j) 0) F (𝓝 (∫ y in Ioo 0 π, m (pt2 0 y) * s y)) := by
    unfold vert
    refine tendsto_integral_filter_of_dominated_convergence (fun y => C * (1 + |(0 : ℝ)|) ^ 3 * dep y ^ (-(1 / 4) : ℝ))
      (Eventually.of_forall fun j => ((hq j).smooth.continuous.aestronglyMeasurable).mul (hm.aesm 0)) ?_
      (int_dep.const_mul _) ?_
    · filter_upwards [hb] with j hj
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hj y)).trans (hm.bdd 0 y hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [mul_comm (m _)]; exact (hl y hy).mul_const _
  refine tendsto_of_tendsto_of_dist h1 ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hm.modG_small 0 (half_pos hε)
  filter_upwards [hb, hκ.eventually_ge_atTop N] with j hj hk
  have h2 : ∫ z, m z * prodTest (hat (κ j)) (q j) z = ∫ x, rho (κ j) x * vert m (q j) (0 - x) := by
    rw [← regular_eval hm.cont, hm.regular_prodTest (hat_hor _) (hq j),
      ← integral_sub_left_eq_self (fun t => hat (κ j) t * vert m (q j) t) volume 0]
    simp only [hat, sub_sub_cancel]
  have h3 := rho_avg (k := κ j) (f := fun x => vert m (q j) (0 - x)) (c := vert m (q j) 0) (ε := ε / 2)
    ((hm.continuous_vert (hq j).smooth.continuous hj).comp (continuous_const.sub continuous_id)) fun x hx hx' =>
      (hm.vert_sub_le (hq j).smooth.continuous hj _ _).trans (hN _ hk 0 (by simp) x hx hx')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, h2]
  linarith

/-- **Limit of one pairing.** -/
theorem lim_one {m : ℂ → ℝ} {C B : ℝ} (hm : MeanOK m C) (hκ : Tendsto κ F atTop) (hq : ∀ j, Ver (q j)) (hB : 0 < B)
    (hb : ∀ᶠ j in F, ∀ y, |q j y| ≤ B) (hl : ∀ y ∈ Ioo 0 π, Tendsto (fun j => q j y) F (𝓝 (s y))) :
    Tendsto (fun j => ∫ z, m z * prodTest (hat (κ j)) (q j) z) F (𝓝 (∫ y in Ioo 0 π, m (pt2 0 y) * s y)) := by
  have h := (lim_one_aux (s := fun y => B⁻¹ * s y) hm hκ (fun j => ver_scale (hq j) B⁻¹)
    (hb.mono fun j hj y => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB, mul_one]; exact hj y)
    fun y hy => (hl y hy).const_mul _).const_mul B
  have e : B * ∫ y in Ioo 0 π, m (pt2 0 y) * (B⁻¹ * s y) = ∫ y in Ioo 0 π, m (pt2 0 y) * s y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; field_simp)
  rw [e] at h
  refine h.congr fun j => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [prodTest_scale (hat_hor _) (hq j) hB.ne']; ring

/-! ## Two variables -/

theorem avg_close {k : ℕ} {G : ℝ → ℝ} {B' c ε : ℝ} (hG : Measurable G) (hB' : ∀ t, |t| ≤ 1 → |G t| ≤ B')
    (h : ∀ r, 0 < r ∧ r < 1 → |G (0 - (2 ^ k)⁻¹ * r) - c| ≤ ε) : |(∫ t, hat k t * G t) - c| ≤ ε := by
  unfold hat
  rw [rho_change]
  have h1 := bump_int hG hB' (a := k) (x := 0) (R := 1) (by simp)
  have h2 : ∫ r, bump.normed volume r * c = c := by rw [integral_mul_const, bump.integral_normed, one_mul]
  have h3 : (∫ r, bump.normed volume r * G (0 - (2 ^ k)⁻¹ * r)) - c =
      ∫ r, bump.normed volume r * (G (0 - (2 ^ k)⁻¹ * r) - c) := by
    simp only [mul_sub]
    rw [integral_sub h1 (bump.integrable_normed.mul_const c), h2]
  rw [h3]
  exact bump_avg_le h

variable {K : ℂ → ℂ → ℝ} {C θ : ℝ}

theorem meas_inner (hK : Rough K C θ) {f : ℝ → ℝ} (hf : Measurable f) (p : ℝ × ℝ) :
    Measurable fun t => ∫ t', f t' * K (pt2 t p.1) (pt2 t' p.2) := by
  have : Measurable (Function.uncurry fun t t' : ℝ => f t' * K (pt2 t p.1) (pt2 t' p.2)) :=
    (hf.comp measurable_snd).mul (hK.meas2 p)
  exact (this.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem meas_inner2 (hK : Rough K C θ) {f : ℝ → ℝ} (hf : Measurable f) : Measurable (inner2 K f) := by
  have hc : Measurable fun x : ((ℝ × ℝ) × ℝ) × ℝ => K (pt2 x.1.2 x.1.1.1) (pt2 x.2 x.1.1.2) :=
    hK.meas.comp ((continuous_pt2.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))).prodMk
      (continuous_pt2.measurable.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))))
  have h1 : Measurable (Function.uncurry fun (x : (ℝ × ℝ) × ℝ) (t' : ℝ) => f t' * K (pt2 x.2 x.1.1) (pt2 t' x.1.2)) :=
    (hf.comp measurable_snd).mul hc
  have h2 := (h1.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have h3 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) => f t * ∫ t', f t' * K (pt2 t p.1) (pt2 t' p.2)) :=
    (hf.comp measurable_snd).mul h2
  exact (h3.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem inner_lim (hK : Rough K C θ) {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2)
    (hc : ContinuousAt (fun r : ℂ × ℂ => K r.1 r.2) (pt2 0 p.1, pt2 0 p.2)) :
    Tendsto (fun k => inner2 K (hat k) p) atTop (𝓝 (K (pt2 0 p.1) (pt2 0 p.2))) := by
  have hc' : ContinuousAt (fun r : ℝ × ℝ => K (pt2 r.1 p.1) (pt2 r.2 p.2)) (0, 0) := by
    have h1 : Continuous fun r : ℝ × ℝ => (pt2 r.1 p.1, pt2 r.2 p.2) :=
      (continuous_pt2.comp (continuous_fst.prodMk continuous_const)).prodMk
        (continuous_pt2.comp (continuous_snd.prodMk continuous_const))
    exact Tendsto.comp (f := fun r : ℝ × ℝ => (pt2 r.1 p.1, pt2 r.2 p.2)) hc.tendsto (h1.tendsto (0, 0))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc' (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun k hk => ?_⟩
  have hs : ∀ r : ℝ, 0 < r ∧ r < 1 → |0 - ((2 : ℝ) ^ k)⁻¹ * r| < δ := fun r hr => by
    have h1 : ((2 : ℝ) ^ k)⁻¹ = (1 / 2) ^ k := by rw [one_div, inv_pow]
    have h2 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rw [h1, zero_sub, abs_neg, abs_of_pos (mul_pos h2 hr.1)]
    exact ((mul_lt_of_lt_one_right h2 hr.2).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)).trans hN
  have hm := (hat_hor k).smooth.continuous.measurable
  have hb : ∀ t t', |t| ≤ 1 → |t'| ≤ 1 → |K (pt2 t p.1) (pt2 t' p.2)| ≤ C * 1 * uu p.1 p.2 ^ (-(1 / 8) : ℝ) :=
    fun t t' h h' => hK.size 1 le_rfl t t' h h' p hp hne
  have h1 : |inner2 K (hat k) p - K (pt2 0 p.1) (pt2 0 p.2)| ≤ ε / 2 := by
    refine avg_close (G := fun t => ∫ t', hat k t' * K (pt2 t p.1) (pt2 t' p.2)) (meas_inner hK hm p)
      (fun t ht => avg_le (R := 1) (by simp) fun t' ht' => hb t t' ht ht') fun r hr => ?_
    refine avg_close (G := fun t' => K (pt2 (0 - (2 ^ k)⁻¹ * r) p.1) (pt2 t' p.2))
      ((hK.meas2 p).comp (measurable_const.prodMk measurable_id)) (fun t' ht' => hb _ t' (pt_mem (by simp) hr) ht')
      fun r' hr' => ?_
    have h2 := hd (x := (0 - (2 ^ k)⁻¹ * r, 0 - (2 ^ k)⁻¹ * r')) (by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · simpa [Real.dist_eq] using hs r hr
      · simpa [Real.dist_eq] using hs r' hr')
    rw [Real.dist_eq] at h2
    exact h2.le
  rw [Real.dist_eq]; linarith

theorem lim_two_aux (hK : Rough K C θ) (hκ : Tendsto κ F atTop) (hq : ∀ j, Ver (q j))
    (hb : ∀ᶠ j in F, ∀ y, |q j y| ≤ 1) (hl : ∀ y ∈ Ioo 0 π, Tendsto (fun j => q j y) F (𝓝 (s y)))
    (hc : ∀ p ∈ Sq, p.1 ≠ p.2 → ContinuousAt (fun r : ℂ × ℂ => K r.1 r.2) (pt2 0 p.1, pt2 0 p.2)) :
    Tendsto (fun j => S03F1.pair K (prodTest (hat (κ j)) (q j)) (prodTest (hat (κ j)) (q j))) F
      (𝓝 (∫ p in Sq, s p.1 * s p.2 * K (pt2 0 p.1) (pt2 0 p.2))) := by
  have h1 : Tendsto (fun j => ∫ p in Sq, q j p.1 * q j p.2 * inner2 K (hat (κ j)) p) F
      (𝓝 (∫ p in Sq, s p.1 * s p.2 * K (pt2 0 p.1) (pt2 0 p.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => C * 1 * uu p.1 p.2 ^ (-(1 / 4) : ℝ))
      (Eventually.of_forall fun j => ?_) ?_ (integrableOn_uu.const_mul _) ?_
    · have := (hq j).smooth.continuous.measurable
      exact (((this.comp measurable_fst).mul (this.comp measurable_snd)).mul
        (meas_inner2 hK (hat_hor _).smooth.continuous.measurable)).aestronglyMeasurable
    · filter_upwards [hb] with j hj
      filter_upwards [ae_restrict_mem measurableSet_Sq, ae_restrict_of_ae ae_offdiag] with p hp hne
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 := hK.inner_avg (κ j) (x := 0) (R := 1) le_rfl (by simp) hp hne
      have h3 : |q j p.1| * |q j p.2| ≤ 1 := by nlinarith [hj p.1, hj p.2, abs_nonneg (q j p.1), abs_nonneg (q j p.2)]
      refine (mul_le_of_le_one_left (abs_nonneg _) h3).trans (h2.trans ?_)
      have hC := hK.one_le
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact Real.rpow_le_rpow_of_exponent_ge (uu_pos hp.1 hp.2 hne) (uu_le_one hp) (by norm_num)
    · filter_upwards [ae_restrict_mem measurableSet_Sq, ae_restrict_of_ae ae_offdiag] with p hp hne
      exact ((hl _ hp.1).mul (hl _ hp.2)).mul ((inner_lim hK hp hne (hc p hp hne)).comp hκ)
  refine h1.congr' ?_
  filter_upwards [hb] with j hj
  exact (hK.pair_eq (hat_hor _) (hq j) ⟨hj, fun y _ _ => dep_le_one y⟩ le_rfl fun t ht => (hat_supp ht).2).symm

/-- **Limit of a double pairing.** -/
theorem lim_two {B : ℝ} (hK : Rough K C θ) (hκ : Tendsto κ F atTop) (hq : ∀ j, Ver (q j)) (hB : 0 < B)
    (hb : ∀ᶠ j in F, ∀ y, |q j y| ≤ B) (hl : ∀ y ∈ Ioo 0 π, Tendsto (fun j => q j y) F (𝓝 (s y)))
    (hc : ∀ p ∈ Sq, p.1 ≠ p.2 → ContinuousAt (fun r : ℂ × ℂ => K r.1 r.2) (pt2 0 p.1, pt2 0 p.2)) :
    Tendsto (fun j => S03F1.pair K (prodTest (hat (κ j)) (q j)) (prodTest (hat (κ j)) (q j))) F
      (𝓝 (∫ p in Sq, s p.1 * s p.2 * K (pt2 0 p.1) (pt2 0 p.2))) := by
  have h := (lim_two_aux (s := fun y => B⁻¹ * s y) hK hκ (fun j => ver_scale (hq j) B⁻¹)
    (hb.mono fun j hj y => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB, mul_one]; exact hj y)
    (fun y hy => (hl y hy).const_mul _) hc).const_mul (B * B)
  have e : B * B * ∫ p in Sq, B⁻¹ * s p.1 * (B⁻¹ * s p.2) * K (pt2 0 p.1) (pt2 0 p.2) =
      ∫ p in Sq, s p.1 * s p.2 * K (pt2 0 p.1) (pt2 0 p.2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; field_simp)
  rw [e] at h
  refine h.congr fun j => ?_
  unfold S03F1.pair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [prodTest_scale (hat_hor _) (hq j) hB.ne' z, prodTest_scale (hat_hor _) (hq j) hB.ne' w]; ring

end

end MoT.S06O4
