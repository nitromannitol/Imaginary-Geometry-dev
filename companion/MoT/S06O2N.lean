import MoT.S06O2W
import MoT.S03F1A
import MoT.S06O2B

/-!
# O2, part N: deterministic functions on the strip have modes
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O2

/-- The point `t + i y`. -/
def pt2 (t y : ℝ) : ℂ := ⟨t, y⟩

theorem continuous_pt2 : Continuous fun p : ℝ × ℝ => pt2 p.1 p.2 := Complex.equivRealProdCLM.symm.continuous

theorem integral_complex (F : ℂ → ℝ) : ∫ z, F z = ∫ p : ℝ × ℝ, F (pt2 p.1 p.2) :=
  ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding F).symm

/-- A function on the strip with an integrable singularity at the edges and cubic growth. -/
structure MeanOK (m : ℂ → ℝ) (C : ℝ) : Prop where
  cont : ContinuousOn m (points quantumStrip)
  pos : 0 ≤ C
  bdd : ∀ t, ∀ y ∈ Ioo 0 π, |m (pt2 t y)| ≤ C * (1 + |t|) ^ 3 * dep y ^ (-(1 / 4) : ℝ)

theorem pt2_mem {t y : ℝ} (hy : y ∈ Ioo 0 π) : pt2 t y ∈ points quantumStrip := mem_strip.2 hy

section
variable {m : ℂ → ℝ} {C : ℝ}

theorem MeanOK.aesm (hm : MeanOK m C) (t : ℝ) :
    AEStronglyMeasurable (fun y => m (pt2 t y)) (volume.restrict (Ioo 0 π)) :=
  (hm.cont.comp (continuous_pt2.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun _ hy => pt2_mem hy).aestronglyMeasurable measurableSet_Ioo

/-- `J = ∫ δ^{-1/4}`. -/
def J : ℝ := ∫ y in Ioo 0 π, dep y ^ (-(1 / 4) : ℝ)

theorem J_nonneg : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun _ hy => Real.rpow_nonneg (dep_pos hy).le _

theorem int_dep : IntegrableOn (fun y => dep y ^ (-(1 / 4) : ℝ)) (Ioo 0 π) := integrableOn_dep (by norm_num)

theorem MeanOK.int (hm : MeanOK m C) (t : ℝ) : IntegrableOn (fun y => m (pt2 t y)) (Ioo 0 π) :=
  Integrable.mono' (int_dep.const_mul (C * (1 + |t|) ^ 3)) (hm.aesm t)
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => hm.bdd t y hy)

theorem MeanOK.int_mul (hm : MeanOK m C) (t : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (hq1 : ∀ y, |q y| ≤ 1) :
    IntegrableOn (fun y => q y * m (pt2 t y)) (Ioo 0 π) :=
  (hm.int t).bdd_mul hq.aestronglyMeasurable (ae_of_all _ hq1)

/-- The vertical integral against `q`. -/
def vert (m : ℂ → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in Ioo 0 π, q y * m (pt2 t y)

/-- The horizontal modulus. -/
def modG (m : ℂ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ y in Ioo 0 π, |m (pt2 p.1 y) - m (pt2 p.2 y)|

theorem MeanOK.continuous_modG (hm : MeanOK m C) : Continuous (modG m) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  set T := max |p₀.1| |p₀.2| + 1
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.1| ≤ T ∧ |p.2| ≤ T := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.1| < T :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simp only [Function.comp, T]; linarith [le_max_left |p₀.1| |p₀.2|])
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.2| < T :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (by simp only [Function.comp, T]; linarith [le_max_right |p₀.1| |p₀.2|])
    filter_upwards [h1, h2] with p a b using ⟨a.le, b.le⟩
  have hb : ∀ t, |t| ≤ T → ∀ y ∈ Ioo 0 π, |m (pt2 t y)| ≤ C * (1 + T) ^ 3 * dep y ^ (-(1 / 4) : ℝ) := fun t ht y hy =>
    (hm.bdd t y hy).trans (by have := hm.pos; have := Real.rpow_nonneg (dep_pos hy).le (-(1 / 4)); gcongr)
  refine continuousAt_of_dominated (bound := fun y => 2 * (C * (1 + T) ^ 3 * dep y ^ (-(1 / 4) : ℝ))) ?_ ?_
    ((int_dep.const_mul _).const_mul 2) ?_
  · exact Eventually.of_forall fun p => ((hm.aesm p.1).sub (hm.aesm p.2)).norm
  · filter_upwards [hnear] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [hb _ hp.1 y hy, hb _ hp.2 y hy])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h1 : ∀ t, ContinuousAt m (pt2 t y) := fun t =>
      hm.cont.continuousAt (quantumStrip.isOpen.mem_nhds (pt2_mem hy))
    have h2 : ContinuousAt (fun p : ℝ × ℝ => m (pt2 p.1 y)) p₀ :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => pt2 p.1 y) (h1 _)
        (continuous_pt2.comp (continuous_fst.prodMk continuous_const)).continuousAt
    have h3 : ContinuousAt (fun p : ℝ × ℝ => m (pt2 p.2 y)) p₀ :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => pt2 p.2 y) (h1 _)
        (continuous_pt2.comp (continuous_snd.prodMk continuous_const)).continuousAt
    exact (h2.sub h3).abs

theorem modG_self (x : ℝ) : modG m (x, x) = 0 := by simp [modG]

theorem MeanOK.vert_sub_le (hm : MeanOK m C) {q : ℝ → ℝ} (hq : Continuous q) (hq1 : ∀ y, |q y| ≤ 1) (s t : ℝ) :
    |vert m q s - vert m q t| ≤ modG m (s, t) := by
  unfold vert modG
  rw [← integral_sub (hm.int_mul s hq hq1) (hm.int_mul t hq hq1), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hm.int s).sub (hm.int t)).abs (ae_of_all _ fun y => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hq1 y)

theorem MeanOK.continuous_vert (hm : MeanOK m C) {q : ℝ → ℝ} (hq : Continuous q) (hq1 : ∀ y, |q y| ≤ 1) :
    Continuous (vert m q) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s => modG m (s, t)) (𝓝 t) (𝓝 0) := by
    have := (hm.continuous_modG.comp (continuous_id.prodMk continuous_const : Continuous fun s : ℝ => (s, t))).tendsto t
    simp only [Function.comp_def, id, modG_self] at this
    exact this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => hm.vert_sub_le hq hq1 s t) h1

/-- A test against a vertical factor bounded by a weight. -/
theorem MeanOK.vert_le (hm : MeanOK m C) {q w : ℝ → ℝ} (hw : ∀ y ∈ Ioo 0 π, |q y| ≤ w y)
    (hwi : IntegrableOn (fun y => w y * dep y ^ (-(1 / 4) : ℝ)) (Ioo 0 π)) (t : ℝ) :
    |vert m q t| ≤ C * (1 + |t|) ^ 3 * ∫ y in Ioo 0 π, w y * dep y ^ (-(1 / 4) : ℝ) := by
  unfold vert
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hwi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul (hw y hy) (hm.bdd t y hy) (abs_nonneg _) ((abs_nonneg _).trans (hw y hy))

/-- The mass of `δ^{-1/4}` outside the cutoff. -/
def edgeMass (l : ℕ) : ℝ := ∫ y in Ioo 0 π, (1 - chi l y) * dep y ^ (-(1 / 4) : ℝ)

theorem int_edge (l : ℕ) : IntegrableOn (fun y => (1 - chi l y) * dep y ^ (-(1 / 4) : ℝ)) (Ioo 0 π) :=
  int_dep.bdd_mul (c := 1) (continuous_const.sub (chi_smooth l).continuous).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [chi_nonneg l y, chi_le_one l y])

theorem edgeMass_tendsto : Tendsto edgeMass atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 π))
    (F := fun l y => (1 - chi l y) * dep y ^ (-(1 / 4) : ℝ)) (f := fun _ => 0)
    (fun y => dep y ^ (-(1 / 4) : ℝ)) (fun l => (int_edge l).aestronglyMeasurable) int_dep ?_ ?_
  · rw [integral_zero] at h; exact h
  · refine fun l => (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
    have := Real.rpow_nonneg (dep_pos hy).le (-(1 / 4))
    rw [norm_mul, Real.norm_of_nonneg this, Real.norm_eq_abs, abs_of_nonneg (by linarith [chi_le_one l y])]
    exact mul_le_of_le_one_left this (by linarith [chi_nonneg l y])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (dep_pos hy) (by norm_num : (1 : ℝ) / 2 < 1)
    filter_upwards [eventually_ge_atTop N] with l hl
    have h1 : ((1 : ℝ) / 2) ^ l < dep y := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl).trans_lt hN
    have h2 : dep y ≤ min y (π - y) := min_le_right _ _
    rw [chi_one l (h1.le.trans (h2.trans (min_le_left _ _)))
      (by linarith [h2.trans (min_le_right _ _)]), sub_self, zero_mul]

theorem abs_cut_le (n l : ℕ) (y : ℝ) : |chi l y * wave n y| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (chi_nonneg l y)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one l y)).trans (abs_wave_le n y)

theorem cont_cut (n l : ℕ) : Continuous fun y => chi l y * wave n y := (ver_chi l n).smooth.continuous

theorem MeanOK.regular_prodTest (hm : MeanOK m C) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) :
    regular quantumStrip m (prodTest f q) = ∫ t, f t * vert m q t := by
  set φ := prodTest f q
  have hφ : ∀ z, φ z = f z.re * q z.im := prodTest_apply hf hq
  have h1 : Integrable fun z => m z * φ z := by
    have hc : ContinuousOn (fun z => m z * φ z) (tsupport (φ : ℂ → ℝ)) :=
      (hm.cont.mono φ.tsupport_subset).mul φ.continuous.continuousOn
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1
      (hc.integrableOn_compact φ.hasCompactSupport.isCompact)
    exact subset_tsupport _ (right_ne_zero_of_mul hz)
  have h2 : Integrable (fun p : ℝ × ℝ => m (pt2 p.1 p.2) * φ (pt2 p.1 p.2)) :=
    ((Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h1
  rw [Lib.N25_2.regular_apply (hm.cont.locallyIntegrableOn quantumStrip.isOpen.measurableSet), integral_complex]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at h2 ⊢
  rw [integral_prod _ h2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ∫ y, m (pt2 t y) * φ (pt2 t y) = f t * vert m q t
  unfold vert
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show m (pt2 t y) * φ (pt2 t y) = _
  by_cases hy : y ∈ Ioo 0 π
  · rw [indicator_of_mem hy, hφ]; show _ * (f t * q y) = _; ring
  · rw [indicator_of_notMem hy, S03F1.test_off φ (z := pt2 t y) fun h => hy (mem_strip.1 h), mul_zero]

theorem MeanOK.pre_eq_avg (hm : MeanOK m C) (n k l : ℕ) (x : ℝ) :
    pre n k l (regular quantumStrip m) x = ∫ s, rho k s * vert m (fun y => chi l y * wave n y) (x - s) := by
  rw [pre_eq, hm.regular_prodTest ((fam_rho k).hor x) (ver_chi l n),
    ← integral_sub_left_eq_self (fun t => rho k (x - t) * vert m (fun y => chi l y * wave n y) t) volume x]
  simp only [sub_sub_cancel]

theorem MeanOK.modG_small (hm : MeanOK m C) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ x : ℝ, |x| ≤ M → ∀ s, 0 < s → s < (1 / 2) ^ k → modG m (x - s, x) ≤ ε := by
  have hc : Continuous fun p : ℝ × ℝ => modG m (p.1 - p.2, p.1) :=
    hm.continuous_modG.comp ((continuous_fst.sub continuous_snd).prodMk continuous_fst)
  have hu := (isCompact_Icc (a := -M) (b := M)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun k hk x hx s hs hs' => ?_⟩
  have h1 : s < δ := (hs'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)).trans hN
  have h2 : s ≤ 1 := hs'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have h3 := hd (x, s) ⟨abs_le.1 hx, hs.le, h2⟩ (x, 0) ⟨abs_le.1 hx, le_rfl, zero_le_one⟩
    (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs]; exact max_lt hδ h1)
  simp only [sub_zero, modG_self, Real.dist_eq] at h3
  exact (le_abs_self _).trans h3.le

/-- **Deterministic functions are good.** -/
theorem MeanOK.modeGood (hm : MeanOK m C) : ModeGood (regular quantumStrip m) := by
  have hC := hm.pos
  have htame : ∀ n j, Tame (regular quantumStrip m) n j := fun n j i => by
    set ε : ℝ := 1 / ((i : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set M : ℝ := |(j : ℝ)| + 1
    have hM : ∀ x ∈ Icc (j : ℝ) (j + 1), |x| ≤ M := fun x hx => by
      rw [abs_le]; constructor <;> simp only [M] <;> linarith [hx.1, hx.2, neg_abs_le (j : ℝ), le_abs_self (j : ℝ)]
    set D : ℝ := C * (2 + M) ^ 3
    have hD : 0 ≤ D := by positivity
    obtain ⟨N₁, h1⟩ := hm.modG_small M (half_pos hε)
    obtain ⟨N₂, h2⟩ := Metric.tendsto_atTop.1 edgeMass_tendsto (ε / (2 * (D + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun k hk k' hk' l x hx => ?_, fun l hl l' hl' k x hx => ?_⟩
    · have h3 : ∀ k ≥ N₁, |pre n k l (regular quantumStrip m) x - vert m (fun y => chi l y * wave n y) x| ≤ ε / 2 :=
        fun k hk => by
          rw [hm.pre_eq_avg]
          refine rho_avg ((hm.continuous_vert (cont_cut n l) (abs_cut_le n l)).comp (continuous_const.sub continuous_id))
            fun s hs hs' => ?_
          exact (hm.vert_sub_le (cont_cut n l) (abs_cut_le n l) _ _).trans (h1 k hk x (hM x hx) s hs hs')
      have h4 := h3 k (le_of_max_le_left hk)
      have h5 := h3 k' (le_of_max_le_left hk')
      rw [abs_sub_comm] at h5
      exact (abs_sub_le _ _ _).trans ((add_le_add h4 h5).trans (add_halves ε).le)
    · have hE : ∀ l, l ≥ N₂ → edgeMass l ≤ ε / (2 * (D + 1)) := fun l hl => by
        have := h2 l hl
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      set v := fun l => vert m fun y => chi l y * wave n y
      have hv : ∀ l, Continuous (v l) := fun l => hm.continuous_vert (cont_cut n l) (abs_cut_le n l)
      have h3 : pre n k l (regular quantumStrip m) x - pre n k l' (regular quantumStrip m) x =
          (∫ s, rho k s * (v l (x - s) - v l' (x - s))) - 0 := by
        rw [hm.pre_eq_avg, hm.pre_eq_avg, sub_zero]
        simp_rw [mul_sub]
        have hi : ∀ l, Integrable fun s => rho k s * v l (x - s) := fun l =>
          ((rho_smooth k).continuous.mul ((hv l).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            (rho_cpt k).mul_right
        exact (integral_sub (hi l) (hi l')).symm
      rw [h3]
      refine rho_avg (((hv l).comp (continuous_const.sub continuous_id)).sub
        ((hv l').comp (continuous_const.sub continuous_id))) fun s hs hs' => ?_
      have hs1 : s ≤ 1 := hs'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hxs : |x - s| ≤ M + 1 := (abs_sub _ _).trans (add_le_add (hM x hx) (by rwa [abs_of_pos hs]))
      have h4 : v l (x - s) - v l' (x - s) = vert m (fun y => chi l y * wave n y - chi l' y * wave n y) (x - s) := by
        simp only [v, vert, sub_mul]
        exact (integral_sub (hm.int_mul _ (cont_cut n l) (abs_cut_le n l)) (hm.int_mul _ (cont_cut n l') (abs_cut_le n l'))).symm
      have h5 := hm.vert_le (q := fun y => chi l y * wave n y - chi l' y * wave n y)
        (w := fun y => (1 - chi l y) + (1 - chi l' y)) (fun y _ => by
          rw [← sub_mul, abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le n y)).trans ?_
          rw [abs_le]; constructor <;> linarith [chi_nonneg l y, chi_le_one l y, chi_nonneg l' y, chi_le_one l' y])
        (by simp_rw [add_mul]; exact (int_edge l).add (int_edge l')) (x - s)
      have h6 : ∫ y in Ioo 0 π, ((1 - chi l y) + (1 - chi l' y)) * dep y ^ (-(1 / 4) : ℝ) = edgeMass l + edgeMass l' := by
        simp_rw [add_mul]; exact integral_add (int_edge l) (int_edge l')
      show |v l (x - s) - v l' (x - s) - 0| ≤ ε
      rw [sub_zero, h4]
      refine h5.trans ?_
      rw [h6]
      have h7 := hE l (le_of_max_le_right hl)
      have h8 := hE l' (le_of_max_le_right hl')
      have h9 : C * (1 + |x - s|) ^ 3 ≤ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) hC
      have h10 : 0 ≤ C * (1 + |x - s|) ^ 3 := by positivity
      have h11 : 0 ≤ ε / (2 * (D + 1)) := by positivity
      calc C * (1 + |x - s|) ^ 3 * (edgeMass l + edgeMass l')
          ≤ C * (1 + |x - s|) ^ 3 * (ε / (2 * (D + 1)) + ε / (2 * (D + 1))) := by gcongr
        _ ≤ D * (ε / (2 * (D + 1)) + ε / (2 * (D + 1))) := by gcongr
        _ = ε * (D / (D + 1)) := by field_simp; ring
        _ ≤ ε * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
        _ = ε := mul_one _
  refine ⟨htame, ?_⟩
  have hmode : ∀ n x, |mode n (regular quantumStrip m) x| ≤ C * J * (2 + |x|) ^ 3 := fun n x => by
    refine le_of_tendsto (tame_tendsto_mode (htame n) x).abs (Eventually.of_forall fun k => ?_)
    rw [hm.pre_eq_avg, ← sub_zero (∫ _, _)]
    refine rho_avg ((hm.continuous_vert (cont_cut n k) (abs_cut_le n k)).comp (continuous_const.sub continuous_id))
      fun s hs hs' => ?_
    have hs1 : s ≤ 1 := hs'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hxs : |x - s| ≤ |x| + 1 := (abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_pos hs]))
    rw [sub_zero]
    refine (hm.vert_le (w := fun _ => 1) (fun y _ => abs_cut_le n k y) (by simpa using int_dep) (x - s)).trans ?_
    simp only [one_mul]
    show C * _ * J ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (mul_nonneg hC J_nonneg)
  set L : ℝ := 27 * (C * J)
  have hL : 0 ≤ L := by have := J_nonneg; positivity
  have hband : ∀ n (j : ℤ), bandSup (mode n (regular quantumStrip m)) j ≤ ENNReal.ofReal L * (1 + (j.natAbs : ℝ≥0∞)) ^ 3 :=
    fun n j => iSup₂_le fun x hx => by
      have h0 : (j.natAbs : ℝ) = |(j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h1 : |x| ≤ |(j : ℝ)| + 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (j : ℝ), le_abs_self (j : ℝ)]
      have h2 : (1 + (j.natAbs : ℝ≥0∞)) ^ 3 = ENNReal.ofReal ((1 + |(j : ℝ)|) ^ 3) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one, ← h0,
          ENNReal.ofReal_natCast]
      rw [h2, ← ENNReal.ofReal_mul hL, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((hmode n x).trans ?_)
      have h3 : 2 + |x| ≤ 3 * (1 + |(j : ℝ)|) := by linarith [abs_nonneg (j : ℝ)]
      have h4 : 0 ≤ C * J := mul_nonneg hC J_nonneg
      calc C * J * (2 + |x|) ^ 3 ≤ C * J * (3 * (1 + |(j : ℝ)|)) ^ 3 := by gcongr
        _ = L * (1 + |(j : ℝ)|) ^ 3 := by simp only [L]; ring
  have hsum : ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ ≠ ⊤ := by
    have h1 : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv (p := 2).2 one_lt_two)
      simpa using this
    exact h1.tsum_ofReal_ne_top
  obtain ⟨Z, hZ⟩ := ENNReal.exists_nat_gt (r := ENNReal.ofReal L * (1 + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hsum⟩))
  refine ⟨Z, fun j => ?_⟩
  set B : ℝ≥0∞ := (1 + (j.natAbs : ℝ≥0∞)) ^ 3
  calc bandSize (regular quantumStrip m) j
      ≤ ENNReal.ofReal L * B + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * (ENNReal.ofReal L * B) := by
        unfold bandSize
        exact add_le_add (hband 0 j) (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hband (n + 1) j) _)
    _ = ENNReal.ofReal L * (1 + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹) * B := by
        rw [ENNReal.tsum_mul_right]; ring
    _ ≤ Z * B := mul_le_mul_left hZ.le _

end

end MoT.S06O2
