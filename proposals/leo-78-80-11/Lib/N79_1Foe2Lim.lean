import IGBlueprint.Lib.N79_1Foe2Eps

/-!
# Node 79.1, `EdgeStep`: the limit of the clamped solutions

`U x t`: the supremum over the clamps of the solution from `x`. It keeps the order of the starts and their distance decreases (`U_mono`, `U_contr`). By Fatou's lemma
the boundary field is integrable along `U x`, which is above the driver at almost every time, and `U x` grows at least as its integral (`fatou`). `U x` is
lower semicontinuous (`U_lsc`) and never below the driver (`U_ge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol

variable {w q : ℝ → ℝ} {T x x' z α s t : ℝ} {n m : ℕ}

/-- The clamps. -/
def e (α : ℝ) (n : ℕ) : ℝ := α / ((n : ℝ) + 1)

/-- The solution with the clamp `e α n`. -/
def Y (w : ℝ → ℝ) (T α : ℝ) (n : ℕ) (x : ℝ) : ℝ → ℝ := Classical.epsilon (Sol w (e α n) T x)

/-- The limit. -/
def U (w : ℝ → ℝ) (T α x t : ℝ) : ℝ := ⨆ n, Y w T α n x t

/-- The boundary field along the limit. -/
def G (w : ℝ → ℝ) (T α x r : ℝ) : ℝ := Real.cot ((U w T α x r - w r) / 2)

theorem e_pos (h : 0 < α) (n : ℕ) : 0 < e α n := div_pos h (by positivity)

theorem e_le (h : 0 < α) (n : ℕ) : e α n ≤ α := div_le_self h.le (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])

theorem e_anti (h : 0 < α) (hnm : n ≤ m) : e α m ≤ e α n :=
  div_le_div_of_nonneg_left h.le (by positivity) (by have : (n:ℝ) ≤ m := Nat.cast_le.2 hnm; linarith)

theorem e_lim (α : ℝ) : Tendsto (e α) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul α
  rw [mul_zero] at this
  exact this.congr fun n => by unfold e; ring

namespace Top

variable (h : Top w q z T α)

include h

theorem elt (n : ℕ) : e α n < π := (e_le h.pos n).trans_lt h.lt

theorem Y_sol (n : ℕ) (x : ℝ) : Sol w (e α n) T x (Y w T α n x) := Classical.epsilon_spec (exists_sol h.cw h.hT x (e_pos h.pos n) (h.elt n))

theorem Y_le (hx : x ≤ z) (ht : t ∈ Icc 0 T) (n : ℕ) : Y w T α n x t ≤ q t := h.le (e_pos h.pos n) (e_le h.pos n) (h.Y_sol n x) hx t ht

theorem Y_mono (hx : x ≤ z) (ht : t ∈ Icc 0 T) : Monotone fun n => Y w T α n x t := fun n m hnm =>
  sol_eps h (e_pos h.pos m) (e_anti h.pos hnm) (e_le h.pos n) (h.Y_sol n x) (h.Y_sol m x) hx t ht

theorem bdd (hx : x ≤ z) (ht : t ∈ Icc 0 T) : BddAbove (range fun n => Y w T α n x t) := ⟨q t, by rintro _ ⟨n, rfl⟩; exact h.Y_le hx ht n⟩

theorem Y_le_U (hx : x ≤ z) (ht : t ∈ Icc 0 T) (n : ℕ) : Y w T α n x t ≤ U w T α x t := le_ciSup (h.bdd hx ht) n

theorem lim (hx : x ≤ z) (ht : t ∈ Icc 0 T) : Tendsto (fun n => Y w T α n x t) atTop (𝓝 (U w T α x t)) := tendsto_atTop_ciSup (h.Y_mono hx ht) (h.bdd hx ht)

theorem U_le (hx : x ≤ z) (ht : t ∈ Icc 0 T) : U w T α x t ≤ q t := ciSup_le (h.Y_le hx ht)

theorem U_mono (hx : x ≤ x') (hx' : x' ≤ z) (ht : t ∈ Icc 0 T) : U w T α x t ≤ U w T α x' t :=
  le_of_tendsto_of_tendsto' (h.lim (hx.trans hx') ht) (h.lim hx' ht) fun n => sol_le h.cw h.hT (e_pos h.pos n) (h.elt n) (h.Y_sol n x) (h.Y_sol n x') hx t ht

theorem U_contr (hx : x ≤ x') (hx' : x' ≤ z) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    U w T α x' t - U w T α x t ≤ U w T α x' s - U w T α x s :=
  le_of_tendsto_of_tendsto' ((h.lim hx' ⟨hs.trans hst, ht⟩).sub (h.lim (hx.trans hx') ⟨hs.trans hst, ht⟩))
    ((h.lim hx' ⟨hs, hst.trans ht⟩).sub (h.lim (hx.trans hx') ⟨hs, hst.trans ht⟩))
    fun n => sol_contr h.cw (e_pos h.pos n) (h.elt n) (h.Y_sol n x) (h.Y_sol n x') hx hs hst ht

theorem U_zero (hx : x ≤ z) : U w T α x 0 = x :=
  tendsto_nhds_unique (h.lim hx ⟨le_rfl, h.hT⟩) (tendsto_const_nhds.congr fun n => ((h.Y_sol n x).zero h.hT).symm)

theorem U_dist (hx : x ≤ x') (hx' : x' ≤ z) (ht : t ∈ Icc 0 T) : U w T α x' t - U w T α x t ≤ x' - x := by
  have h1 := h.U_contr hx hx' le_rfl ht.1 ht.2
  rwa [h.U_zero hx', h.U_zero (hx.trans hx')] at h1

/-- The limit is lower semicontinuous. -/
theorem U_lsc (hx : x ≤ z) (ht : t ∈ Icc 0 T) {g : ℝ → ℝ} (hg : Continuous g) (hlt : g t < U w T α x t) :
    ∀ᶠ r in 𝓝 t, r ∈ Icc 0 T → g r < U w T α x r := by
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hlt
  filter_upwards [(isOpen_lt hg (h.Y_sol n x).cont).mem_nhds hn] with r hr hr'
  exact (show g r < Y w T α n x r from hr).trans_le (h.Y_le_U hx hr' n)

end Top

theorem cot_atTop : Tendsto (fun n => Real.cot (e α n / 2)) atTop atTop ∨ α ≤ 0 := by
  rcases le_or_gt α 0 with h | h
  · exact Or.inr h
  left
  have h1 : Tendsto (fun n => e α n / 2) atTop (𝓝 0) := by simpa using (e_lim α).div_const 2
  have h2 : Tendsto (fun n => Real.sin (e α n / 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp h1, ?_⟩
    filter_upwards [h1.eventually (gt_mem_nhds Real.pi_pos)] with n hn
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [e_pos h n]) hn
  have h3 : Tendsto (fun n => Real.cos (e α n / 2)) atTop (𝓝 1) := by simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp h1
  refine (h3.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h2)).congr fun n => ?_
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]; rfl

theorem measurable_cot' : Measurable Real.cot := by
  have : Real.cot = fun x => Real.cos x / Real.sin x := funext Real.cot_eq_cos_div_sin
  rw [this]; exact Real.measurable_cos.div Real.measurable_sin

namespace Top

variable (h : Top w q z T α)

include h

/-- Above the driver the fields converge. -/
theorem fld_lim (hx : x ≤ z) (ht : t ∈ Icc 0 T) (hlt : w t < U w T α x t) :
    Tendsto (fun n => fld w (e α n) t (Y w T α n x t)) atTop (𝓝 (G w T α x t)) := by
  have hb := h.band t ht
  have hq := h.U_le hx ht
  have h1 : U w T α x t - w t ∈ Ioo 0 (2 * π) := ⟨by linarith, by linarith [h.pos, hb.2]⟩
  have h2 : Tendsto (fun n => Real.cot ((Y w T α n x t - w t) / 2)) atTop (𝓝 (G w T α x t)) :=
    ((GapContraction.hasDerivAt_cot_half (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1]) (by linarith [h1.2])).ne').continuousAt.tendsto).comp ((h.lim hx ht).sub_const (w t))
  refine h2.congr' ?_
  have h3 : ∀ᶠ n in atTop, 0 < Y w T α n x t - w t - e α n :=
    (((h.lim hx ht).sub_const (w t)).sub (e_lim α)).eventually (lt_mem_nhds (by linarith))
  filter_upwards [h3] with n hn
  exact (fld_eq ⟨by linarith, by linarith [h.Y_le hx ht n, hb.2, e_le h.pos n]⟩).symm

/-- At or below the driver they tend to infinity. -/
theorem fld_top (hx : x ≤ z) (ht : t ∈ Icc 0 T) (hle : U w T α x t ≤ w t) : Tendsto (fun n => fld w (e α n) t (Y w T α n x t)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (cot_atTop.resolve_right (not_le.2 h.pos))
  have h1 := fld_anti (w := w) (e_pos h.pos n) (h.elt n) t ((h.Y_le_U hx ht n).trans hle)
  refine le_trans (le_of_eq ?_) h1
  unfold fld clampE
  rw [sub_self, min_eq_left (by linarith [h.elt n, Real.pi_pos]), max_eq_left (e_pos h.pos n).le]

theorem U_meas (hx : x ≤ z) (hs : 0 ≤ s) (ht : t ≤ T) : AEMeasurable (U w T α x) (volume.restrict (Ioc s t)) :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun n => ((h.Y_sol n x).cont.measurable.aemeasurable))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun _ hr => h.lim hx ⟨hs.trans hr.1.le, hr.2.trans ht⟩))

theorem fatou_aux {C : ℝ} (hC : ∀ ε, 0 < ε → ε ≤ α → ∀ r ∈ Icc 0 T, ∀ a ≤ q r, -C ≤ fld w ε r a) (hx : x ≤ z) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫⁻ r in Ioc s t, liminf (fun n => ENNReal.ofReal (fld w (e α n) r (Y w T α n x r) + C)) atTop ≤
      ENNReal.ofReal (U w T α x t - U w T α x s + C * (t - s)) := by
  have hc (n : ℕ) : Continuous fun r => fld w (e α n) r (Y w T α n x r) + C := (fld_cont h.cw (e_pos h.pos n) (h.elt n) (h.Y_sol n x).cont).add continuous_const
  refine (lintegral_liminf_le fun n => ((hc n).measurable.ennreal_ofReal)).trans ?_
  have h1 : ∀ n, ∫⁻ r in Ioc s t, ENNReal.ofReal (fld w (e α n) r (Y w T α n x r) + C) = ENNReal.ofReal (Y w T α n x t - Y w T α n x s + C * (t - s)) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hc n).integrableOn_Ioc) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)),
      ← intervalIntegral.integral_of_le hst, intervalIntegral.integral_add ((h.Y_sol n x).int h.cw (e_pos h.pos n) (h.elt n) s t) intervalIntegrable_const,
      ← (h.Y_sol n x).incr h.cw (e_pos h.pos n) (h.elt n) hs hst ht, intervalIntegral.integral_const, smul_eq_mul, mul_comm C]
    have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
    show 0 ≤ fld w (e α n) r (Y w T α n x r) + C
    linarith [hC _ (e_pos h.pos n) (e_le h.pos n) r hr' _ (h.Y_le hx hr' n)]
  simp only [h1]
  refine le_of_eq (Tendsto.liminf_eq ?_)
  exact (ENNReal.continuous_ofReal.tendsto _).comp (((h.lim hx ⟨hs.trans hst, ht⟩).sub (h.lim hx ⟨hs, hst.trans ht⟩)).add_const _)

/-- **The limit is above the driver at almost every time, and it grows at least as the integral of the field.** -/
theorem fatou (hx : x ≤ z) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∀ᵐ r ∂volume.restrict (Ioc s t), w r < U w T α x r) ∧ IntervalIntegrable (G w T α x) volume s t ∧
      ∫ r in s..t, G w T α x r ≤ U w T α x t - U w T α x s := by
  obtain ⟨C, hC0, hC⟩ := h.low
  have h1 := h.fatou_aux hC hx hs hst ht
  have hm : Measurable fun r => liminf (fun n => ENNReal.ofReal (fld w (e α n) r (Y w T α n x r) + C)) atTop := Measurable.liminf fun n =>
    ((fld_cont h.cw (e_pos h.pos n) (h.elt n) (h.Y_sol n x).cont).add continuous_const).measurable.ennreal_ofReal
  have h2 := ae_lt_top hm (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : ∀ᵐ r ∂volume.restrict (Ioc s t), w r < U w T α x r := by
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with r hr hr'
    by_contra hle
    have h3 := h.fld_top hx ⟨hs.trans hr'.1.le, hr'.2.trans ht⟩ (not_lt.1 hle)
    have h4 : Tendsto (fun n => ENNReal.ofReal (fld w (e α n) r (Y w T α n x r) + C)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ C h3)
    rw [h4.liminf_eq] at hr
    exact lt_irrefl _ hr
  have he : ∀ᵐ r ∂volume.restrict (Ioc s t), liminf (fun n => ENNReal.ofReal (fld w (e α n) r (Y w T α n x r) + C)) atTop = ENNReal.ofReal (G w T α x r + C) ∧ 0 ≤ G w T α x r + C := by
    filter_upwards [hpos, ae_restrict_mem measurableSet_Ioc] with r hr hr'
    have hr2 : r ∈ Icc 0 T := ⟨hs.trans hr'.1.le, hr'.2.trans ht⟩
    have h3 := (h.fld_lim hx hr2 hr).add_const C
    exact ⟨((ENNReal.continuous_ofReal.tendsto _).comp h3).liminf_eq, ge_of_tendsto' h3 fun n => by
      linarith [hC _ (e_pos h.pos n) (e_le h.pos n) r hr2 _ (h.Y_le hx hr2 n)]⟩
  rw [lintegral_congr_ae (he.mono fun r hr => hr.1)] at h1
  have hGm : AEStronglyMeasurable (fun r => G w T α x r + C) (volume.restrict (Ioc s t)) :=
    ((measurable_cot'.comp_aemeasurable (((h.U_meas hx hs ht).sub h.cw.measurable.aemeasurable).div_const 2)).add_const C).aestronglyMeasurable
  have hi : Integrable (fun r => G w T α x r + C) (volume.restrict (Ioc s t)) :=
    ⟨hGm, (hasFiniteIntegral_iff_ofReal (he.mono fun r hr => hr.2)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi' : IntervalIntegrable (G w T α x) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (hi.sub (integrable_const C)).congr (ae_of_all _ fun r => add_sub_cancel_right _ _)
  refine ⟨hpos, hi', ?_⟩
  have h0 : 0 ≤ U w T α x t - U w T α x s + C * (t - s) := by
    refine ge_of_tendsto' (((h.lim hx ⟨hs.trans hst, ht⟩).sub (h.lim hx ⟨hs, hst.trans ht⟩)).add_const (C * (t - s))) fun n => ?_
    rw [(h.Y_sol n x).incr h.cw (e_pos h.pos n) (h.elt n) hs hst ht]
    have h5 : ∫ _ in s..t, (-C) ≤ ∫ r in s..t, fld w (e α n) r (Y w T α n x r) :=
      intervalIntegral.integral_mono_on hst intervalIntegrable_const ((h.Y_sol n x).int h.cw (e_pos h.pos n) (h.elt n) s t) fun r hr =>
        hC _ (e_pos h.pos n) (e_le h.pos n) r ⟨hs.trans hr.1, hr.2.trans ht⟩ _ (h.Y_le hx ⟨hs.trans hr.1, hr.2.trans ht⟩ n)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5
    linarith
  have h6 : ∫ r in s..t, (G w T α x r + C) ≤ U w T α x t - U w T α x s + C * (t - s) := by
    rw [intervalIntegral.integral_of_le hst, integral_eq_lintegral_of_nonneg_ae (he.mono fun r hr => hr.2) hGm]
    exact ENNReal.toReal_le_of_le_ofReal h0 h1
  rw [intervalIntegral.integral_add hi' intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h6
  linarith

/-- The limit loses height at most linearly. -/
theorem exists_drop (hx : x ≤ z) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → U w T α x s - C * (t - s) ≤ U w T α x t := by
  obtain ⟨C, hC0, hC⟩ := h.low
  refine ⟨C, hC0, fun s t hs hst ht => ?_⟩
  refine le_of_tendsto_of_tendsto' ((h.lim hx ⟨hs, hst.trans ht⟩).sub_const _) (h.lim hx ⟨hs.trans hst, ht⟩) fun n => ?_
  have h4 := (h.Y_sol n x).incr h.cw (e_pos h.pos n) (h.elt n) hs hst ht
  have h5 : ∫ _ in s..t, (-C) ≤ ∫ r in s..t, fld w (e α n) r (Y w T α n x r) :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const ((h.Y_sol n x).int h.cw (e_pos h.pos n) (h.elt n) s t) fun r hr =>
      hC _ (e_pos h.pos n) (e_le h.pos n) r ⟨hs.trans hr.1, hr.2.trans ht⟩ _ (h.Y_le hx ⟨hs.trans hr.1, hr.2.trans ht⟩ n)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h5
  linarith

/-- **The limit is never below the driver.** -/
theorem U_ge (hx : x ≤ z) (h0 : w 0 ≤ x) (ht : t ∈ Icc 0 T) : w t ≤ U w T α x t := by
  rcases ht.1.eq_or_lt with rfl | hpos
  · rwa [h.U_zero hx]
  obtain ⟨C, -, hC⟩ := h.exists_drop hx
  by_contra hlt
  have h1 : ∀ᶠ r in 𝓝 t, U w T α x t < w r - C * (t - r) := by
    have hc : Continuous fun r => w r - C * (t - r) := by have := h.cw; fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using not_le.1 hlt
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hs0 : max 0 (t - δ / 2) < t := max_lt hpos (by linarith)
  have h3 := (h.fatou hx (le_max_left 0 (t - δ / 2)) hs0.le ht.2).1
  have : (ae (volume.restrict (Ioc (max 0 (t - δ / 2)) t))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hs0)).ne'
  obtain ⟨r, hr, hr'⟩ := (h3.and (ae_restrict_mem measurableSet_Ioc)).exists
  have h4 := h2 (y := r) (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hr'.1, hr'.2, le_max_right 0 (t - δ / 2)])
  linarith [hC r t ((le_max_left _ _).trans hr'.1.le) hr'.2 ht.2]

end Top

end IGBlueprint.Lib.N79_1Foe2
