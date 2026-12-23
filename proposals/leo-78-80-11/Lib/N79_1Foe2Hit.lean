import IGBlueprint.Lib.N79_1Foe2Edg
import IGBlueprint.Lib.N79_1Foe2Shf
import IGBlueprint.Lib.N79_1FoaTxt
import IGBlueprint.Lib.N20_2Flow

/-!
# Node 79.1, `EdgeStep`: the hit points

`Str`: a line which stays strictly between the driver and its next copy. `Hit w`: the starts `y` such that at one time `t > 0` strict lines from starts near `y` come near the driver.
* `hit_thin`: for the driver after the time `s` these are points of the circle which the curve hits after `s`, by the continuity of the inverse maps (`shift_cont`).
* `ex_hit`: the exceptional starts `Ex` are in `Hit`.
* `hit_mir`: the mirror image `w ↦ -w - 2π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW contW)

variable {w p q : ℝ → ℝ} {T x y z α s t r : ℝ}

/-- A strict line on `[0, t]` from `y`. -/
structure Str (w p : ℝ → ℝ) (y t : ℝ) : Prop where
  line : Line w p y t
  off : ∀ r ∈ Icc 0 t, p r - w r ∈ Ioo 0 (2 * π)

/-- The hit points. -/
def Hit (w : ℝ → ℝ) : Set ℝ := {y | y ∈ Ioo (w 0) (w 0 + 2 * π) ∧ ∃ t > 0, ∀ δ > 0, ∃ y' p, |y' - y| < δ ∧ Str w p y' t ∧ (|p t - w t| < δ ∨ |p t - w t - 2 * π| < δ)}

/-- The driver after the time `s`. -/
def dr (W : Angle) (s : ℝ≥0) : ℝ → ℝ := fun r => W (s + r.toNNReal)

theorem dr_cont {W : Angle} (hW : Continuous W) (s : ℝ≥0) : Continuous (dr W s) := hW.comp (continuous_const.add continuous_real_toNNReal)

theorem line_zero (ht : 0 ≤ t) (h : Line w p y t) : p 0 = y := by rw [h.eq 0 ⟨le_rfl, ht⟩]; simp

namespace Str

theorem band (hw : Continuous w) (ht : 0 ≤ t) (h : Str w p y t) : ∃ α, 0 < α ∧ α < π ∧ ∀ r ∈ Icc 0 t, p r - w r ∈ Icc α (2 * π - α) := by
  have hc : Continuous fun r => min (p r - w r) (2 * π - (p r - w r)) := (h.line.cont.sub hw).min (continuous_const.sub (h.line.cont.sub hw))
  obtain ⟨r₀, hr₀, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_isMinOn ⟨0, le_rfl, ht⟩ hc.continuousOn
  have h1 := h.off r₀ hr₀
  refine ⟨min (min (p r₀ - w r₀) (2 * π - (p r₀ - w r₀))) (π / 2), lt_min (lt_min h1.1 (by linarith [h1.2])) (by positivity),
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun r hr => ?_⟩
  have h2 : min (p r₀ - w r₀) (2 * π - (p r₀ - w r₀)) ≤ min (p r - w r) (2 * π - (p r - w r)) := hm hr
  have h3 := (min_le_left (min (p r₀ - w r₀) (2 * π - (p r₀ - w r₀))) (π / 2)).trans h2
  exact ⟨h3.trans (min_le_left _ _), by linarith [h3.trans (min_le_right _ _)]⟩

end Str

/-- A line in the band solves the clamped equation. -/
theorem sol_of_line (h : Line w p y t) (hb : ∀ r ∈ Icc 0 t, p r - w r ∈ Icc α (2 * π - α)) : Sol w α t y p := by
  refine ⟨h.cont, fun r hr => ?_⟩
  rw [h.eq r hr]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hr.1] at hu
  exact (fld_eq (hb u ⟨hu.1, hu.2.trans hr.2⟩)).symm

/-- A clamped solution in the band is a strict line. -/
theorem str_of_sol (hw : Continuous w) (h0 : 0 < α) (h1 : α < π) (ht : 0 ≤ t) (h : Sol w α t y p) (hb : ∀ r ∈ Icc 0 t, p r - w r ∈ Icc α (2 * π - α)) : Str w p y t := by
  have hoff : ∀ r ∈ Icc 0 t, p r - w r ∈ Ioo 0 (2 * π) := fun r hr => ⟨h0.trans_le (hb r hr).1, by linarith [(hb r hr).2]⟩
  refine ⟨⟨h.cont, (h.int hw h0 h1 0 t).congr fun u hu => ?_, fun r hr => ?_, ae_of_all _ hoff⟩, hoff⟩
  · rw [uIoc_of_le ht] at hu
    exact fld_eq (hb u (Ioc_subset_Icc_self hu))
  · rw [h.eq r hr]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hr.1] at hu
    exact fld_eq (hb u ⟨hu.1, hu.2.trans hr.2⟩)

/-- The derivative of a strict line. -/
theorem Str.deriv (hw : Continuous w) (ht : 0 ≤ t) (h : Str w p y t) : ∀ u ∈ Icc 0 t, HasDerivWithinAt p (Real.cot ((p u - w u) / 2)) (Icc 0 t) u := by
  obtain ⟨α, h0, h1, hb⟩ := h.band hw ht
  have hs := sol_of_line h.line hb
  intro u hu
  have hc := fld_cont hw h0 h1 hs.cont
  have h2 : HasDerivAt (fun r => y + ∫ v in (0:ℝ)..r, fld w α v (p v)) (fld w α u (p u)) u := (hc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add y
  rw [fld_eq (hb u hu)] at h2
  exact h2.hasDerivWithinAt.congr hs.eq (hs.eq u hu)

theorem cot_neg' (a : ℝ) : Real.cot (-a) = -Real.cot a := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- **The hit points are hit by the curve.** -/
theorem hit_thin {W : Angle} (hW : Continuous W) (hg : ∀ t, ContinuousOn (radialInv W t) (closure D)) (s : ℝ≥0) :
    Hit (dr W s) ⊆ {θ : ℝ | θ ∈ Ioo (W s) (W s + 2 * π) ∧ ∃ r : ℝ≥0, 0 < r ∧ radialTip (fun u => W (s + u)) r = cis θ} := by
  rintro y ⟨hy, t, ht, hδ⟩
  have e0 : dr W s 0 = W s := by simp [dr]
  rw [e0] at hy
  refine ⟨hy, t.toNNReal, Real.toNNReal_pos.2 ht, ?_⟩
  have hW' := continuous_shiftW hW s
  have hR := shift_cont hW hg s t.toNNReal
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hcis : Continuous cis := by unfold cis; fun_prop
  choose y' p h1 h2 h3 using fun n : ℕ => hδ (1 / ((n:ℝ) + 1)) (by positivity)
  have hval : ∀ n : ℕ, radialInv (shiftW W s) t.toNNReal (cis (p n t)) = cis (y' n) := fun n => by
    have h4 := (h2 n).deriv (dr_cont hW s) ht.le
    have h5 := N20_2.radialInv_cis_of_flow (W := shiftW W s) (T := t.toNNReal) (contW hW' _) hR (Θ := p n) (fun u hu => by
        rw [hT] at hu ⊢
        have h6 := h4 u hu
        rwa [show (p n u - dr W s u) / 2 = -((shiftW W s u.toNNReal - p n u) / 2) by show (p n u - W (s + u.toNNReal)) / 2 = -((W (s + u.toNNReal) - p n u) / 2); ring,
          cot_neg'] at h6) (fun u hu => by
        rw [hT] at hu
        have h6 := (h2 n).off u hu
        exact (Real.sin_pos_of_pos_of_lt_pi (by change 0 < (p n u - dr W s u) / 2; linarith [h6.1]) (by change (p n u - dr W s u) / 2 < π; linarith [h6.2])).ne')
    rwa [hT, line_zero ht.le (h2 n).line] at h5
  have hl : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy' : Tendsto y' atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h1 n).le) hl)
  have hq : ∀ n : ℕ, ∃ a, |a - dr W s t| < 1 / ((n:ℝ) + 1) ∧ cis a = cis (p n t) := fun n => by
    rcases h3 n with h | h
    · exact ⟨_, h, rfl⟩
    · refine ⟨p n t - 2 * π, by rwa [show p n t - 2 * π - dr W s t = p n t - dr W s t - 2 * π by ring], ?_⟩
      unfold cis
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  choose a ha ha' using hq
  have ha2 : Tendsto a atTop (𝓝 (dr W s t)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (ha n).le) hl)
  have hmem : ∀ θ : ℝ, cis θ ∈ closure D := RadSew.mem_closure_D_cis
  have h7 : Tendsto (fun n => radialInv (shiftW W s) t.toNNReal (cis (a n))) atTop (𝓝 (radialInv (shiftW W s) t.toNNReal (cis (dr W s t)))) :=
    (hR _ (hmem _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hcis.tendsto _).comp ha2, Eventually.of_forall fun _ => hmem _⟩)
  have h8 : Tendsto (fun n => radialInv (shiftW W s) t.toNNReal (cis (a n))) atTop (𝓝 (cis y)) :=
    ((hcis.tendsto _).comp hy').congr fun n => by rw [ha' n, hval n]; rfl
  exact tendsto_nhds_unique h7 h8

/-- **The exceptional starts are hit points.** -/
theorem ex_hit (h : Top w q z T α) (h0 : w 0 ≤ x) : Ex w T α x z ⊆ Hit w := by
  rintro y ⟨hy, t, ht, hn, hf⟩
  have h00 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.hT⟩
  have hq0 : q 0 = z := by rw [h.eq 0 h00]; simp
  have hz2 := (h.band 0 h00).2
  rw [hq0] at hz2
  refine ⟨⟨h0.trans_lt hy.1, by linarith [hy.2, h.pos]⟩, ?_⟩
  obtain ⟨r, hr, h2⟩ : ∃ r ∈ Icc 0 t, U w T α y r ≤ w r := by
    unfold Free at hn; push Not at hn; exact hn
  have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 fun he => ?_
    rw [← he, h.U_zero hy.2.le] at h2
    linarith [hy.1]
  refine ⟨r, hr0, fun δ hδ => ?_⟩
  set y' := min z (y + δ / 2)
  have hy1 : y < y' := lt_min hy.2 (by linarith)
  have hy2 : y' ≤ z := min_le_left _ _
  have hy3 : y' ≤ y + δ / 2 := min_le_right _ _
  have hfr : Free w T α y' r := fun u hu => hf y' ⟨hy1, hy2⟩ u ⟨hu.1, hu.2.trans hr.2⟩
  obtain ⟨n, hn⟩ := h.free_sol hy2 hrT hfr
  have hb : ∀ u ∈ Icc 0 r, Y w T α n y' u - w u ∈ Icc (e α n) (2 * π - e α n) := fun u hu => by
    have hu2 : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hrT.2⟩
    rw [← (hn u hu).1]
    exact ⟨(hn u hu).2, by linarith [h.U_le hy2 hu2, (h.band u hu2).2, e_le h.pos n]⟩
  have hs : Sol w (e α n) r y' (Y w T α n y') := ⟨(h.Y_sol n y').cont, fun u hu => (h.Y_sol n y').eq u ⟨hu.1, hu.2.trans hrT.2⟩⟩
  have hrr : r ∈ Icc 0 r := ⟨hr0.le, le_rfl⟩
  have h3 := h.U_dist hy1.le hy2 hrT
  have h4 := hfr r hrr
  rw [(hn r hrr).1] at h3 h4
  exact ⟨y', _, by rw [abs_of_pos (by linarith)]; linarith, str_of_sol h.cw (e_pos h.pos n) (h.elt n) hr0.le hs hb, Or.inl (by rw [abs_of_pos (by linarith)]; linarith)⟩

/-! ### The mirror image -/

/-- The mirror image of the driver. -/
def mir (w : ℝ → ℝ) : ℝ → ℝ := fun r => -w r - 2 * π

theorem mir_mir (w : ℝ → ℝ) : mir (mir w) = w := funext fun r => by unfold mir; ring

theorem cot_mir (a : ℝ) : Real.cot ((2 * π - a) / 2) = -Real.cot (a / 2) := by
  rw [show (2 * π - a) / 2 = π - a / 2 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

theorem gap_mir (r : ℝ) : (fun r => -p r) r - mir w r = 2 * π - (p r - w r) := by unfold mir; ring

theorem line_mir (h : Line w p y t) : Line (mir w) (fun r => -p r) (-y) t := by
  have e : (fun r => Real.cot (((fun r => -p r) r - mir w r) / 2)) = fun r => -Real.cot ((p r - w r) / 2) := funext fun r => by rw [gap_mir, cot_mir]
  refine ⟨h.cont.neg, by rw [e]; exact h.int.neg, fun r hr => ?_, ?_⟩
  · rw [e, intervalIntegral.integral_neg]
    show -p r = _
    rw [h.eq r hr]; ring
  · filter_upwards [h.off] with r h1 hr
    rw [gap_mir]
    exact ⟨by linarith [(h1 hr).2], by linarith [(h1 hr).1]⟩

theorem str_mir (h : Str w p y t) : Str (mir w) (fun r => -p r) (-y) t :=
  ⟨line_mir h.line, fun r hr => by rw [gap_mir]; exact ⟨by linarith [(h.off r hr).2], by linarith [(h.off r hr).1]⟩⟩

theorem hit_mir_sub : Hit (mir w) ⊆ (fun y => -y) ⁻¹' Hit w := by
  rintro y ⟨hy, t, ht, h⟩
  have e0 : mir w 0 = -w 0 - 2 * π := rfl
  rw [e0] at hy
  refine ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, t, ht, fun δ hδ => ?_⟩
  obtain ⟨y', p, h1, h2, h3⟩ := h δ hδ
  have h4 := str_mir h2
  rw [mir_mir] at h4
  refine ⟨-y', _, by rw [show -y' - -y = -(y' - y) by ring, abs_neg]; exact h1, h4, h3.symm.imp (fun h => ?_) fun h => ?_⟩
  · rw [show -p t - w t = -(p t - mir w t - 2 * π) by unfold mir; ring, abs_neg]; exact h
  · rw [show -p t - w t - 2 * π = -(p t - mir w t) by unfold mir; ring, abs_neg]; exact h

theorem hit_mir (h : volume (Hit w) = 0) : volume (Hit (mir w)) = 0 :=
  measure_mono_null hit_mir_sub (by rw [Measure.measure_preimage_neg]; exact h)

end IGBlueprint.Lib.N79_1Foe2
