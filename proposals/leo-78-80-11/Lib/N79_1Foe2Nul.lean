import IGBlueprint.Lib.N79_1Foe2Hit

/-!
# Node 79.1, `EdgeStep`: the hit points are null at every time

If the hit points of the driver after each rational time are a null set, so are those after each real time `s` (`hit_null`). A hit point `y` at the time `s` moves with the flow
to a hit point at a slightly later rational time, and for a short time the flow does not shrink distances by more than the factor 2 (`short`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol

variable {w w' p q : ℝ → ℝ} {T x y z ε α s t r : ℝ}

theorem line_mono (h : Line w p y t) (hr : r ∈ Icc 0 t) : Line w p y r := by
  refine ⟨h.cont, h.int.mono_set ?_, fun u hu => h.eq u ⟨hu.1, hu.2.trans hr.2⟩, h.off.mono fun u h1 hu => h1 ⟨hu.1, hu.2.trans hr.2⟩⟩
  rw [uIcc_of_le hr.1, uIcc_of_le (hr.1.trans hr.2)]
  exact Icc_subset_Icc_right hr.2

/-- The later part of a strict line. -/
theorem Str.tail (h : Str w p y t) (hr : r ∈ Icc 0 t) (hw : ∀ u, 0 ≤ u → w' u = w (r + u)) : Str w' (fun u => p (r + u)) (p r) (t - r) := by
  have hoff : ∀ u ∈ Icc 0 (t - r), (fun u => p (r + u)) u - w' u ∈ Ioo 0 (2 * π) := fun u hu => by
    rw [hw u hu.1]; exact h.off _ ⟨add_nonneg hr.1 hu.1, by linarith [hu.2]⟩
  have htr : 0 ≤ t - r := sub_nonneg.2 hr.2
  have hi : IntervalIntegrable (fun u => Real.cot ((p u - w u) / 2)) volume r t := h.line.int.mono_set (by
    rw [uIcc_of_le hr.2, uIcc_of_le (hr.1.trans hr.2)]; exact Icc_subset_Icc_left hr.1)
  have hi0 : IntervalIntegrable (fun u => Real.cot ((p u - w u) / 2)) volume 0 r := h.line.int.mono_set (by
    rw [uIcc_of_le hr.1, uIcc_of_le (hr.1.trans hr.2)]; exact Icc_subset_Icc_right hr.2)
  refine ⟨⟨h.line.cont.comp (continuous_const.add continuous_id), ?_, fun u hu => ?_, ae_of_all _ hoff⟩, hoff⟩
  · have h1 := hi.comp_add_left r
    rw [sub_self] at h1
    refine h1.congr fun u hu => ?_
    rw [uIoc_of_le htr] at hu
    show Real.cot ((p (r + u) - w (r + u)) / 2) = Real.cot ((p (r + u) - w' u) / 2)
    rw [hw u hu.1.le]
  · have h1 : ∫ v in (0:ℝ)..u, Real.cot ((p (r + v) - w' v) / 2) = ∫ v in r..(r + u), Real.cot ((p v - w v) / 2) := by
      have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := u) (fun v => Real.cot ((p v - w v) / 2)) r
      rw [add_zero] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hu.1] at hv
      show Real.cot ((p (r + v) - w' v) / 2) = Real.cot ((p (r + v) - w (r + v)) / 2)
      rw [hw v hv.1]
    have hru : r + u ∈ Icc 0 t := ⟨add_nonneg hr.1 hu.1, by linarith [hu.2]⟩
    show p (r + u) = p r + ∫ v in (0:ℝ)..u, Real.cot ((p (r + v) - w' v) / 2)
    rw [h1, h.line.eq _ hru, h.line.eq r hr, add_assoc, intervalIntegral.integral_add_adjacent_intervals hi0 (hi.mono_set (by
      rw [uIcc_of_le hr.2, uIcc_of_le (show r ≤ r + u by linarith [hu.1])]; exact Icc_subset_Icc_right hru.2))]

/-- A map into a null set which does not shrink distances by more than the factor 2 starts from a null set. -/
theorem null_of_anti {A B : Set ℝ} {f : ℝ → ℝ} (hm : MapsTo f A B) (ha : ∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ 2 * |f x - f y|) (hB : volume B = 0) : volume A = 0 := by
  have hinv : ∀ y ∈ f '' A, Function.invFunOn f A y ∈ A ∧ f (Function.invFunOn f A y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hL : LipschitzOnWith 2 (Function.invFunOn f A) (f '' A) := LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
    have h2 := ha _ (hinv y hy).1 _ (hinv y' hy').1
    rw [(hinv y hy).2, (hinv y' hy').2] at h2
    rw [Real.dist_eq, Real.dist_eq]; exact h2
  have h3 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, measure_mono_null hm.image_subset hB, mul_zero] at h3
  refine measure_mono_null (fun x hx => ?_) (le_antisymm h3 bot_le)
  have hxA : f x ∈ f '' A := ⟨x, hx, rfl⟩
  refine ⟨f x, hxA, ?_⟩
  have h5 := ha _ (hinv _ hxA).1 x hx
  rw [(hinv _ hxA).2, sub_self, abs_zero, mul_zero] at h5
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)

theorem fld_gDrift (ε r y : ℝ) : fld w ε r y = gDrift 1 0 ε (y - w r) := by unfold gDrift fld; ring

theorem fld_abs (h0 : 0 < ε) (h1 : ε < π) (r y : ℝ) : |fld w ε r y| ≤ Real.cot (ε / 2) := by
  rw [fld_gDrift]; simpa using abs_gDrift_le (m := 0) zero_le_one h0 h1 (y - w r)

/-- A clamped solution stays near its start. -/
theorem Sol.near {y' : ℝ → ℝ} (h : Sol w ε T x y') (h0 : 0 < ε) (h1 : ε < π) (ht : t ∈ Icc 0 T) : |y' t - x| ≤ Real.cot (ε / 2) * t := by
  rw [h.eq t ht, add_sub_cancel_left]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := fun r => fld w ε r (y' r)) (C := Real.cot (ε / 2)) fun r _ => fld_abs h0 h1 r _
  rwa [sub_zero, abs_of_nonneg ht.1] at this

/-- For a short time the clamped flow keeps the band and does not shrink distances by more than the factor 2. -/
theorem short (hw : Continuous w) (h0 : 0 < ε) (h1 : ε < π) : ∃ ρ > 0, ρ ≤ 1 ∧
    (∀ a b p q, a ≤ b → Sol w ε 1 a p → Sol w ε 1 b q → ∀ r ∈ Icc 0 ρ, b - a ≤ 2 * (q r - p r)) ∧
    ∀ a p, a - w 0 ∈ Icc (2 * ε) (2 * π - 2 * ε) → Sol w ε 1 a p → ∀ r ∈ Icc 0 ρ, p r - w r ∈ Icc ε (2 * π - ε) := by
  have hC : 0 ≤ Real.cot (ε / 2) := (abs_nonneg _).trans (fld_abs (w := w) h0 h1 0 0)
  set K := Real.toNNReal (1 * (1 / (2 * Real.sin (ε / 2) ^ 2))) with hK
  have hL : LipschitzWith K (gDrift 1 0 ε) := lipschitzWith_gDrift zero_le_one h0 h1
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 (hw.continuousAt (x := 0)) (ε / 2) (half_pos h0)
  have hK0 : (0:ℝ) ≤ K := K.coe_nonneg
  set ρ := min (min 1 (δ / 2)) (min (ε / (2 * (Real.cot (ε / 2) + 1))) (1 / (2 * (K + 1)))) with hρ
  have r1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ ε / (2 * (Real.cot (ε / 2) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : ρ ≤ 1 / (2 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at r3 r4
  refine ⟨ρ, lt_min (lt_min one_pos (half_pos hδ)) (lt_min (by positivity) (by positivity)), r1, fun a b p q hab hp hq r hr => ?_, fun a p ha hp r hr => ?_⟩
  · have hr1 : r ∈ Icc 0 (1:ℝ) := ⟨hr.1, hr.2.trans r1⟩
    have h3 : ‖∫ u in (0:ℝ)..r, (fld w ε u (q u) - fld w ε u (p u))‖ ≤ K * (b - a) * |r - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le hr.1] at hu
      have hu1 : u ∈ Icc 0 (1:ℝ) := ⟨hu.1.le, hu.2.trans hr1.2⟩
      have h4 := hL.dist_le_mul (q u - w u) (p u - w u)
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at h4
      rw [Real.norm_eq_abs, fld_gDrift, fld_gDrift]
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [abs_of_nonneg (sub_nonneg.2 (sol_le hw zero_le_one h0 h1 hp hq hab u hu1))]
      have h5 := sol_contr hw h0 h1 hp hq hab le_rfl hu1.1 hu1.2
      rwa [hp.zero zero_le_one, hq.zero zero_le_one] at h5
    rw [intervalIntegral.integral_sub (hq.int hw h0 h1 0 r) (hp.int hw h0 h1 0 r), sub_zero, abs_of_nonneg hr.1, Real.norm_eq_abs] at h3
    have h6 := hp.eq r hr1
    have h7 := hq.eq r hr1
    have h8 : K * (b - a) * r ≤ (b - a) / 2 := by
      have h9 : K * r ≤ 1 / 2 := by nlinarith [hr.1, hr.2]
      nlinarith [sub_nonneg.2 hab]
    linarith [(abs_le.1 h3).1]
  · have h3 := abs_le.1 (hp.near h0 h1 ⟨hr.1, hr.2.trans r1⟩)
    have h4 : Real.cot (ε / 2) * r ≤ ε / 2 := by nlinarith [hr.1, hr.2]
    have h5 := h2 (x := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])
    rw [Real.dist_eq] at h5
    have h6 := abs_lt.1 h5
    exact ⟨by linarith [ha.1, h3.1, h6.2], by linarith [ha.2, h3.2, h6.1]⟩

/-- **The hit points are null at every time.** -/
theorem hit_null {W : Angle} (hW : Continuous W) (h : ∀ s : ℚ≥0, volume (Hit (dr W (s : ℝ≥0))) = 0) (s : ℝ≥0) : volume (Hit (dr W s)) = 0 := by
  have hp := Real.pi_pos
  have hw := dr_cont hW s
  set w := dr W s with hwd
  have e0 : ∀ n, 0 < e (π / 4) n := e_pos (by positivity)
  have e1 : ∀ n, e (π / 4) n < π := fun n => (e_le (by positivity) n).trans_lt (by linarith)
  choose ρ hρ0 hρ1 hA hB using fun n => short hw (e0 n) (e1 n)
  set f : ℕ → ℝ → ℝ → ℝ := fun n y => Y w 1 (π / 4) n y with hf
  have hfs : ∀ n y, Sol w (e (π / 4) n) 1 y (f n y) := fun n y => Classical.epsilon_spec (exists_sol hw zero_le_one y (e0 n) (e1 n))
  set A : ℕ → ℚ≥0 → Set ℝ := fun n a => {y | (a:ℝ) - s ∈ Icc 0 (ρ n) ∧ f n y ((a:ℝ) - s) ∈ Hit (dr W (a : ℝ≥0))} with hAd
  have hnull : ∀ n a, volume (A n a) = 0 := fun n a => by
    refine null_of_anti (f := fun y => f n y ((a:ℝ) - s)) (fun y hy => hy.2) (fun y hy y' hy' => ?_) (h a)
    rcases le_total y y' with hyy | hyy
    · have h1 := hA n _ _ _ _ hyy (hfs n y) (hfs n y') _ hy.1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyy), abs_sub_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
    · have h1 := hA n _ _ _ _ hyy (hfs n y') (hfs n y) _ hy.1
      rw [abs_of_nonneg (sub_nonneg.2 hyy)]
      exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  refine measure_mono_null (t := ⋃ n, ⋃ a, A n a) ?_ (measure_iUnion_null fun n => measure_iUnion_null fun a => hnull n a)
  rintro y ⟨hy, t, ht, hδ⟩
  obtain ⟨n, hn⟩ : ∃ n, e (π / 4) n < min (y - w 0) (w 0 + 2 * π - y) / 3 :=
    ((e_lim (π / 4)).eventually (gt_mem_nhds (div_pos (lt_min (sub_pos.2 hy.1) (sub_pos.2 hy.2)) three_pos))).exists
  have n1 : 3 * e (π / 4) n < y - w 0 := by linarith [min_le_left (y - w 0) (w 0 + 2 * π - y)]
  have n2 : 3 * e (π / 4) n < w 0 + 2 * π - y := by linarith [min_le_right (y - w 0) (w 0 + 2 * π - y)]
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show (s:ℝ) < s + min (ρ n) (t / 2) by linarith [lt_min (hρ0 n) (half_pos ht)])
  have ha0 : 0 ≤ a' := by exact_mod_cast s.coe_nonneg.trans ha1.le
  obtain ⟨a, rfl⟩ : ∃ a : ℚ≥0, (a : ℚ) = a' := ⟨⟨a', ha0⟩, rfl⟩
  have hcast : (((a : ℚ≥0) : ℚ) : ℝ) = ((a : ℝ≥0) : ℝ) := by push_cast; rfl
  have hcast' : ((a : ℚ≥0) : ℝ) = ((a : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [hcast] at ha1 ha2
  set r : ℝ := (a:ℝ) - s with hr
  rw [← hcast'] at ha1 ha2
  have hr0 : 0 < r := sub_pos.2 ha1
  have hrρ : r ≤ ρ n := by linarith [min_le_left (ρ n) (t / 2)]
  have hrt : r < t := by linarith [min_le_right (ρ n) (t / 2)]
  have hr1 : r ∈ Icc 0 (1:ℝ) := ⟨hr0.le, hrρ.trans (hρ1 n)⟩
  have hw' : ∀ u, 0 ≤ u → dr W (a : ℝ≥0) u = w (r + u) := fun u hu => by
    show W ((a : ℝ≥0) + u.toNNReal) = W (s + (r + u).toNNReal)
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ (by positivity), hr, ← hcast']
    ring
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨a, ⟨hr0.le, hrρ⟩, ?_⟩⟩
  have hband := hB n y (f n y) ⟨by linarith [e0 n], by linarith [e0 n]⟩ (hfs n y) r ⟨hr0.le, hrρ⟩
  have e2 : dr W (a : ℝ≥0) 0 = w r := by rw [hw' 0 le_rfl, add_zero]
  refine ⟨by rw [e2]; exact ⟨by linarith [hband.1, e0 n], by linarith [hband.2, e0 n]⟩, t - r, sub_pos.2 hrt, fun δ hδ0 => ?_⟩
  obtain ⟨y', p, h1, h2, h3⟩ := hδ (min δ (e (π / 4) n)) (lt_min hδ0 (e0 n))
  have h4 := abs_lt.1 (h1.trans_le (min_le_right _ _))
  have hb' := hB n y' (f n y') ⟨by linarith, by linarith⟩ (hfs n y')
  have hsol' : Sol w (e (π / 4) n) r y' (f n y') := ⟨(hfs n y').cont, fun u hu => (hfs n y').eq u ⟨hu.1, hu.2.trans hr1.2⟩⟩
  have hstr := str_of_sol hw (e0 n) (e1 n) hr0.le hsol' fun u hu => hb' u ⟨hu.1, hu.2.trans hrρ⟩
  have hl := line_mono h2.line ⟨hr0.le, hrt.le⟩
  have hrr : r ∈ Icc 0 r := ⟨hr0.le, le_rfl⟩
  have hpr : p r = f n y' r := le_antisymm (line_le hr0.le hl hstr.line le_rfl r hrr) (line_le hr0.le hstr.line hl le_rfl r hrr)
  refine ⟨p r, fun u => p (r + u), ?_, h2.tail ⟨hr0.le, hrt.le⟩ hw', ?_⟩
  · refine lt_of_le_of_lt ?_ (h1.trans_le (min_le_left _ _))
    rw [hpr]
    rcases le_total y y' with hyy | hyy
    · have h5 := sol_contr hw (e0 n) (e1 n) (hfs n y) (hfs n y') hyy le_rfl hr0.le hr1.2
      rw [(hfs n y).zero zero_le_one, (hfs n y').zero zero_le_one] at h5
      rw [abs_of_nonneg (sub_nonneg.2 (sol_le hw zero_le_one (e0 n) (e1 n) (hfs n y) (hfs n y') hyy r hr1)), abs_of_nonneg (sub_nonneg.2 hyy)]
      exact h5
    · have h5 := sol_contr hw (e0 n) (e1 n) (hfs n y') (hfs n y) hyy le_rfl hr0.le hr1.2
      rw [(hfs n y).zero zero_le_one, (hfs n y').zero zero_le_one] at h5
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (sol_le hw zero_le_one (e0 n) (e1 n) (hfs n y') (hfs n y) hyy r hr1)), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyy)]
      exact h5
  · have e3 : r + (t - r) = t := by ring
    rw [hw' _ (sub_nonneg.2 hrt.le)]
    simp only [e3]
    exact h3.imp (fun h => h.trans_le (min_le_left _ _)) fun h => h.trans_le (min_le_left _ _)

end IGBlueprint.Lib.N79_1Foe2
