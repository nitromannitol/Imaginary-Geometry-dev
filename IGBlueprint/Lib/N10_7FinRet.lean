import IGBlueprint.Lib.N10_7FinCap

/-!
# Node 10.7: no return

`no_return`: after the first exit of the ball of radius `ρ`, a piece is exponentially unlikely to come back
to a much smaller ball, when the partial sums of its marks on the forward side are more than `-2` up to a
multiple of `ρ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N9_3Fin (prob_chordal exp_bank lg_spec)
open InteractingSLE.MartChar.RealFlow (rightImg rightImg_zero rightImg_mono_time rightImg_le_add)

/-- The image of a force point when the driver stays bounded. -/
theorem posR_bounds {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {ρ : ℝ} (hρ : 0 < ρ) (ht : 2 * t ≤ ρ ^ 2)
    (hW : ∀ u ∈ Icc 0 t, |W u| ≤ 5 * ρ) :
    N6_4Fin.posR W t (2 * ρ) ≤ 13 * ρ ∧ ∀ x, 0 ≤ x → x - 5 * ρ ≤ N6_4Fin.posR W t x := by
  have ht0 := h.pos.le
  have hWt := abs_le.1 (hW t ⟨ht0, le_rfl⟩)
  constructor
  · have h1 := rightImg_le_add h.cont (x := 2 * ρ) le_rfl ht0 hρ (M := 5 * ρ)
      (by rw [rightImg_zero h.cont h.zero (by linarith)]; linarith)
      (fun u hu => (abs_le.1 (hW u hu)).2)
    rw [sub_zero] at h1
    have h2 : Real.sqrt t ≤ ρ := by
      rw [Real.sqrt_le_left hρ.le]
      linarith
    show rightImg W (2 * ρ) t - W t ≤ _
    linarith [hWt.1]
  · intro x hx
    have h1 := rightImg_mono_time h.cont x le_rfl ht0
    rw [rightImg_zero h.cont h.zero hx] at h1
    show _ ≤ rightImg W x t - W t
    linarith [hWt.2]

theorem loc_bounds {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {ρ : ℝ} (hρ : 0 < ρ) (ht : 2 * t ≤ ρ ^ 2)
    (hW : ∀ u ∈ Icc 0 t, |W u| ≤ 5 * ρ) (s : Side) :
    s.sign * loc s W t (s.sign * (2 * ρ)) ≤ 13 * ρ ∧
      ∀ x, 0 ≤ x → x - 5 * ρ ≤ s.sign * loc s W t (s.sign * x) := by
  cases s
  · obtain ⟨h1, h2⟩ := posR_bounds h.neg hρ ht (fun u hu => by rw [abs_neg]; exact hW u hu)
    have e : ∀ x, Side.left.sign * loc .left W t (Side.left.sign * x) =
        N6_4Fin.posR (fun s => -W s) t x := by
      intro x
      rw [N7_3Fin.Drv.loc_left]
      simp only [Side.sign, neg_mul, one_mul, neg_neg]
      rfl
    exact ⟨by rw [e]; exact h1, fun x hx => by rw [e]; exact h2 x hx⟩
  · obtain ⟨h1, h2⟩ := posR_bounds h hρ ht hW
    have e : ∀ x, Side.right.sign * loc .right W t (Side.right.sign * x) =
        N6_4Fin.posR W t x := by
      intro x
      simp only [Side.sign, one_mul]
      rfl
    exact ⟨by rw [e]; exact h1, fun x hx => by rw [e]; exact h2 x hx⟩

/-- The partial sums of the restarted word. -/
theorem cum_bounds {w : Word} (hw : w.ordered) {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) (σ : Side) :
    (∀ z, |(N7_3Fin.pushed w W t).cum σ z| ≤ B) ∧ ∀ (r X y : ℝ), r ≤ 0 → 0 ≤ X →
      (∀ z ∈ Ico 0 X, r ≤ w.cum σ z) → y ≤ σ.sign * loc σ W t (σ.sign * X) →
        ∀ z < y, r ≤ (N7_3Fin.pushed w W t).cum σ z := by
  have hz : ∀ z, (∀ p ∈ w.atSide σ, z < |loc σ W t p.1|) → (N7_3Fin.pushed w W t).cum σ z = 0 := by
    intro z h1
    rw [N8_2Fin.cum_pushed, show ((w.atSide σ).map fun p => if |N7_3Fin.loc σ W t p.1| ≤ z then p.2 else 0) =
      (w.atSide σ).map fun _ => 0 from List.map_congr_left fun p hp =>
        ite_eq_right (not_le.2 (h1 p hp))]
    simp
  constructor
  · intro z
    rcases (N8_2Fin.pushed_cum h hw hw (fun _ _ _ => rfl) σ z).2 with h1 | ⟨p, -, -, h1⟩
    · rw [hz z h1, abs_zero]; exact hB
    · rw [h1]; exact hb _ _ (abs_nonneg _)
  · intro r X y hr hX hin hy z hzy
    rcases (N8_2Fin.pushed_cum h hw hw (fun _ _ _ => rfl) σ z).2 with h1 | ⟨p, hp, h2, h1⟩
    · rw [hz z h1]; exact hr
    · rw [h1]
      refine hin _ ⟨abs_nonneg _, not_le.1 fun hn => ?_⟩
      have hp' : 0 ≤ σ.sign * p.1 := N8_2Fin.mark_side hw (by simpa using hp)
      have hX' : 0 ≤ σ.sign * (σ.sign * X) := by
        rw [← mul_assoc, sign_sq, one_mul]; exact hX
      have h3 := N8_2Fin.abs_loc_mono h (s := σ) hX' hp' (by
        rw [N8_2Fin.abs_of_side hX', ← mul_assoc, sign_sq, one_mul]; exact hn)
      rw [N8_2Fin.abs_of_side (N8_2Fin.loc_nonneg h σ _)] at h3
      linarith

/-- The low bank points of the chart at the first exit are close to the origin. -/
theorem bank_low {a : Stage} (hP : N8_2Fin.Pre a) {T : ℝ≥0} (hT0 : 0 < T) {ρ : ℝ}
    (hρ : 0 < ρ) {σ : Side} (hloc : σ.sign * loc σ a.toDrive.realDriver T (σ.sign * (2 * ρ)) ≤ 13 * ρ)
    {x : ℂ} (hx : x.im = bankCoord σ) (hl : a.zipChart T (logPoint x) ∈ lowC (ρ / 2)) :
    Real.exp x.re ≤ 13 * ρ := by
  by_contra hn
  obtain ⟨c, hc, hcW, -⟩ := hP.exists_full
  have hd : Drv a.toDrive.realDriver T := ⟨hP.cont.comp continuous_real_toNNReal, by
    show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hP.zero], by exact_mod_cast hT0⟩
  have e1 : logPoint x = realPt (σ.sign * Real.exp x.re) := by
    show pt (Complex.exp x) = _
    rw [exp_bank hx]; rfl
  have hs2 : ∀ y : ℝ, σ.sign * (σ.sign * y) = y := fun y => by rw [← mul_assoc, sign_sq, one_mul]
  obtain ⟨z, hz, ha, hi⟩ := hd.surj (s := σ) (m := σ.sign * (2 * ρ)) (y := σ.sign * Real.exp x.re)
    (by rw [hs2]; linarith) (by rw [hs2]; linarith)
  have hcD : c.toDrive.realDriver = a.toDrive.realDriver := by
    unfold Drive.realDriver; rw [hcW]
  have h1 := (N6_4Fin.cut_of hc hT0).zip (x := z) (by rw [hcD]; exact ha)
  rw [hcD, hi, N8_2Fin.zip_W hcW] at h1
  rw [e1, h1] at hl
  have h2 := mem_lowC.1 (show pt (z : ℂ) ∈ lowC (ρ / 2) from hl)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  rw [hs2] at hz
  have h3 : σ.sign * z ≤ |z| := by
    have := le_abs_self (σ.sign * z)
    rwa [abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul] at this
  linarith

/-- The visits of the ball of radius `r` after the first exit of the ball of radius `ρ`. -/
def Back (ρ r : ℝ) : Set Stage :=
  {a | a ∈ ES (exitS ρ) ∧ ∃ t : ℝ≥0, Tm (exitS ρ) a < t ∧ (t : ℝ≥0∞) < a.life ∧
    pt (a.η t) ∈ pt '' ball (0 : ℂ) r}

theorem side_cases (σ s : Side) : σ = s ∨ σ = s.opp := by
  cases σ <;> cases s <;> simp [Side.opp]

/-- The way out of the ball lies in the range of the chart at the first exit. -/
theorem way_range {a : Stage} (hG : a ∈ GSt) {T : ℝ≥0} (hT0 : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    {ρ : ℝ} (hρ : 0 < ρ) (hle : ∀ t ≤ T, a.η t ∈ closedBall (0 : ℂ) ρ) (hTn : ‖a.η T‖ = ρ)
    (him : 0 < (a.η T).im) : ∀ t ∈ Ioo (0 : ℝ) 1, way (a.η T) t ∈ a.zipChart T '' half := by
  obtain ⟨-, -, -, -, hZr, -⟩ := zp_stage hG hT0 hTl
  have hz0 : a.η T ≠ 0 := fun h => by rw [h] at him; simp at him
  intro t ht
  rw [hZr, way_lt hz0 ht.2]
  have h1 : 1 < (1 - t)⁻¹ := (one_lt_inv₀ (by linarith [ht.2])).2 (by linarith [ht.1])
  refine ⟨_, ⟨?_, fun h => ?_⟩, rfl⟩
  · show 0 < (((1 - t)⁻¹ : ℝ) * a.η T).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos (by linarith) him
  · have h2 := N5_4Fin.hull_subset_ball hG.1 hTl (R := ρ)
      (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu.2) h
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      hTn] at h2
    nlinarith

/-- The restarted piece at the first exit is unlikely to come back. -/
theorem stage_bound {k : ℝ} (hk : ordinary k) {r B a₀ C₀ K c : ℝ} (hr0 : r ≤ 0) (hB : 0 ≤ B)
    (hdisk : ∀ (w : Word) (s : Side), w.ready → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) →
      ∀ x : ℂ, x.im = bankCoord s → (∀ z ∈ Ico 0 (2 * Real.exp x.re), r ≤ w.cum s z) →
        ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k w).real {c | enters c (ball x h)} ≤ C₀ * h ^ a₀)
    (hlow : ∀ {k : ℝ} {w : Word} {s : Side} {Φ : SphereMap} {W : Set Sph} {r L : ℝ},
      ordinary k → w.ready → Zp Φ → 0 < r → 0 ≤ L → Reg Φ s W r →
      (∀ x ∈ Sclosed, x.im = bankCoord s.opp → logPoint x ∈ W → Φ (logPoint x) ∈ lowC r →
        ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k w).real {c | enters c (ball x h)} ≤ C₀ * h ^ a₀) →
      (chordal k w).real {c | ∃ p ∈ c.trace, p ∈ W ∧ Φ p ∈ lowC (Real.exp (-L) * r)} ≤
        K * Real.exp (-c * L)) {w : Word} {X ρ L : ℝ} (hw : w.ready)
    (hb : ∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) (hρ : 0 < ρ) (hX : 40 * ρ ≤ X)
    (hall : ∀ σ : Side, ∀ z ∈ Ico 0 X, r ≤ w.cum σ z) (hL1 : 1 ≤ L) {a : Stage} (hF : Facts w a)
    (hG : a ∈ GSt) {T : ℝ≥0} (hT0 : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hlt : ∀ s < T, ‖a.η s‖ < ρ) (hTn : ‖a.η T‖ = ρ) (him : 0 < (a.η T).im)
    (hv : (a.reword w T).ready) :
    (chordal k (a.reword w T)).real {c : Curve | ∃ p ∈ c.trace, p ∈ closure half ∧
      a.zipChart T p ∈ pt '' ball (0 : ℂ) (Real.exp (-L) * ρ)} ≤ 2 * K * Real.exp (-c * (L - 1)) := by
  have hX0 : 0 ≤ X := by linarith
  have hP := N8_2Fin.Pre.of_facts hF
  have hle : ∀ t ≤ T, a.η t ∈ closedBall (0 : ℂ) ρ := fun t ht => by
    rw [mem_closedBall_zero_iff]
    rcases ht.lt_or_eq with h | h
    · exact (hlt t h).le
    · rw [h, hTn]
  obtain ⟨hZ, hZ0, hZp, hZp', -, hZt⟩ := zp_stage hG hT0 hTl
  have hz0 : a.η T ≠ 0 := fun h => by rw [h] at him; simp at him
  obtain ⟨V, hV, hcov⟩ := exists_regs hZ hZp'
    (hZt (fun s hs e => hs.ne (hP.inj ((ENNReal.coe_lt_coe.2 hs).trans hTl) hTl e)) him)
    hZ0 hZp hz0 (way_range hG hT0 hTl hρ hle hTn him) (r := ρ / 2) (by rw [hTn]; linarith)
  have hd : Drv a.toDrive.realDriver T := ⟨contRD hG, zeroRD hG, by exact_mod_cast hT0⟩
  have hWb : ∀ u ∈ Icc (0 : ℝ) T, |a.toDrive.realDriver u| ≤ 5 * ρ := fun u hu =>
    N8_3Fin.abs_driver_le hG.1 hG.2.1 hG.2.2 hρ hTl.le hlt (s := u.toNNReal)
      (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have hT2 := N5_4Fin.time_le_of_trace hG.1 hG.2.1 hG.2.2 hTl hρ hle
  have hvw : a.reword w T = N7_3Fin.pushed w a.toDrive.realDriver T := N8_2Fin.reword_lt hF hTl
  have hvP := prob_chordal hk hv
  have hside : ∀ σ : Side, (chordal k (a.reword w T)).real {c | ∃ p ∈ c.trace, p ∈ V σ ∧
      a.zipChart T p ∈ lowC (Real.exp (-(L - 1)) * (ρ / 2))} ≤ K * Real.exp (-c * (L - 1)) := by
    intro σ
    obtain ⟨hl1, hl2⟩ := loc_bounds hd hρ hT2 hWb σ
    obtain ⟨hc1, hc2⟩ := cum_bounds hw.1 hd hB hb σ
    refine hlow hk hv hZ (by positivity) (by linarith) (hV σ).1 fun x _ hx _ hxl h hh => ?_
    rw [N9_3Fin.opp_opp] at hx
    refine hdisk _ σ hv (fun σ' z _ => ?_) x hx (fun z hz => ?_) h hh
    · rw [hvw]; exact (cum_bounds hw.1 hd hB hb σ').1 z
    · rw [hvw]
      refine hc2 r X (X - 5 * ρ) hr0 hX0 (hall σ) (hl2 X hX0) z ?_
      have := bank_low hP hT0 hρ hl1 hx hxl
      linarith [hz.2]
  have hsub : {c : Curve | ∃ p ∈ c.trace, p ∈ closure half ∧ a.zipChart T p ∈
      pt '' ball (0 : ℂ) (Real.exp (-L) * ρ)} ⊆
      {c | ∃ p ∈ c.trace, p ∈ V .left ∧ a.zipChart T p ∈ lowC (Real.exp (-(L - 1)) * (ρ / 2))} ∪
      {c | ∃ p ∈ c.trace, p ∈ V .right ∧ a.zipChart T p ∈ lowC (Real.exp (-(L - 1)) * (ρ / 2))} := by
    rintro c ⟨p, hp, hpc, z, hz, hze⟩
    have h1 : Real.exp (-L) * ρ ≤ Real.exp (-(L - 1)) * (ρ / 2) := by
      have h2 : Real.exp (-(L - 1)) = Real.exp (-L) * Real.exp 1 := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.add_one_le_exp (1 : ℝ)
      have h4 := Real.exp_pos (-L)
      rw [h2]
      nlinarith [mul_pos h4 hρ]
    have h5 : a.zipChart T p ∈ lowC (Real.exp (-(L - 1)) * (ρ / 2)) := by
      rw [← hze]
      exact mem_lowC.2 ((mem_ball_zero_iff.1 hz).le.trans h1)
    have h6 : Real.exp (-(L - 1)) * (ρ / 2) ≤ ρ / 2 := by
      have : Real.exp (-(L - 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    rcases hcov .left p hpc (lowC_mono h6 h5) with h7 | h7
    · exact Or.inl ⟨p, hp, h7, h5⟩
    · exact Or.inr ⟨p, hp, h7, h5⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hside .left, hside .right]

/-- **No return.** -/
theorem no_return {k : ℝ} (hk : ordinary k) {r₀ B : ℝ} (hr₀ : -2 < r₀) (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {X ρ L : ℝ}, w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) → 0 < ρ →
      40 * ρ ≤ X → (∀ z ∈ Ico 0 X, r₀ ≤ w.cum s z) → 0 ≤ L →
      stageLaw k w (Back ρ (Real.exp (-L) * ρ)) ≤ ENNReal.ofReal (K * Real.exp (-c * L)) := by
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hav0 : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  set r := min r₀ (avoid k) with hr
  have hr2 : -2 < r := lt_min hr₀ hav
  have hr0 : r ≤ 0 := (min_le_right _ _).trans hav0
  obtain ⟨a₀, C₀, ha₀, hC₀, hdisk⟩ := disk_gen hk hr2 hB
  obtain ⟨K, c, hK, hc, hlow⟩ := low_of_disk a₀ C₀ ha₀ hC₀
  refine ⟨2 * K * Real.exp c + Real.exp c, c, by positivity, hc,
    fun {w s X ρ L} hw hopp hb hρ hX hin hL => ?_⟩
  have hprob := isProbabilityMeasure_stageLaw' hk.1 hw.1
  have h2 : 0 ≤ 2 * K * Real.exp c * Real.exp (-c * L) := by positivity
  have h3 : 0 ≤ Real.exp c * Real.exp (-c * L) := by positivity
  by_cases hL1 : L < 1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.exp c * Real.exp (-c * L) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    linarith [add_mul (2 * K * Real.exp c) (Real.exp c) (Real.exp (-c * L))]
  push Not at hL1
  have hS := exitS_valid ρ
  have hpos : ∀ a ∈ ES (exitS ρ), 0 < Tm (exitS ρ) a := fun a ha => (exit_spec hρ ha).1
  have hall : ∀ σ : Side, ∀ z ∈ Ico 0 X, r ≤ w.cum σ z := by
    intro σ z hz
    rcases side_cases σ s with h | h
    · rw [h]; exact (min_le_left _ _).trans (hin z hz)
    · rw [h]; exact (min_le_right _ _).trans (hopp z hz.1)
  have hnr : ∀ σ : Side, ∀ᵐ a ∂stageLaw k w, realPt (σ.sign * ρ) ∉ a.path.trace := fun σ => by
    have h1 := no_real hk hr2 hB (s := σ) hw hb hρ
      (fun z hz => hall σ z ⟨hz.1, by linarith [hz.2]⟩)
    exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h1
  refine restart_open hk hw hS hpos (OnePoint.isOpenMap_coe _ isOpen_ball) ?_
  filter_upwards [N8_2Fin.ae_stage hk hw, hnr .left, hnr .right,
    ae_ready_at hk hw (measurable_Tm hS) (measurableSet_ES hS) (fun a ha => (ES_spec hS ha).1)]
    with a hF hn1 hn2 hrdy haE
  obtain ⟨hT0, hlt, hTn⟩ := exit_spec hρ haE
  have hTl := (ES_spec hS haE).1
  have hG := Gd.gst haE.1
  have him : 0 < (a.η (Tm (exitS ρ) a)).im := by
    refine lt_of_le_of_ne (hG.1.2.1 _ hTl.le) fun h => ?_
    set z := a.η (Tm (exitS ρ) a) with hz
    have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    have h2 : |z.re| = ρ := by
      rw [← hTn]; conv_rhs => rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have h3 : realPt z.re ∈ a.path.trace := by
      show pt _ ∈ _
      rw [← h1]; exact N4_5Q.mem_finiteTrace hG.1 _
    rcases abs_choice z.re with h4 | h4
    · rw [h2] at h4
      rw [show Side.right.sign * ρ = z.re by rw [h4]; exact one_mul _] at hn2
      exact hn2 h3
    · rw [h2] at h4
      rw [show Side.left.sign * ρ = z.re by rw [h4]; simp [Side.sign]] at hn1
      exact hn1 h3
  have hvP := prob_chordal hk (hrdy haE)
  have h := stage_bound hk hr0 hB hdisk hlow hw hb hρ hX hall hL1 hF hG hT0 hTl hlt hTn him (hrdy haE)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (a.reword w (Tm (exitS ρ) a))) _)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have h1 : Real.exp (-c * (L - 1)) = Real.exp c * Real.exp (-c * L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  linarith [add_mul (2 * K * Real.exp c) (Real.exp c) (Real.exp (-c * L))]

end IGBlueprint.Lib.N10_7Fin
