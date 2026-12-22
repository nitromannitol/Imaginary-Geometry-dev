import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_6FinMiss
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.S10LastData

/-!
# Node 10.6, part E: many marks near two points against two marks

`tv_two`: a chord whose left marks lie within `b` of `-x` and whose right marks lie within `b` of
`y` has nearly the law of the chord with the two total weights at `-x` and `y`, if `x`, `y` and
`x + y` are comparable and `x + y ≥ b √R`. Off two small half discs this is node 6.1, and the
chord with two marks rarely meets them by node 10.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3 IGBlueprint.Lib.N6_3Fin

/-! ### Words with marks off the tip -/

theorem ready_of_off {w : Word} (hw : w.ordered) (hL : ∀ m ∈ w.left, m.1 ≠ 0)
    (hR : ∀ m ∈ w.right, m.1 ≠ 0) : w.ready := by
  refine ⟨hw, fun h => ?_⟩
  have e1 : ∀ i, w.xL i ≠ 0 := fun i => hL _ (List.get_mem _ _)
  have e2 : ∀ i, w.xR i ≠ 0 := fun i => hR _ (List.get_mem _ _)
  unfold InteractingSLE.ForceWord.ThresholdCondition at h
  rcases h with h | h
  · rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (e1 i)] at h
    norm_num at h
  · rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (e2 i)] at h
    norm_num at h

theorem cum_near {w : Word} {s : Side} {z : ℝ} (h : ∀ m ∈ w.atSide s, z < |m.1|) :
    w.cum s z = 0 := by
  unfold Word.cum
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.2 (h _ (List.get_mem _ _)))

theorem cum_far {w : Word} {s : Side} {z : ℝ} (h : ∀ m ∈ w.atSide s, |m.1| ≤ z) :
    w.cum s z = w.total s := by
  unfold Word.cum Word.total
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (h _ (List.get_mem _ _))

theorem total_left {w : Word} {l r : List ℝ} (h : w.hasWeights l r) : w.total .left = l.sum :=
  sum_ρL h

theorem total_right {w : Word} {l r : List ℝ} (h : w.hasWeights l r) : w.total .right = r.sum :=
  N10_5.sum_ρR h

theorem limited_of {w : Word} {l r : List ℝ} (h : w.hasWeights l r) {n : ℕ} {B : ℝ}
    (hn : l.length + r.length ≤ n) (hB : absSum l + absSum r ≤ B) : w.limited n B := by
  have h1 : ∀ (l : List ℝ), ∀ x ∈ l, |x| ≤ absSum l := by
    intro l x hx
    unfold absSum
    exact List.single_le_sum (by simp) _ (List.mem_map_of_mem hx)
  have h2 : ∀ l : List ℝ, 0 ≤ absSum l := fun l => List.sum_nonneg (by simp)
  refine ⟨by rw [← h.1, ← h.2, List.length_map, List.length_map] at hn; exact hn, ?_⟩
  rintro (_ | _) m hm
  · have := h1 l m.2 (h.1 ▸ List.mem_map_of_mem hm)
    linarith [h2 r]
  · have := h1 r m.2 (h.2 ▸ List.mem_map_of_mem hm)
    linarith [h2 l]

/-! ### Words with two marks -/

variable {L₀ R₀ x y : ℝ}

theorem two_weights (L₀ R₀ x y : ℝ) : (Word.two L₀ R₀ x y).hasWeights [L₀] [R₀] := ⟨rfl, rfl⟩

theorem two_ordered (hx : 0 < x) (hy : 0 < y) : (Word.two L₀ R₀ x y).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · rw [Subsingleton.elim (α := Fin 1) i j]
  · rw [Subsingleton.elim (α := Fin 1) i 0]; show -x ≤ 0; linarith
  · rw [Subsingleton.elim (α := Fin 1) i j]
  · rw [Subsingleton.elim (α := Fin 1) i 0]; exact hy.le

theorem two_ready (hx : 0 < x) (hy : 0 < y) : (Word.two L₀ R₀ x y).ready := by
  refine ready_of_off (two_ordered hx hy) (fun m hm => ?_) fun m hm => ?_
  · rw [List.mem_singleton.1 hm]; exact neg_ne_zero.2 hx.ne'
  · rw [List.mem_singleton.1 hm]; exact hy.ne'

theorem two_swap : (Word.two L₀ R₀ x y).swap = Word.two R₀ L₀ y x := by
  simp [Word.two, Word.swap]

theorem two_cum_left (hx : 0 < x) (z : ℝ) :
    (Word.two L₀ R₀ x y).cum .left z = if x ≤ z then L₀ else 0 := by
  have : (Word.two L₀ R₀ x y).cum .left z = ∑ i : Fin 1, if |-x| ≤ z then L₀ else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  rw [this, Fin.sum_univ_one, abs_neg, abs_of_pos hx]

theorem two_cum_right (hy : 0 < y) (z : ℝ) :
    (Word.two L₀ R₀ x y).cum .right z = if y ≤ z then R₀ else 0 := by
  have : (Word.two L₀ R₀ x y).cum .right z = ∑ i : Fin 1, if |y| ≤ z then R₀ else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  rw [this, Fin.sum_univ_one, abs_of_pos hy]

/-- **The chord with two marks rarely comes close to one of them.** -/
theorem cap_two {k : ℝ} (hk : ordinary k) (hL : -2 < L₀) (hR : -2 < R₀) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y → ∀ h ∈ Ioo (0 : ℝ) (1 / 8),
      chordal k (.two L₀ R₀ x y) {c | (c.finiteTrace ∩ Metric.ball (y : ℂ) (h * y)).Nonempty} ≤
          ENNReal.ofReal (C * h ^ a) ∧
      chordal k (.two L₀ R₀ x y)
          {c | (c.finiteTrace ∩ Metric.ball ((-x : ℝ) : ℂ) (h * x)).Nonempty} ≤
          ENNReal.ofReal (C * h ^ a) := by
  have key : ∀ L₀ R₀ : ℝ, -2 < L₀ → -2 < R₀ → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ∀ h ∈ Ioo (0 : ℝ) (1 / 8), chordal k (.two L₀ R₀ x y)
        {c | (c.finiteTrace ∩ Metric.ball (y : ℂ) (h * y)).Nonempty} ≤
          ENNReal.ofReal (C * h ^ a) := by
    intro L₀ R₀ hL hR
    obtain ⟨a, C, ha, hC, hcap⟩ := N10_1.cap_estimate k (max 0 L₀) (min 0 R₀) (min 0 R₀) hk
      (le_max_left _ _) (lt_min (by norm_num) hR)
    refine ⟨a, C, ha, hC, fun x y hx hy h hh => ?_⟩
    have h1 := hcap (.two L₀ R₀ x y) (two_ready hx hy)
      (fun z _ => by
        rw [two_cum_left hx]; split_ifs
        exacts [le_max_right _ _, le_max_left _ _]) y hy
      (fun z _ => by
        rw [two_cum_right hy]; split_ifs
        exacts [min_le_right _ _, min_le_left _ _])
      (fun z _ => by
        rw [two_cum_right hy]; split_ifs
        exacts [min_le_right _ _, min_le_left _ _]) h hh
    have := StageLaw.isProbabilityMeasure_chordal hk.1 (two_ordered (L₀ := L₀) (R₀ := R₀) hx hy)
    have e : N9_2.approaches y h =
        {c | (c.finiteTrace ∩ Metric.ball (y : ℂ) (h * y)).Nonempty} := by
      unfold N9_2.approaches; rw [abs_of_pos hy]
    rw [e] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h1
  obtain ⟨a₁, C₁, ha₁, hC₁, h₁⟩ := key L₀ R₀ hL hR
  obtain ⟨a₂, C₂, ha₂, hC₂, h₂⟩ := key R₀ L₀ hR hL
  have hmon : ∀ a C h : ℝ, 0 < C → h ∈ Ioo (0 : ℝ) (1 / 8) → min 1 (min a₁ a₂) ≤ a → C ≤ C₁ + C₂ →
      ENNReal.ofReal (C * h ^ a) ≤ ENNReal.ofReal ((C₁ + C₂) * h ^ min 1 (min a₁ a₂)) := by
    intro a C h hC hh ha hCC
    refine ENNReal.ofReal_le_ofReal (mul_le_mul hCC ?_ (Real.rpow_nonneg hh.1.le _) (by linarith))
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 (by linarith [hh.2]) ha
  refine ⟨min 1 (min a₁ a₂), C₁ + C₂, lt_min one_pos (lt_min ha₁ ha₂), min_le_left _ _,
    by linarith, fun x y hx hy h hh => ⟨?_, ?_⟩⟩
  · exact (h₁ x y hx hy h hh).trans (hmon _ _ _ hC₁ hh
      ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  · refine le_trans ?_ ((h₂ y x hy hx h hh).trans (hmon _ _ _ hC₂ hh
      ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)))
    rw [← two_swap (L₀ := L₀) (R₀ := R₀) (x := x) (y := y),
      chordal_swap hk.1 (two_ordered hx hy)]
    refine (measure_mono ?_).trans (Measure.le_map_apply (measurable_cmap iso_mirror).aemeasurable _)
    rintro c ⟨z, hz, hzb⟩
    refine ⟨-(star z), ?_, ?_⟩
    · show pt (-(star z)) ∈ (cmap iso_mirror c).trace
      rw [← mirror_pt, ← map_eq_cmap iso_mirror, N7_1C.trace_map _ iso_mirror.continuous]
      exact ⟨pt z, hz, rfl⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hzb ⊢
      have e : -(star z) - (x : ℂ) = -star (z - ((-x : ℝ) : ℂ)) := by
        simp
        ring
      rw [e, norm_neg, norm_star]
      exact hzb

/-! ### The comparison -/

theorem le_of_compl {p q e : ℝ≥0∞} (hp : p ≤ 1) (h : 1 ≤ 1 - p + e + q) : p ≤ q + e := by
  have h1 : 1 + p ≤ 1 + (q + e) := by
    calc 1 + p ≤ 1 - p + e + q + p := add_le_add h le_rfl
      _ = (1 - p + p) + (q + e) := by ring
      _ = 1 + (q + e) := by rw [tsub_add_cancel_of_le hp]
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h1

theorem abs_sum_le_absSum (l : List ℝ) : |l.sum| ≤ absSum l := by
  induction l with
  | nil => simp [absSum]
  | cons a l ih =>
    have e : absSum (a :: l) = |a| + absSum l := by simp [absSum]
    rw [e, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Marks near `-x` and `y` against two marks at `-x` and `y`.** -/
theorem tv_two {k : ℝ} (hk : ordinary k) {l r : List ℝ} (hl : -2 < l.sum) (hr : -2 < r.sum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w : Word, w.hasWeights l r → w.ordered →
      ∀ b R x y : ℝ, 0 < b → 2 ≤ R → b * Real.sqrt R ≤ x + y → ε * (x + y) ≤ x →
        ε * (x + y) ≤ y → (∀ m ∈ w.left, |m.1 + x| ≤ b) → (∀ m ∈ w.right, |m.1 - y| ≤ b) →
        ∀ A, MeasurableSet A → chordal k w A ≤
          chordal k (.two l.sum r.sum x y) A + ENNReal.ofReal (C * R ^ (-c)) := by
  obtain ⟨a, C₂, ha, ha1, hC₂, hcap⟩ := cap_two hk hl hr
  obtain ⟨C₁, hC₁, htv⟩ := N8_1Fin.tv_step hk.1 (l.length + r.length + 2)
    (absSum l + absSum r + 1) (by have := absSum_nonneg l; have := absSum_nonneg r; linarith)
  set t₀ : ℝ := min (1 / 32) (ε / 4) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (by norm_num) (by linarith)
  refine ⟨C₁ / ε + 4 * C₂ + 1 / t₀, a / 4, by positivity, by positivity,
    fun w hw hwo b R x y hb hR hG hx hy hL hRt A hA => ?_⟩
  have hR0 : 0 < R := by linarith
  set t : ℝ := R ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hR0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hRt' : R ^ (-(a / 4)) = t ^ a := by
    rw [ht, ← Real.rpow_mul hR0.le]; congr 1; ring
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht0 _
  have hta1 : t ≤ t ^ a := by
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ha1
  have hsq : Real.sqrt R * t ^ 2 = 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, Real.sqrt_eq_rpow, ← Real.rpow_add hR0]
    norm_num
  have hpw : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hwo
  rw [hRt']
  rcases lt_or_ge t₀ t with hbig | hsmall
  · refine le_trans (prob_le_one.trans ?_) le_add_self
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ 1 / t₀ * t ^ a := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ht₀0]
      linarith
    have h2 : 0 ≤ (C₁ / ε + 4 * C₂) * t ^ a := by positivity
    linarith [add_mul (C₁ / ε + 4 * C₂) (1 / t₀) (t ^ a)]
  have h32 : t ≤ 1 / 32 := hsmall.trans (min_le_left _ _)
  have hε4 : t ≤ ε / 4 := hsmall.trans (min_le_right _ _)
  set G : ℝ := x + y with hGd
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
  have hG0 : 0 < G := (mul_pos hb hsR).trans_le hG
  have hx0 : 0 < x := (mul_pos hε hG0).trans_le hx
  have hy0 : 0 < y := (mul_pos hε hG0).trans_le hy
  have hbt : b ≤ G * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hG (sq_nonneg t)
    rwa [mul_assoc, hsq, mul_one] at this
  set ϱ : ℝ := t * (ε * G) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hϱx : ϱ ≤ t * x := mul_le_mul_of_nonneg_left hx ht0.le
  have hϱy : ϱ ≤ t * y := mul_le_mul_of_nonneg_left hy ht0.le
  have htx : t * x ≤ 1 / 32 * x := mul_le_mul_of_nonneg_right h32 hx0.le
  have hty : t * y ≤ 1 / 32 * y := mul_le_mul_of_nonneg_right h32 hy0.le
  have hbδ : b ≤ t / ε * ϱ := by
    refine hbt.trans (le_of_eq ?_)
    rw [hϱ]; field_simp
  have hbϱ : b ≤ ϱ := by
    refine hbδ.trans (mul_le_of_le_one_left hϱ0.le ?_)
    rw [div_le_one hε]; linarith
  set v : Word := .two l.sum r.sum x y with hv
  have hvo : v.ordered := two_ordered hx0 hy0
  have hpv : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hvo
  set K : Boxes := ⟨2, ![-x, y], ![ϱ, ϱ]⟩ with hK
  have hKv : K.valid := by
    constructor
    · intro i
      fin_cases i
      · refine ⟨hϱ0, ?_⟩
        show ϱ < |-x|
        rw [abs_neg, abs_of_pos hx0]; linarith
      · refine ⟨hϱ0, ?_⟩
        show ϱ < |y|
        rw [abs_of_pos hy0]; linarith
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · show ϱ + ϱ < |-x - y|
        rw [show -x - y = -(x + y) by ring, abs_neg, abs_of_pos hG0]; linarith
      · show ϱ + ϱ < |y - -x|
        rw [show y - -x = x + y by ring, abs_of_pos hG0]; linarith
  -- positions of the marks
  have hLm : ∀ m ∈ w.left, -x - b ≤ m.1 ∧ m.1 ≤ -x + b := fun m hm => by
    have := abs_le.1 (hL m hm); constructor <;> linarith
  have hRm : ∀ m ∈ w.right, y - b ≤ m.1 ∧ m.1 ≤ y + b := fun m hm => by
    have := abs_le.1 (hRt m hm); constructor <;> linarith
  have hwr : w.ready := ready_of_off hwo (fun m hm => ne_of_lt (by linarith [(hLm m hm).2]))
    fun m hm => ne_of_gt (by linarith [(hRm m hm).1])
  have hconf : ∀ u : Word, (∀ i, |u.xL i + x| ≤ b) → (∀ i, |u.xR i - y| ≤ b) →
      K.confined u (t / ε) := by
    intro u huL huR z hz i hi
    fin_cases i
    · have hi' : |z - -x| ≤ ϱ := hi
      show |z - -x| ≤ t / ε * ϱ
      refine le_trans ?_ hbδ
      rcases hz with h0 | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [h0, zero_sub, neg_neg, abs_of_pos hx0] at hi'; linarith
      · rw [sub_neg_eq_add]; exact huL j
      · have h1 := (abs_le.1 (huR j)).1
        have h2 := (abs_le.1 hi').2
        linarith
    · have hi' : |z - y| ≤ ϱ := hi
      show |z - y| ≤ t / ε * ϱ
      refine le_trans ?_ hbδ
      rcases hz with h0 | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [h0, zero_sub, abs_neg, abs_of_pos hy0] at hi'; linarith
      · have h1 := (abs_le.1 (huL j)).2
        have h2 := (abs_le.1 hi').1
        linarith
      · exact huR j
  have hcomp : K.comparison w v (t / ε) := by
    refine ⟨hKv, by positivity, by rw [div_le_iff₀ hε]; linarith, hwr, two_ready hx0 hy0,
      hconf w (fun i => hL _ (List.get_mem _ _)) (fun i => hRt _ (List.get_mem _ _)),
      hconf v (fun i => ?_) (fun i => ?_), fun s => ?_, fun s z hz hzU => ?_⟩
    · rw [Subsingleton.elim (α := Fin 1) i 0]
      show |-x + x| ≤ b
      simpa using hb.le
    · rw [Subsingleton.elim (α := Fin 1) i 0]
      show |y - y| ≤ b
      simpa using hb.le
    · cases s
      · rw [cum_near fun m hm => abs_pos.2 (ne_of_lt (by linarith [(hLm m hm).2])),
          two_cum_left hx0, ite_eq_right (not_le.2 hx0)]
      · rw [cum_near fun m hm => abs_pos.2 (ne_of_gt (by linarith [(hRm m hm).1])),
          two_cum_right hy0, ite_eq_right (not_le.2 hy0)]
    · have hzU' : ∀ i, ¬ |z - K.x i| ≤ K.r i := fun i hi => hzU ⟨N2_9.realPt_mem_closure_half z, by
        exact OnePoint.coe_ne_infty _, i, by
          show ‖((z : ℝ) : ℂ) - ((K.x i : ℝ) : ℂ)‖ ≤ K.r i
          rw [← Complex.ofReal_sub, Complex.norm_real]; exact hi⟩
      cases s
      · have hz0 : z < 0 := by have : 0 < -1 * z := hz; linarith
        have h1 : ¬ |z - -x| ≤ ϱ := hzU' 0
        rw [two_cum_left hx0, abs_of_neg hz0]
        split_ifs with hxz
        · rw [cum_far fun m hm => ?_, total_left hw]
          have h2 := hLm m hm
          rw [abs_of_neg (by linarith)]
          by_contra h3
          exact h1 (abs_le.2 ⟨by linarith, by linarith⟩)
        · refine cum_near fun m hm => ?_
          have h2 := hLm m hm
          rw [abs_of_neg (by linarith)]
          by_contra h3
          exact h1 (abs_le.2 ⟨by linarith, by linarith⟩)
      · have hz0 : 0 < z := by have : 0 < 1 * z := hz; linarith
        have h1 : ¬ |z - y| ≤ ϱ := hzU' 1
        rw [two_cum_right hy0, abs_of_pos hz0]
        split_ifs with hyz
        · rw [cum_far fun m hm => ?_, total_right hw]
          have h2 := hRm m hm
          rw [abs_of_pos (by linarith)]
          by_contra h3
          exact h1 (abs_le.2 ⟨by linarith, by linarith⟩)
        · refine cum_near fun m hm => ?_
          have h2 := hRm m hm
          rw [abs_of_pos (by linarith)]
          by_contra h3
          exact h1 (abs_le.2 ⟨by linarith, by linarith⟩)
  -- the two chords on chords missing the discs
  have hMm : MeasurableSet (Miss K.union) := N6_3Fin.measurableSet_miss (N6_1.isClosed_union K)
  have hlw := limited_of hw (n := l.length + r.length + 2) (B := absSum l + absSum r + 1)
    (by omega) (by linarith)
  have hlv : v.limited (l.length + r.length + 2) (absSum l + absSum r + 1) := by
    have h1 : ∀ l : List ℝ, |l.sum| ≤ absSum l := abs_sum_le_absSum
    refine ⟨by show 1 + 1 ≤ _; omega, ?_⟩
    rintro (_ | _) m hm
    · rw [List.mem_singleton.1 hm]
      show |l.sum| ≤ _
      linarith [h1 l, absSum_nonneg r]
    · rw [List.mem_singleton.1 hm]
      show |r.sum| ≤ _
      linarith [h1 r, absSum_nonneg l]
  have hstep : chordal k v (Aᶜ ∩ Miss K.union) ≤ chordal k w (Aᶜ ∩ Miss K.union) +
      ENNReal.ofReal (C₁ * (t / ε)) := by
    refine htv K v w _ ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.2.1, hcomp.2.2.2.1,
      hcomp.2.2.2.2.2.2.1, hcomp.2.2.2.2.2.1, fun s => (hcomp.2.2.2.2.2.2.2.1 s).symm,
      fun s z h1 h2 => (hcomp.2.2.2.2.2.2.2.2 s z h1 h2).symm⟩ hlv hlw _ (hA.compl.inter hMm)
      inter_subset_right
  have h2t : 2 * t ∈ Ioo (0 : ℝ) (1 / 8) := ⟨by positivity, by linarith⟩
  obtain ⟨hc1, hc2⟩ := hcap x y hx0 hy0 (2 * t) h2t
  have hmiss : chordal k v (Miss K.union)ᶜ ≤ ENNReal.ofReal (4 * C₂ * t ^ a) := by
    have hsub : (Miss K.union)ᶜ ⊆
        {c | (c.finiteTrace ∩ Metric.ball (y : ℂ) (2 * t * y)).Nonempty} ∪
        {c | (c.finiteTrace ∩ Metric.ball ((-x : ℝ) : ℂ) (2 * t * x)).Nonempty} := by
      intro c hc
      obtain ⟨p, hp, -, hp0, i, hi⟩ := Set.not_disjoint_iff.1 hc
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp0
      fin_cases i
      · refine Or.inr ⟨z, hp, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hi' : ‖z - ((-x : ℝ) : ℂ)‖ ≤ ϱ := hi
        have := mul_pos ht0 hx0
        linarith
      · refine Or.inl ⟨z, hp, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hi' : ‖z - ((y : ℝ) : ℂ)‖ ≤ ϱ := hi
        have := mul_pos ht0 hy0
        linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hc1 hc2).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (2 * t) ^ a ≤ 2 * t ^ a := by
      rw [Real.mul_rpow (by norm_num) ht0.le]
      refine mul_le_mul_of_nonneg_right ?_ hta.le
      calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
        _ = 2 := Real.rpow_one 2
    have := mul_le_mul_of_nonneg_left h2 hC₂.le
    linarith
  -- complements
  have hcompl : chordal k v Aᶜ ≤ chordal k w Aᶜ +
      ENNReal.ofReal ((C₁ / ε + 4 * C₂ + 1 / t₀) * t ^ a) := by
    have h1 : chordal k v Aᶜ ≤ chordal k v (Aᶜ ∩ Miss K.union) + chordal k v (Miss K.union)ᶜ :=
      (measure_mono fun c hc => by
        by_cases h : c ∈ Miss K.union
        exacts [Or.inl ⟨hc, h⟩, Or.inr h]).trans (measure_union_le _ _)
    refine h1.trans ((add_le_add (hstep.trans (add_le_add
      (measure_mono inter_subset_left) le_rfl)) hmiss).trans ?_)
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h2 : C₁ * (t / ε) ≤ C₁ / ε * t ^ a := by
      rw [show C₁ * (t / ε) = C₁ / ε * t by ring]
      exact mul_le_mul_of_nonneg_left hta1 (by positivity)
    have h3 : 0 ≤ 1 / t₀ * t ^ a := by positivity
    linarith [add_mul (C₁ / ε + 4 * C₂) (1 / t₀) (t ^ a), add_mul (C₁ / ε) (4 * C₂) (t ^ a)]
  rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA] at hcompl
  have e1 := tsub_le_iff_right.1 hcompl
  exact le_of_compl prob_le_one e1

end IGBlueprint.Lib.N10_6Fin
