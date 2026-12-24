import IGBlueprint.Lib.N34_5FinAngLoc
import IGBlueprint.Lib.N34_1

/-!
# Node 34.5: `AngleStep`

`angleStep`: the marks `v i` extend to a continuous function at all levels, which solves the equation off the collisions and has locally
bounded variation.

A line through a point below the mark `v j` stays below the earlier mark `v i`, and a line above stays above (`mark_near`). So the marks
near one level cannot be near two different values (`mark_lim`), and near an interior value they have the slope of the field (`mark_slope`).
At a collision the lines move away from the driver, which gives the monotonicity for `n34_1_of_local_monotone`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib

variable {ι : Type} {w : ℝ → ℝ} {s v : ι → ℝ}

theorem mark_near (hw : Continuous w) (hO : Ordered w s v) {t₀ x₀ : ℝ} (h₀ : x₀ ∈ Ioo (w t₀ - 2 * π) (w t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ i j, |s i - t₀| ≤ c → |s j - t₀| ≤ c → s i ≤ s j → ∀ x, |x - x₀| ≤ c →
      (x < v j → x ≤ v i + (bf (w t₀ - x₀) + ε) * (s j - s i)) ∧ (v j < x → v i + (bf (w t₀ - x₀) - ε) * (s j - s i) ≤ x) := by
  obtain ⟨c, hc, h⟩ := flow_near hw h₀ hε
  refine ⟨c, hc, fun i j hi hj hij x hx => ?_⟩
  obtain ⟨θ, hθ, h1, h2⟩ := h _ _ x hi hj hij hx
  have h3 := abs_le.1 h2
  rw [h1] at h3
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have := (hO.lo i j θ hij hθ (by rwa [h1])).1
    linarith [h3.2]
  · have := (hO.hi i j θ hij hθ (by rwa [h1])).1
    linarith [h3.1]

theorem near_mark {t c : ℝ} (hc : 0 < c) : ∀ᶠ i in comap s (𝓝 t), |s i - t| ≤ c :=
  tendsto_comap.eventually (closedBall_mem_nhds t hc)

theorem mark_lim (hw : Continuous w) (hb : ∀ i, v i ∈ Ioo (w (s i) - 2 * π) (w (s i))) (hO : Ordered w s v) (t : ℝ) :
    ∃ y, Tendsto v (comap s (𝓝 t)) (𝓝 y) := by
  have hws : Tendsto (fun i => w (s i)) (comap s (𝓝 t)) (𝓝 (w t)) := (hw.tendsto t).comp tendsto_comap
  refine tendsto_of_no_upcrossings dense_univ ?_ ?_ ?_
  · rintro a - b - hab ⟨h1, h2⟩
    have ha : w t - 2 * π ≤ a := by
      by_contra h
      push Not at h
      refine h1 ?_
      filter_upwards [hws.eventually (lt_mem_nhds (show a + 2 * π < w t by linarith))] with i hi
      linarith [(hb i).1]
    have hb' : b ≤ w t := by
      by_contra h
      push Not at h
      refine h2 ?_
      filter_upwards [hws.eventually (gt_mem_nhds h)] with i hi
      linarith [(hb i).2]
    obtain ⟨x, hx⟩ : ∃ x, x = (a + b) / 2 := ⟨_, rfl⟩
    obtain ⟨c, hc, h⟩ := mark_near hw hO (t₀ := t) (x₀ := x) ⟨by linarith, by linarith⟩ one_pos
    obtain ⟨B, hB⟩ : ∃ B, B = bf (w t - x) := ⟨_, rfl⟩
    rw [← hB] at h
    obtain ⟨d, hd, hdc, hdB⟩ : ∃ d > 0, d ≤ c ∧ (|B| + 1) * (2 * d) ≤ (b - a) / 2 := by
      have h3 : 0 < |B| + 1 := by positivity
      have h4 : 0 < (b - a) / 2 / (2 * (|B| + 1)) := div_pos (by linarith) (by positivity)
      refine ⟨min c ((b - a) / 2 / (2 * (|B| + 1))), lt_min hc h4, min_le_left _ _, ?_⟩
      have := min_le_right c ((b - a) / 2 / (2 * (|B| + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨i, hi, hi'⟩ := (h1.and_eventually (near_mark hd)).exists
    obtain ⟨j, hj, hj'⟩ := (h2.and_eventually (near_mark hd)).exists
    have hx0 : |x - x| ≤ c := by rw [sub_self, abs_zero]; exact hc.le
    have key : ∀ p q, |p - t| ≤ d → |q - t| ≤ d → p ≤ q → (B + 1) * (q - p) ≤ (b - a) / 2 ∧ -((b - a) / 2) ≤ (B - 1) * (q - p) :=
      fun p q hp hq hpq => by
        have h5 : q - p ≤ 2 * d := by linarith [(abs_le.1 hp).1, (abs_le.1 hq).2]
        have h6 : (|B| + 1) * (q - p) ≤ (b - a) / 2 := (mul_le_mul_of_nonneg_left h5 (by positivity)).trans hdB
        have h7 : 0 ≤ q - p := by linarith
        constructor <;> nlinarith [le_abs_self B, neg_abs_le B]
    rcases le_total (s i) (s j) with hij | hij
    · have h3 := (h i j (hi'.trans hdc) (hj'.trans hdc) hij x hx0).1 (by linarith)
      linarith [(key _ _ hi' hj' hij).1]
    · have h3 := (h j i (hj'.trans hdc) (hi'.trans hdc) hij x hx0).2 (by linarith)
      linarith [(key _ _ hj' hi' hij).2]
  · refine ⟨w t + 1, eventually_map.2 ?_⟩
    filter_upwards [hws.eventually (gt_mem_nhds (show w t < w t + 1 by linarith))] with i hi
    linarith [(hb i).2]
  · refine ⟨w t - 1 - 2 * π, eventually_map.2 ?_⟩
    filter_upwards [hws.eventually (lt_mem_nhds (show w t - 1 < w t by linarith))] with i hi
    show w t - 1 - 2 * π ≤ v i
    linarith [(hb i).1]

/-- Near an interior value the marks have the slope of the field. -/
theorem mark_slope (hw : Continuous w) (hO : Ordered w s v) {t₀ x₀ : ℝ} (h₀ : x₀ ∈ Ioo (w t₀ - 2 * π) (w t₀))
    (hl : Tendsto v (comap s (𝓝 t₀)) (𝓝 x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ i j, |s i - t₀| ≤ c → |s j - t₀| ≤ c → |v j - v i - bf (w t₀ - x₀) * (s j - s i)| ≤ ε * |s j - s i| := by
  obtain ⟨c, hc, h⟩ := mark_near hw hO h₀ hε
  obtain ⟨U, hU, hUs⟩ := mem_comap.1 (hl.eventually (closedBall_mem_nhds x₀ (half_pos hc)))
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.1 hU
  have hv : ∀ i, |s i - t₀| ≤ d / 2 → |v i - x₀| ≤ c / 2 := fun i hi => by
    have : v i ∈ closedBall x₀ (c / 2) := hUs (hdU (mem_ball.2 (by rw [Real.dist_eq]; linarith)))
    simpa [Real.dist_eq] using this
  have key : ∀ i j, |s i - t₀| ≤ min c (d / 2) → |s j - t₀| ≤ min c (d / 2) → s i ≤ s j →
      |v j - v i - bf (w t₀ - x₀) * (s j - s i)| ≤ ε * |s j - s i| := fun i j hi hj hij => by
    have h1 := h i j (hi.trans (min_le_left _ _)) (hj.trans (min_le_left _ _)) hij
    have h2 := abs_le.1 (hv j (hj.trans (min_le_right _ _)))
    have h3 : v j ≤ v i + (bf (w t₀ - x₀) + ε) * (s j - s i) := by
      refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
      have h4 := (h1 (max x (v j - c / 2)) (by
        rw [abs_le]
        exact ⟨by linarith [le_max_right x (v j - c / 2)], by linarith [max_lt hx (show v j - c / 2 < v j by linarith)]⟩)).1
          (max_lt hx (by linarith))
      exact (le_max_left _ _).trans h4
    have h3' : v i + (bf (w t₀ - x₀) - ε) * (s j - s i) ≤ v j := by
      refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
      have h4 := (h1 (min x (v j + c / 2)) (by
        rw [abs_le]
        exact ⟨by linarith [lt_min hx (show v j < v j + c / 2 by linarith)], by linarith [min_le_right x (v j + c / 2)]⟩)).2
          (lt_min hx (by linarith))
      exact h4.trans (min_le_left _ _)
    rw [abs_of_nonneg (sub_nonneg.2 hij), abs_le]
    constructor <;> linarith
  refine ⟨min c (d / 2), by positivity, fun i j hi hj => ?_⟩
  rcases le_total (s i) (s j) with hij | hij
  · exact key i j hi hj hij
  · have := key j i hj hi hij
    rw [abs_sub_comm (s j), ← abs_neg]
    refine le_trans (le_of_eq ?_) this
    congr 1
    ring

/-- Near a collision with the driver the marks move to the left. -/
theorem mark_left (hw : Continuous w) (hO : Ordered w s v) {u : ℝ} (hl : Tendsto v (comap s (𝓝 u)) (𝓝 (w u))) :
    ∃ c > 0, ∀ i j, |s i - u| ≤ c → |s j - u| ≤ c → s i ≤ s j → v j ≤ v i := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc, h⟩ := flow_near hw (t₀ := u) (x₀ := w u - π / 4) ⟨by linarith, by linarith⟩ one_pos
  obtain ⟨U, hU, hUs⟩ := mem_comap.1 (hl.eventually (lt_mem_nhds (show w u - π / 8 < w u by linarith)))
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hw.continuousAt.preimage_mem_nhds (ball_mem_nhds (w u) (show 0 < π / 8 by positivity))))
  refine ⟨min c (d / 2), by positivity, fun i j hi hj hij => ?_⟩
  have hin : ∀ q ∈ Icc (s i) (s j), q ∈ ball u d := fun q hq => by
    have h1 := abs_le.1 (hi.trans (min_le_right _ _))
    have h2 := abs_le.1 (hj.trans (min_le_right _ _))
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  have hwn : ∀ q ∈ Icc (s i) (s j), |w q - w u| < π / 8 := fun q hq => (hdU (hin q hq)).2
  have hjm : s j ∈ Icc (s i) (s j) := ⟨hij, le_rfl⟩
  have hvj : w u - π / 8 < v j := hUs (hdU (hin _ hjm)).1
  obtain ⟨θ, hθ, h1, -⟩ := h (s i) (s j) (w u - π / 4) (hi.trans (min_le_left _ _)) (hj.trans (min_le_left _ _)) hij
    (by rw [sub_self, abs_zero]; exact hc.le)
  have hlow := (hO.lo i j θ hij hθ (by rw [h1]; linarith)).2
  rw [h1] at hlow
  refine le_of_forall_lt_imp_le_of_dense fun x hx => (le_max_left x (w u - π / 4)).trans ?_
  have hx' : max x (w u - π / 4) < v j := max_lt hx (by linarith)
  obtain ⟨θ', hθ', h2⟩ := hlow _ ⟨le_max_right _ _, hx'⟩
  have h3 := (hO.lo i j θ' hij hθ' (by rwa [h2])).1
  have h4 := flow_left hij hθ'.1 hw.continuousOn hθ'.2.1 hθ'.2.2 (fun q hq => by
    have h5 := abs_lt.1 (hwn q hq)
    have h6 := abs_lt.1 (hwn _ hjm)
    rw [abs_le]; constructor <;> linarith) (by
      rw [h2]
      linarith [le_max_right x (w u - π / 4), (abs_lt.1 (hwn _ hjm)).2])
  rw [h2] at h4
  exact h4.trans h3

/-- Near a collision with the lower copy of the driver the marks move to the right. -/
theorem mark_right (hw : Continuous w) (hO : Ordered w s v) {u : ℝ} (hl : Tendsto v (comap s (𝓝 u)) (𝓝 (w u - 2 * π))) :
    ∃ c > 0, ∀ i j, |s i - u| ≤ c → |s j - u| ≤ c → s i ≤ s j → v i ≤ v j := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc, h⟩ := flow_near hw (t₀ := u) (x₀ := w u - 2 * π + π / 4) ⟨by linarith, by linarith⟩ one_pos
  obtain ⟨U, hU, hUs⟩ := mem_comap.1 (hl.eventually (gt_mem_nhds (show w u - 2 * π < w u - 2 * π + π / 8 by linarith)))
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hw.continuousAt.preimage_mem_nhds (ball_mem_nhds (w u) (show 0 < π / 8 by positivity))))
  refine ⟨min c (d / 2), by positivity, fun i j hi hj hij => ?_⟩
  have hin : ∀ q ∈ Icc (s i) (s j), q ∈ ball u d := fun q hq => by
    have h1 := abs_le.1 (hi.trans (min_le_right _ _))
    have h2 := abs_le.1 (hj.trans (min_le_right _ _))
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  have hwn : ∀ q ∈ Icc (s i) (s j), |w q - w u| < π / 8 := fun q hq => (hdU (hin q hq)).2
  have hjm : s j ∈ Icc (s i) (s j) := ⟨hij, le_rfl⟩
  have hvj : v j < w u - 2 * π + π / 8 := hUs (hdU (hin _ hjm)).1
  obtain ⟨θ, hθ, h1, -⟩ := h (s i) (s j) (w u - 2 * π + π / 4) (hi.trans (min_le_left _ _)) (hj.trans (min_le_left _ _)) hij
    (by rw [sub_self, abs_zero]; exact hc.le)
  have hhi := (hO.hi i j θ hij hθ (by rw [h1]; linarith)).2
  rw [h1] at hhi
  refine le_of_forall_gt_imp_ge_of_dense fun x hx => le_trans ?_ (min_le_left x (w u - 2 * π + π / 4))
  have hx' : v j < min x (w u - 2 * π + π / 4) := lt_min hx (by linarith)
  obtain ⟨θ', hθ', h2⟩ := hhi _ ⟨hx', min_le_right _ _⟩
  have h3 := (hO.hi i j θ' hij hθ' (by rwa [h2])).1
  have h4 := flow_right hij hθ'.1 hw.continuousOn hθ'.2.1 hθ'.2.2 (fun q hq => by
    have h5 := abs_lt.1 (hwn q hq)
    have h6 := abs_lt.1 (hwn _ hjm)
    rw [abs_le]; constructor <;> linarith) (by
      rw [h2]
      linarith [min_le_right x (w u - 2 * π + π / 4), (abs_lt.1 (hwn _ hjm)).1])
  rw [h2] at h4
  exact h3.trans h4

/-- **The second lift.** -/
theorem angleStep : AngleStep := by
  intro ι w s v hw hd hb hO
  have hft : fullTurn = 2 * π := by unfold fullTurn; ring
  choose V hV using mark_lim hw hb hO
  have hne : ∀ t, (comap s (𝓝 t)).NeBot := fun t => comap_neBot_iff.2 fun N hN => by
    obtain ⟨_, hx, i, rfl⟩ := mem_closure_iff_nhds.1 (hd t) N hN
    exact ⟨i, hx⟩
  have hs : ∀ i, V (s i) = v i := fun i => by
    have h1 : pure i ≤ comap s (𝓝 (s i)) := pure_le_iff.2 fun N ⟨M, hM, hMN⟩ => hMN (mem_of_mem_nhds hM : s i ∈ M)
    exact tendsto_nhds_unique ((hV (s i)).mono_left h1) (tendsto_pure_nhds v i)
  have hc : Continuous V := by
    refine Metric.continuous_iff.2 fun t ε hε => ?_
    obtain ⟨U, hU, hUs⟩ := mem_comap.1 ((hV t).eventually (closedBall_mem_nhds (V t) (half_pos hε)))
    obtain ⟨d, hd', hdU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨d, hd', fun t' ht' => ?_⟩
    have := hne t'
    have h1 : V t' ∈ closedBall (V t) (ε / 2) := isClosed_closedBall.mem_of_tendsto (hV t') (by
      filter_upwards [preimage_mem_comap (isOpen_ball.mem_nhds (mem_ball.2 ht'))] with i hi using hUs (hdU hi))
    linarith [mem_closedBall.1 h1]
  have hws : ∀ t, Tendsto (fun i => w (s i)) (comap s (𝓝 t)) (𝓝 (w t)) := fun t => (hw.tendsto t).comp tendsto_comap
  have hode : separatorODE univ w V := by
    refine ⟨hw.continuousOn, hc.continuousOn, fun t _ => ⟨?_, fun ht => ?_⟩⟩
    · have := hne t
      rw [hft]
      exact isClosed_Icc.mem_of_tendsto ((hws t).sub (hV t))
        (Eventually.of_forall fun i => ⟨by linarith [(hb i).2], by linarith [(hb i).1]⟩)
    · rw [hft] at ht
      have h0 : V t ∈ Ioo (w t - 2 * π) (w t) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      show HasDerivWithinAt V (bf (w t - V t)) univ t
      rw [hasDerivWithinAt_univ, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨c, hc', h⟩ := mark_slope hw hO h0 (hV t) hε
      filter_upwards [ball_mem_nhds t hc'] with t' ht'
      have := hne t
      have := hne t'
      have hp : Tendsto (Prod.fst : ι × ι → ι) (comap s (𝓝 t) ×ˢ comap s (𝓝 t')) (comap s (𝓝 t)) := tendsto_fst
      have hq : Tendsto (Prod.snd : ι × ι → ι) (comap s (𝓝 t) ×ˢ comap s (𝓝 t')) (comap s (𝓝 t')) := tendsto_snd
      have hs1 : Tendsto (fun p : ι × ι => s p.2 - s p.1) (comap s (𝓝 t) ×ˢ comap s (𝓝 t')) (𝓝 (t' - t)) :=
        (tendsto_comap.comp hq).sub (tendsto_comap.comp hp)
      have hl := le_of_tendsto_of_tendsto ((((hV t').comp hq).sub ((hV t).comp hp)).sub (hs1.const_mul (bf (w t - V t)))).abs
        (hs1.abs.const_mul ε) (by
          filter_upwards [hp.eventually (near_mark hc'), hq.eventually (preimage_mem_comap (isOpen_ball.mem_nhds ht'))] with p h1 h2
          exact h p.1 p.2 h1 (mem_ball.1 h2).le)
      rw [smul_eq_mul, mul_comm (t' - t), Real.norm_eq_abs, Real.norm_eq_abs]
      exact hl
  refine ⟨V, hs, hode, n34_1_of_local_monotone univ w V ordConnected_univ hode (range s) (subset_univ _) (fun t _ => hd t) ?_⟩
  intro u _ e he
  cases e with
  | left =>
    have h1 : V u = w u := by
      have : w u - V u = 0 := by simpa [Side.select] using he
      linarith
    obtain ⟨c, hc', h⟩ := mark_left hw hO (h1 ▸ hV u)
    refine ⟨closedBall u c, closedBall_mem_nhds u hc', ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩ _ ⟨⟨j, rfl⟩, hj⟩ hij
    have := h i j hi hj hij.le
    rw [hs, hs]
    show 0 ≤ (-1 : ℝ) * (v j - v i)
    linarith
  | right =>
    have h1 : V u = w u - 2 * π := by
      have : w u - V u = 2 * π := by simpa [Side.select, hft] using he
      linarith
    obtain ⟨c, hc', h⟩ := mark_right hw hO (h1 ▸ hV u)
    refine ⟨closedBall u c, closedBall_mem_nhds u hc', ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩ _ ⟨⟨j, rfl⟩, hj⟩ hij
    have := h i j hi hj hij.le
    rw [hs, hs]
    show 0 ≤ (1 : ℝ) * (v j - v i)
    linarith

end IGBlueprint.Lib.N34_5Fin
