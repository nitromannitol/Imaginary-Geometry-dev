import IGBlueprint.Meetings
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1LineArg
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 29.7: the branch integer of a chart and a line through its two vertices

A chart `f` sends the closed upper half plane without `0` to the closed cell. A line enters the
cell through the image of `0`. The difference between the normalized secant argument of the line,
the turn of the chart and the secant argument in the chart is a multiple of `2π` which does not
depend on the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_7

open IGBlueprint Lib.N29_1

/-- The closed upper half plane without the origin. -/
def chartDom : Set ℂ := closure H \ {0}

theorem mem_chartDom {w : ℂ} : w ∈ chartDom ↔ 0 ≤ w.im ∧ w ≠ 0 := by
  have : closure H = {z : ℂ | 0 ≤ z.im} := by
    have h : H = {z : ℂ | 0 < z.im} := rfl
    rw [h, Complex.closure_setOfPred_lt_im]
  rw [chartDom, this]
  rfl

/-- The argument with values in `(-π/2, 3π/2]`. -/
def alpha (ζ : ℂ) : ℝ := (ζ * -Complex.I).arg + π / 2

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_alpha {ζ : ℂ} (hζ : ζ ≠ 0) : ArgOf (alpha ζ) ζ := by
  have h1 : ζ * -Complex.I ≠ 0 := mul_ne_zero hζ (neg_ne_zero.2 Complex.I_ne_zero)
  have h2 : ArgOf (π / 2) Complex.I := by
    refine ⟨Complex.I_ne_zero, ?_⟩
    rw [Complex.norm_I, cis]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, one_mul]
  have h := Lib.N27_3.argOf_mul (argOf_arg h1) h2
  have e : ζ * -Complex.I * Complex.I = ζ := by
    rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  rwa [e] at h

theorem continuousAt_alpha {ζ : ℂ} (him : 0 ≤ ζ.im) (hζ : ζ ≠ 0) : ContinuousAt alpha ζ := by
  have h : ζ * -Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases him.lt_or_eq with h | h
    · left; simpa using h
    · right
      have hre : ζ.re ≠ 0 := fun hr => hζ (Complex.ext hr h.symm)
      simpa using hre
  exact ((Complex.continuousAt_arg h).comp (f := fun y : ℂ => y * -Complex.I)
    (continuousAt_id.mul continuousAt_const)).add continuousAt_const

theorem alpha_of_pos {x : ℝ} (hx : 0 < x) : alpha (x : ℂ) = 0 := by
  rw [alpha, Complex.arg_real_mul _ hx, Complex.arg_neg_I]
  ring

theorem alpha_of_neg {x : ℝ} (hx : x < 0) : alpha (x : ℂ) = π := by
  have e : (x : ℂ) * -Complex.I = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [alpha, e, Complex.arg_real_mul _ (neg_pos.2 hx), Complex.arg_I]
  ring

theorem isPreconnected_half_disc {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.ball (0 : ℂ) δ ∩ chartDom) := by
  have hs : Convex ℝ {ζ : ℂ | ζ.re < Real.log δ ∧ 0 ≤ ζ.im ∧ ζ.im ≤ π} :=
    (convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  have e : Complex.exp '' {ζ : ℂ | ζ.re < Real.log δ ∧ 0 ≤ ζ.im ∧ ζ.im ≤ π} =
      Metric.ball (0 : ℂ) δ ∩ chartDom := by
    ext w
    constructor
    · rintro ⟨ζ, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, mem_chartDom.2 ⟨?_, Complex.exp_ne_zero _⟩⟩
      · rw [mem_ball_zero_iff, Complex.norm_exp]
        exact (Real.lt_log_iff_exp_lt hδ).1 h1
      · rw [Complex.exp_im]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h2 h3)
    · rintro ⟨hw, hc⟩
      obtain ⟨him, h0⟩ := mem_chartDom.1 hc
      refine ⟨Complex.log w, ⟨?_, ?_, ?_⟩, Complex.exp_log h0⟩
      · rw [Complex.log_re]
        exact Real.log_lt_log (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 hw)
      · rw [Complex.log_im]
        exact Complex.arg_nonneg_iff.2 him
      · rw [Complex.log_im]
        exact Complex.arg_le_pi _
  rw [← e]
  exact hs.isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem isPreconnected_chartDom : IsPreconnected chartDom := by
  have hs : Convex ℝ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ π} :=
    (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)
  have e : Complex.exp '' {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ π} = chartDom := by
    ext w
    constructor
    · rintro ⟨ζ, ⟨h2, h3⟩, rfl⟩
      refine mem_chartDom.2 ⟨?_, Complex.exp_ne_zero _⟩
      rw [Complex.exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h2 h3)
    · intro hc
      obtain ⟨him, h0⟩ := mem_chartDom.1 hc
      refine ⟨Complex.log w, ⟨?_, ?_⟩, Complex.exp_log h0⟩
      · rw [Complex.log_im]
        exact Complex.arg_nonneg_iff.2 him
      · rw [Complex.log_im]
        exact Complex.arg_le_pi _
  rw [← e]
  exact hs.isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- Near the entry the turn of the chart is determined by the arguments, up to one constant. -/
theorem entry_const {turn : ℂ → ℂ → ℝ} {f : ℂ → ℂ} {Φ : ℂ → ℝ} {Q : ℂ → ℂ → ℂ}
    (hturn : PairLift chartDom f turn) (hΦ : ContinuousOn Φ chartDom)
    (hQ : ∀ w₀ ∈ chartDom, ∀ᶠ p in (𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀),
      0 < (Q p.1 p.2).re ∧
      ContinuousWithinAt (Function.uncurry Q) (chartDom ×ˢ chartDom) p ∧
      ArgOf (Φ p.2 + (Q p.1 p.2).arg) (f p.2 - f p.1)) :
    ∃ c : ℝ, ∀ w ∈ chartDom, ∀ᶠ z in 𝓝[chartDom] (0 : ℂ),
      turn z w + alpha (w - z) - Φ w - (Q z w).arg = c := by
  set k : ℂ → ℂ → ℝ := fun z w => turn z w + alpha (w - z) - Φ w - (Q z w).arg with hk
  -- local constancy on a product of half discs
  have hloc : ∀ w₀ ∈ chartDom, ∃ δ > 0, ∃ d : ℝ,
      ∀ z ∈ Metric.ball (0 : ℂ) δ ∩ chartDom, ∀ w ∈ Metric.ball w₀ δ ∩ chartDom, k z w = d := by
    intro w₀ hw₀
    obtain ⟨hw₀i, hw₀0⟩ := mem_chartDom.1 hw₀
    obtain ⟨p1, h1, p2, h2, h12⟩ := eventually_prod_iff.1 (hQ w₀ hw₀)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set δ := min (min δ₁ δ₂) (‖w₀‖ / 4) with hδdef
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (div_pos (norm_pos_iff.2 hw₀0) (by norm_num))
    have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₂' : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ4 : δ ≤ ‖w₀‖ / 4 := min_le_right _ _
    set Z := Metric.ball (0 : ℂ) δ ∩ chartDom
    set W := Metric.ball w₀ δ ∩ chartDom
    have hfar : ∀ z ∈ Z, ∀ w ∈ W, z ≠ w ∧ (w - z) * -Complex.I ∈ Complex.slitPlane := by
      intro z hz w hw
      have hz' : ‖z‖ < δ := mem_ball_zero_iff.1 hz.1
      have hw' : ‖w - w₀‖ < δ := mem_ball_iff_norm.1 hw.1
      have hwn : ‖w₀‖ - δ < ‖w‖ := by
        have := norm_sub_norm_le w₀ w
        rw [norm_sub_rev] at this
        linarith
      have h3 : 3 * δ < ‖w‖ := by linarith
      refine ⟨fun h => by rw [h] at hz'; linarith, ?_⟩
      rw [Complex.mem_slitPlane_iff]
      by_contra hc
      rw [not_or, not_lt, not_not] at hc
      obtain ⟨hr, him⟩ := hc
      have hr' : w.im - z.im ≤ 0 := by simpa using hr
      have him' : w.re - z.re = 0 := by
        have : -(w.re - z.re) = 0 := by simpa using him
        linarith
      have hwi := (mem_chartDom.1 hw.2).1
      have e1 : |w.re| ≤ ‖z‖ := by
        rw [show w.re = z.re by linarith]
        exact Complex.abs_re_le_norm z
      have e2 : |w.im| ≤ ‖z‖ := by
        rw [abs_of_nonneg hwi]
        exact le_trans (by linarith) ((le_abs_self _).trans (Complex.abs_im_le_norm z))
      have := Complex.norm_le_abs_re_add_abs_im w
      linarith
    have hprop : ∀ z ∈ Z, ∀ w ∈ W,
        0 < (Q z w).re ∧ ContinuousWithinAt (Function.uncurry Q) (chartDom ×ˢ chartDom) (z, w) ∧
          ArgOf (Φ w + (Q z w).arg) (f w - f z) := fun z hz w hw =>
      h12 (hb₁ ⟨Metric.ball_subset_ball hδ₁' hz.1, hz.2⟩)
        (hb₂ ⟨Metric.ball_subset_ball hδ₂' hw.1, hw.2⟩)
    have hS : IsPreconnected (Z ×ˢ W) := by
      refine (isPreconnected_half_disc hδ).prod ?_
      have : Convex ℝ W := by
        have e : W = Metric.ball w₀ δ ∩ {w : ℂ | 0 ≤ w.im} := by
          ext w
          constructor
          · exact fun h => ⟨h.1, (mem_chartDom.1 h.2).1⟩
          · intro h
            refine ⟨h.1, mem_chartDom.2 ⟨h.2, fun h0 => ?_⟩⟩
            have := h.1
            rw [h0, Metric.mem_ball, dist_zero_left] at this
            linarith [norm_nonneg w₀]
        rw [e]
        exact (convex_ball _ _).inter (convex_halfSpace_im_ge _)
      exact this.isPreconnected
    have hZW : Z ×ˢ W ⊆ {q : ℂ × ℂ | q.1 ∈ chartDom ∧ q.2 ∈ chartDom ∧ q.1 ≠ q.2} :=
      fun q hq => ⟨hq.1.2, hq.2.2, (hfar q.1 hq.1 q.2 hq.2).1⟩
    have ha : ContinuousOn (fun q : ℂ × ℂ => turn q.1 q.2 + alpha (q.2 - q.1)) (Z ×ˢ W) := by
      refine (hturn.1.mono hZW).add fun q hq => ?_
      refine ContinuousAt.continuousWithinAt ?_
      have h := (hfar q.1 hq.1 q.2 hq.2).2
      have hc : ContinuousAt (fun q : ℂ × ℂ => ((q.2 - q.1) * -Complex.I)) q :=
        (continuousAt_snd.sub continuousAt_fst).mul continuousAt_const
      exact ((Complex.continuousAt_arg h).comp
        (f := fun q : ℂ × ℂ => (q.2 - q.1) * -Complex.I) hc).add continuousAt_const
    have hb : ContinuousOn (fun q : ℂ × ℂ => Φ q.2 + (Q q.1 q.2).arg) (Z ×ˢ W) := by
      refine (hΦ.comp continuousOn_snd fun q hq => hq.2.2).add fun q hq => ?_
      have h := hprop q.1 hq.1 q.2 hq.2
      have h1 : ContinuousWithinAt (Function.uncurry Q) (Z ×ˢ W) q :=
        h.2.1.mono (Set.prod_mono inter_subset_right inter_subset_right)
      exact Filter.Tendsto.comp
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h.1))).tendsto h1
    have harg : ∀ q ∈ Z ×ˢ W,
        ArgOf (turn q.1 q.2 + alpha (q.2 - q.1)) (f q.2 - f q.1) ∧
          ArgOf (Φ q.2 + (Q q.1 q.2).arg) (f q.2 - f q.1) := by
      intro q hq
      have hne := (hfar q.1 hq.1 q.2 hq.2).1
      refine ⟨?_, (hprop q.1 hq.1 q.2 hq.2).2.2⟩
      have h := Lib.N27_3.argOf_mul (hturn.2 q.1 hq.1.2 q.2 hq.2.2 hne).1
        (argOf_alpha (sub_ne_zero.2 hne.symm))
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h
    have hz₁ : ∃ z₁, z₁ ∈ Z := by
      refine ⟨((δ / 2 : ℝ) : ℂ), ?_, mem_chartDom.2 ⟨by simp, ?_⟩⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · exact_mod_cast (half_pos hδ).ne'
    obtain ⟨z₁, hz₁⟩ := hz₁
    have hw₁ : w₀ ∈ W := ⟨Metric.mem_ball_self hδ, hw₀⟩
    refine ⟨δ, hδ, k z₁ w₀, fun z hz w hw => ?_⟩
    have h := arg_lifts_sub_const hS ha hb harg (s := (z, w)) (t := (z₁, w₀))
      ⟨hz, hw⟩ ⟨hz₁, hw₁⟩
    simp only [hk]
    linarith
  -- the constant of a point, and its local constancy
  have hev : ∀ w ∈ chartDom, ∃ d : ℝ, ∀ᶠ z in 𝓝[chartDom] (0 : ℂ), k z w = d := by
    intro w hw
    obtain ⟨δ, hδ, d, h⟩ := hloc w hw
    refine ⟨d, ?_⟩
    filter_upwards [inter_mem_nhdsWithin chartDom (Metric.ball_mem_nhds (0 : ℂ) hδ)] with z hz
    exact h z ⟨hz.2, hz.1⟩ w ⟨Metric.mem_ball_self hδ, hw⟩
  choose! c hc using hev
  have hne : (𝓝[chartDom] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    refine ⟨((ε / 2 : ℝ) : ℂ), mem_chartDom.2 ⟨by simp, by exact_mod_cast (half_pos hε).ne'⟩, ?_⟩
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hcc : ContinuousOn c chartDom := by
    intro w₀ hw₀
    obtain ⟨δ, hδ, d, h⟩ := hloc w₀ hw₀
    have hcd : ∀ w ∈ Metric.ball w₀ δ ∩ chartDom, c w = d := by
      intro w hw
      have h1 : ∀ᶠ z in 𝓝[chartDom] (0 : ℂ), c w = d := by
        filter_upwards [hc w hw.2,
          inter_mem_nhdsWithin chartDom (Metric.ball_mem_nhds (0 : ℂ) hδ)] with z h2 hz
        rw [← h2]
        exact h z ⟨hz.2, hz.1⟩ w hw
      exact h1.exists.choose_spec
    refine (continuousWithinAt_const (b := d)).congr_of_eventuallyEq ?_
      (hcd w₀ ⟨Metric.mem_ball_self hδ, hw₀⟩)
    filter_upwards [inter_mem_nhdsWithin chartDom (Metric.ball_mem_nhds w₀ hδ)] with w hw
    exact hcd w ⟨hw.2, hw.1⟩
  have hdisc : ∀ x ∈ chartDom, ∀ y ∈ chartDom, c x = c y := by
    intro x hx y hy
    have hint : ∀ w ∈ chartDom, ∃ n : ℤ, c w - c x = n * fullTurn := by
      intro w hw
      have hz : ∀ᶠ z in 𝓝[chartDom] (0 : ℂ), ∃ n : ℤ, c w - c x = n * fullTurn := by
        have hne0 : ∀ u ∈ chartDom, ∀ᶠ z in 𝓝[chartDom] (0 : ℂ),
            ∃ n : ℤ, k z u = n * fullTurn := by
          intro u hu
          have hu0 := (mem_chartDom.1 hu).2
          have h1 : ∀ᶠ z in 𝓝[chartDom] (0 : ℂ), z ≠ u := by
            refine eventually_nhdsWithin_of_eventually_nhds ?_
            exact eventually_ne_nhds (Ne.symm hu0)
          obtain ⟨p1, hp1, p2, hp2, h12⟩ := eventually_prod_iff.1 (hQ u hu)
          have hpu : p2 u := hp2.self_of_nhdsWithin hu
          filter_upwards [h1, hp1, self_mem_nhdsWithin] with z hzu hz1 hzK
          have hb := (h12 hz1 hpu).2.2
          have ha := Lib.N27_3.argOf_mul (hturn.2 z hzK u hu hzu).1
            (argOf_alpha (sub_ne_zero.2 hzu.symm))
          rw [div_mul_cancel₀ _ (sub_ne_zero.2 hzu.symm)] at ha
          obtain ⟨n, hn⟩ := Lib.N27_3.argOf_sub ha hb
          exact ⟨n, by simp only [hk]; linarith⟩
        filter_upwards [hne0 w hw, hne0 x hx, hc w hw, hc x hx] with z ⟨n, hn⟩ ⟨m, hm⟩ e1 e2
        exact ⟨n - m, by push_cast; rw [← e1, ← e2, hn, hm]; ring⟩
      exact hz.exists.choose_spec
    have h := connected_turn_constant (U := chartDom) (d := fun w => c w - c x)
      isPreconnected_chartDom (hcc.sub continuousOn_const) hint hx hy
    linarith
  have hI : Complex.I ∈ chartDom := mem_chartDom.2 ⟨by simp, Complex.I_ne_zero⟩
  refine ⟨c Complex.I, fun w hw => ?_⟩
  filter_upwards [hc w hw] with z hz
  exact hz.trans (hdisc w hw _ hI)

/-! ## The past of a line -/

/-- The normalized lift of `arg (y - v s)` along the past `s ≤ σ`. -/
def PastLift (v : ℝ → ℂ) (σ : ℝ) (y : ℂ) (B : ℝ → ℝ) : Prop :=
  ContinuousOn B (Iic σ) ∧ (∀ s ≤ σ, ArgOf (B s) (y - v s)) ∧
    ∀ᶠ s in atBot, B s = (y - v s).arg

theorem past_unique {v : ℝ → ℂ} {σ : ℝ} {y : ℂ} {B B' : ℝ → ℝ}
    (h : PastLift v σ y B) (h' : PastLift v σ y B') : B σ = B' σ := by
  obtain ⟨s, hs, hs', hsσ⟩ := (h.2.2.and (h'.2.2.and (eventually_le_atBot σ))).exists
  exact Lib.N5_3LiftBase.arg_lifts_eqOn (f := fun s => y - v s) (isPreconnected_Iic) h.1 h'.1 h.2.1 h'.2.1
    hsσ (hs.trans hs'.symm) (self_mem_Iic)

theorem past_dist {v : ℝ → ℂ} (hv : ProperLine v) (σ : ℝ) {y : ℂ} (hy : y ∉ v '' Iic σ) :
    ∃ d > 0, ∀ s ≤ σ, d ≤ ‖y - v s‖ := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hv.lo.eventually (eventually_lt_atBot (y.re - 1)))
  obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := min N σ) (b := σ)).exists_isMinOn
    (nonempty_Icc.2 (min_le_right _ _)) (f := fun s => ‖y - v s‖)
    (continuous_const.sub hv.cont).norm.continuousOn
  have hu0 : 0 < ‖y - v u‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hy ⟨u, hu.2, h.symm⟩)
  refine ⟨min 1 ‖y - v u‖, lt_min one_pos hu0, fun s hs => ?_⟩
  rcases le_or_gt (min N σ) s with h | h
  · exact (min_le_right _ _).trans (hmin ⟨h, hs⟩)
  · have hsN : s ≤ N := (h.trans_le (min_le_left _ _)).le
    have h1 : (v s).re < y.re - 1 := hN s hsN
    have h2 : 1 ≤ (y - v s).re := by rw [Complex.sub_re]; linarith
    exact (min_le_left _ _).trans (h2.trans (Complex.re_le_norm _))

theorem exists_pastLift {v : ℝ → ℂ} (hv : ProperLine v) (σ : ℝ) {y : ℂ}
    (hy : y ∉ v '' Iic σ) : ∃ B, PastLift v σ y B := by
  have hne : ∀ s ∈ Iic σ, y - v s ≠ 0 := fun s hs h =>
    hy ⟨s, hs, (sub_eq_zero.1 h).symm⟩
  obtain ⟨B, hB, -, harg⟩ :=
    Lib.N5_3LiftBase.exists_arg_lift_convex (convex_Iic σ)
    (f := fun s => y - v s) (continuous_const.sub hv.cont).continuousOn hne
    (self_mem_Iic) (argOf_arg (hne σ self_mem_Iic))
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hv.lo.eventually (eventually_lt_atBot y.re))
  set M := min N σ
  have hre : ∀ s ∈ Iic M, 0 < (y - v s).re := fun s hs => by
    have : (v s).re < y.re := hN s (le_trans hs (min_le_left _ _))
    rw [Complex.sub_re]
    linarith
  have hsub : Iic M ⊆ Iic σ := Iic_subset_Iic.2 (min_le_right _ _)
  have hc : ContinuousOn (fun s => (y - v s).arg) (Iic M) := fun s hs =>
    ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre s hs)))).comp
      (f := fun s => y - v s) (continuous_const.sub hv.cont).continuousAt).continuousWithinAt
  have h2 : ∀ s ∈ Iic M, ArgOf (B s) (y - v s) ∧ ArgOf ((y - v s).arg) (y - v s) :=
    fun s hs => ⟨harg s (hsub hs), argOf_arg (hne s (hsub hs))⟩
  obtain ⟨n, hn⟩ := Lib.N27_3.argOf_sub (h2 M self_mem_Iic).1 (h2 M self_mem_Iic).2
  refine ⟨fun s => B s + ((-n : ℤ) : ℝ) * fullTurn, hB.add continuousOn_const,
    fun s hs => (argOf_add_int_mul _).2 (harg s hs), ?_⟩
  filter_upwards [eventually_le_atBot M] with s hs
  have h := arg_lifts_sub_const isPreconnected_Iic (hB.mono hsub) hc h2
    (s := s) (t := M) hs self_mem_Iic
  push_cast
  linarith

/-- The argument of `y - v σ` continued along the past of the line. -/
def pastArg (v : ℝ → ℂ) (σ : ℝ) (y : ℂ) : ℝ := Classical.epsilon (PastLift v σ y) σ

theorem pastArg_eq {v : ℝ → ℂ} {σ : ℝ} {y : ℂ} {B : ℝ → ℝ} (h : PastLift v σ y B) :
    pastArg v σ y = B σ :=
  past_unique (Classical.epsilon_spec ⟨B, h⟩) h

theorem argOf_pastArg {v : ℝ → ℂ} (hv : ProperLine v) (σ : ℝ) {y : ℂ}
    (hy : y ∉ v '' Iic σ) : ArgOf (pastArg v σ y) (y - v σ) := by
  obtain ⟨B, hB⟩ := exists_pastLift hv σ hy
  rw [pastArg_eq hB]
  exact hB.2.1 σ le_rfl

theorem pastArg_far {v : ℝ → ℂ} (hv : ProperLine v) (σ : ℝ) {y : ℂ}
    (hy : ∀ s ≤ σ, (v s).re < y.re) : pastArg v σ y = (y - v σ).arg := by
  have hre : ∀ s ≤ σ, 0 < (y - v s).re := fun s hs => by
    have := hy s hs
    rw [Complex.sub_re]
    linarith
  refine pastArg_eq (B := fun s => (y - v s).arg) ⟨fun s hs => ?_, fun s hs => ?_,
    Eventually.of_forall fun s => rfl⟩
  · exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre s hs)))).comp
      (f := fun s => y - v s) (continuous_const.sub hv.cont).continuousAt).continuousWithinAt
  · exact argOf_arg fun h => (hre s hs).ne' (by rw [h]; rfl)

theorem continuousOn_pastArg {v : ℝ → ℂ} (hv : ProperLine v) (σ : ℝ) :
    ContinuousOn (pastArg v σ) (v '' Iic σ)ᶜ := by
  intro y₀ hy₀
  obtain ⟨d, hd, hdist⟩ := past_dist hv σ hy₀
  obtain ⟨B₀, hB₀⟩ := exists_pastLift hv σ hy₀
  have hratio : ∀ y ∈ Metric.ball y₀ (d / 2), ∀ s ≤ σ,
      0 < ((y - v s) / (y₀ - v s)).re ∧ y₀ - v s ≠ 0 := by
    intro y hy s hs
    have h0 : y₀ - v s ≠ 0 := norm_pos_iff.1 (hd.trans_le (hdist s hs))
    refine ⟨?_, h0⟩
    have e : (y - v s) / (y₀ - v s) = 1 + (y - y₀) / (y₀ - v s) := by field_simp; ring
    have h1 : ‖(y - y₀) / (y₀ - v s)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
      exact (mem_ball_iff_norm.1 hy).trans ((half_lt_self hd).trans_le (hdist s hs))
    have h2 := (abs_le.1 (Complex.abs_re_le_norm ((y - y₀) / (y₀ - v s)))).1
    rw [e, Complex.add_re, Complex.one_re]
    linarith
  have heq : ∀ y ∈ Metric.ball y₀ (d / 2),
      pastArg v σ y = pastArg v σ y₀ + ((y - v σ) / (y₀ - v σ)).arg := by
    intro y hy
    have hB : PastLift v σ y (fun s => B₀ s + ((y - v s) / (y₀ - v s)).arg) := by
      refine ⟨hB₀.1.add fun s hs => ?_, fun s hs => ?_, ?_⟩
      · have h := hratio y hy s hs
        have hc : ContinuousAt (fun s => (y - v s) / (y₀ - v s)) s :=
          (continuous_const.sub hv.cont).continuousAt.div
            (continuous_const.sub hv.cont).continuousAt h.2
        exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h.1))).comp
          (f := fun s => (y - v s) / (y₀ - v s)) hc).continuousWithinAt
      · have h := hratio y hy s hs
        have h0 : (y - v s) / (y₀ - v s) ≠ 0 := fun h' => h.1.ne' (by rw [h']; rfl)
        have hm := Lib.N27_3.argOf_mul (hB₀.2.1 s hs) (argOf_arg h0)
        rwa [mul_div_cancel₀ _ h.2] at hm
      · filter_upwards [hB₀.2.2, eventually_le_atBot σ,
          hv.lo.eventually (eventually_lt_atBot (min y.re y₀.re))] with s h1 hs h2
        have h := hratio y hy s hs
        have h0 : (y - v s) / (y₀ - v s) ≠ 0 := fun h' => h.1.ne' (by rw [h']; rfl)
        have hr1 : 0 < (y₀ - v s).re := by
          rw [Complex.sub_re]
          have : (v s).re < y₀.re := lt_of_lt_of_le h2 (min_le_right _ _)
          linarith
        have a1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hr1)
        have a2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h.1)
        rw [abs_lt] at a1 a2
        have hm := Complex.arg_mul h.2 h0
          ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
        rw [mul_div_cancel₀ _ h.2] at hm
        rw [h1, hm]
    rw [pastArg_eq hB, pastArg_eq hB₀]
  refine ContinuousAt.continuousWithinAt ?_
  have h0 : y₀ - v σ ≠ 0 := (hratio y₀ (Metric.mem_ball_self (half_pos hd)) σ le_rfl).2
  have hc : ContinuousAt (fun y => pastArg v σ y₀ + ((y - v σ) / (y₀ - v σ)).arg) y₀ := by
    refine continuousAt_const.add ?_
    have h1 : (y₀ - v σ) / (y₀ - v σ) ∈ Complex.slitPlane := by
      rw [div_self h0]
      exact Complex.one_mem_slitPlane
    exact (Complex.continuousAt_arg h1).comp (f := fun y => (y - v σ) / (y₀ - v σ))
      ((continuousAt_id.sub continuousAt_const).div_const _)
  refine hc.congr ?_
  filter_upwards [Metric.ball_mem_nhds y₀ (half_pos hd)] with y hy using (heq y hy).symm

/-- A normalized secant lift of the line reads the past argument. -/
theorem lift_eq_pastArg {v : ℝ → ℂ} (hv : ProperLine v) {A : ℝ → ℝ → ℝ}
    (hA : liftedSecants univ v A) (hA0 : ∀ t : ℝ, ∀ᶠ s in atBot, A s t = (v t - v s).arg)
    {σ t : ℝ} (ht : σ < t) : A σ t = pastArg v σ (v t) := by
  refine (pastArg_eq (B := fun s => A s t) ⟨?_, fun s hs => ?_, hA0 t⟩).symm
  · exact hA.1.comp (f := fun s => (s, t)) (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hs ht⟩
  · exact hA.2 (s, t) ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hs ht⟩

/-- All lines through the entry point read the same branch on the image of the chart. -/
theorem finite_const {ι : Type*} [Nonempty ι] {v : ι → ℝ → ℂ} {σ : ι → ℝ} {x₀ : ℂ}
    (hv : ∀ i, ProperLine (v i)) (hx : ∀ i, v i (σ i) = x₀)
    {S : Set ℂ} (hS : IsPreconnected S) (hpast : ∀ i, Disjoint S (v i '' Iic (σ i)))
    (hfar : ∃ y ∈ S, ∀ i, ∀ s ≤ σ i, (v i s).re < y.re)
    {f : ℂ → ℂ} (hf : ContinuousOn f chartDom) (hfS : MapsTo f chartDom S)
    {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ chartDom)
    (hΦa : ∀ w ∈ chartDom, ArgOf (Φ w) (f w - x₀)) :
    ∃ κ : ℝ, ∀ i, ∀ w ∈ chartDom, pastArg (v i) (σ i) (f w) = Φ w + κ := by
  have hno : ∀ i, ∀ y ∈ S, y ∉ v i '' Iic (σ i) := fun i y hy =>
    disjoint_left.1 (hpast i) hy
  have hcont : ∀ i, ContinuousOn (pastArg (v i) (σ i)) S := fun i =>
    (continuousOn_pastArg (hv i) (σ i)).mono fun y hy => hno i y hy
  have harg : ∀ i, ∀ y ∈ S, ArgOf (pastArg (v i) (σ i) y) (y - x₀) := fun i y hy => by
    have h := argOf_pastArg (hv i) (σ i) (hno i y hy)
    rwa [hx i] at h
  obtain ⟨y₁, hy₁, hfar⟩ := hfar
  have i₀ : ι := Classical.arbitrary ι
  have hsame : ∀ i, EqOn (pastArg (v i) (σ i)) (pastArg (v i₀) (σ i₀)) S := by
    intro i
    refine Lib.N5_3LiftBase.arg_lifts_eqOn hS (hcont i) (hcont i₀) (harg i) (harg i₀) hy₁ ?_
    have e1 := pastArg_far (hv i) (σ i) (hfar i)
    have e2 := pastArg_far (hv i₀) (σ i₀) (hfar i₀)
    rw [hx i] at e1
    rw [hx i₀] at e2
    exact e1.trans e2.symm
  have hI : Complex.I ∈ chartDom := mem_chartDom.2 ⟨by simp, Complex.I_ne_zero⟩
  have hc : ContinuousOn (fun w => pastArg (v i₀) (σ i₀) (f w)) chartDom :=
    (hcont i₀).comp hf hfS
  refine ⟨pastArg (v i₀) (σ i₀) (f Complex.I) - Φ Complex.I, fun i w hw => ?_⟩
  rw [hsame i (hfS hw)]
  have h := arg_lifts_sub_const isPreconnected_chartDom hc hΦ
    (v := fun w => f w - x₀) (fun u hu => ⟨harg i₀ _ (hfS hu), hΦa u hu⟩) hw hI
  linarith

/-! ## One line in the chart -/

/-- The defect of one line against the turn of the chart is read at the entry. -/
theorem line_const {turn : ℂ → ℂ → ℝ} {f : ℂ → ℂ} {Φ : ℂ → ℝ} {Q : ℂ → ℂ → ℂ} {c : ℝ}
    (hturn : PairLift chartDom f turn)
    (hc : ∀ w ∈ chartDom, ∀ᶠ z in 𝓝[chartDom] (0 : ℂ),
      turn z w + alpha (w - z) - Φ w - (Q z w).arg = c)
    {v : ℝ → ℂ} (hv : ProperLine v) {A : ℝ → ℝ → ℝ} (hA : liftedSecants univ v A)
    {J : Set ℝ} (hJ : Convex ℝ J) {z : ℝ → ℂ} (hzK : MapsTo z J chartDom)
    (hzc : ContinuousOn z J) (hfz : ∀ t ∈ J, f (z t) = v t) {R : ℝ → ℝ → ℝ} (hR : liftedSecants J z R)
    {l : Filter ℝ} [l.NeBot] (hl : ∀ t ∈ J, ∀ᶠ s in l, s ∈ J ∧ s < t)
    (hz0 : Tendsto z l (𝓝[chartDom] 0))
    (hR0 : ∀ t ∈ J, Tendsto (fun s => R s t) l (𝓝 (alpha (z t))))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) {L : ℝ}
    (hL : Tendsto (fun u => A u t - (Q (z u) (z t)).arg) l (𝓝 L)) :
    A s t - turn (z s) (z t) - R s t = L - c - Φ (z t) := by
  set d : ℝ × ℝ → ℝ := fun p => A p.1 p.2 - (turn (z p.1) (z p.2) + R p.1 p.2) with hd
  have hzinj : InjOn z J := fun a ha b hb h =>
    hv.inj (by rw [← hfz a ha, ← hfz b hb, h])
  have hD : Convex ℝ (secantDomain J) := by
    intro x hx y hy a b ha hb hab
    refine ⟨hJ hx.1 hy.1 ha hb hab, hJ hx.2.1 hy.2.1 ha hb hab, ?_⟩
    change a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : 0 < b := by linarith
      simpa [← h] using mul_lt_mul_of_pos_left hy.2.2 hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 h)
        (mul_le_mul_of_nonneg_left hy.2.2.le hb)
  have hdc : ContinuousOn d (secantDomain J) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (secantDomain J) :=
      hA.1.mono fun p hp => ⟨mem_univ _, mem_univ _, hp.2.2⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => turn (z p.1) (z p.2)) (secantDomain J) := by
      refine hturn.1.comp (f := fun p : ℝ × ℝ => (z p.1, z p.2))
        ((hzc.comp continuousOn_fst fun p hp => hp.1).prodMk
          (hzc.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp => ?_
      exact ⟨hzK hp.1, hzK hp.2.1, fun h => hp.2.2.ne (hzinj hp.1 hp.2.1 h)⟩
    exact h1.sub (h2.add hR.1)
  have hint : ∀ p ∈ secantDomain J, ∃ n : ℤ, d p = n * fullTurn := by
    intro p hp
    have hne : z p.1 ≠ z p.2 := fun h => hp.2.2.ne (hzinj hp.1 hp.2.1 h)
    have h1 := hA.2 p ⟨mem_univ _, mem_univ _, hp.2.2⟩
    have h2 := Lib.N27_3.argOf_mul (hturn.2 _ (hzK hp.1) _ (hzK hp.2.1) hne).1 (hR.2 p hp)
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm), hfz _ hp.1, hfz _ hp.2.1] at h2
    obtain ⟨n, hn⟩ := Lib.N27_3.argOf_sub h1 h2
    exact ⟨n, by simp only [hd]; linarith⟩
  have hconst : ∀ᶠ u in l, d (s, t) = A u t - (turn (z u) (z t) + R u t) := by
    filter_upwards [hl t ht] with u hu
    exact connected_turn_constant (U := secantDomain J) (d := d) hD.isPreconnected hdc hint
      (x := (s, t)) (y := (u, t)) ⟨hs, ht, hst⟩ ⟨hu.1, ht, hu.2⟩
  obtain ⟨hti, ht0⟩ := mem_chartDom.1 (hzK ht)
  have hzu : Tendsto z l (𝓝 0) := hz0.mono_right nhdsWithin_le_nhds
  have halpha : Tendsto (fun u => alpha (z t - z u)) l (𝓝 (alpha (z t))) := by
    have h := (tendsto_const_nhds (x := z t)).sub hzu
    rw [sub_zero] at h
    exact (continuousAt_alpha hti ht0).tendsto.comp h
  have hlim : Tendsto (fun u => (A u t - (Q (z u) (z t)).arg) - c + alpha (z t - z u) -
      Φ (z t) - R u t) l (𝓝 (L - c + alpha (z t) - Φ (z t) - alpha (z t))) :=
    (((hL.sub_const c).add halpha).sub_const (Φ (z t))).sub (hR0 t ht)
  have heq : (fun u => (A u t - (Q (z u) (z t)).arg) - c + alpha (z t - z u) -
      Φ (z t) - R u t) =ᶠ[l] fun _ => d (s, t) := by
    filter_upwards [hconst, hz0.eventually (hc _ (hzK ht))] with u h1 h2
    rw [h1, ← h2]
    ring
  have h := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  have e : d (s, t) = A s t - turn (z s) (z t) - R s t := by simp only [hd]; ring
  rw [← e, ← h]
  ring

end IGBlueprint.Lib.N29_7
