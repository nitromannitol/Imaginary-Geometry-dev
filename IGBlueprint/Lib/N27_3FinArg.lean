import IGBlueprint.Arrivals
import IGBlueprint.Lib.N29_1Secants

/-!
# Node 27.3: arguments of secants, windows and connected sets

`window_const`: a continuous argument which always lies in a half-turn window modulo full turns lies
in one window. `closedHalf_preconnected`: the closed half disc without its centre is connected.
`PairLift.comp`: pair lifts compose.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

theorem ft_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem ft_eq : fullTurn = 2 * π := rfl

theorem argOf_diff {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ j : ℤ, x - y = j * fullTurn := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have h : cis x = cis y := mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : ((x - y - n * fullTurn : ℝ) : ℂ) * Complex.I = 0 := by
    unfold fullTurn
    push_cast
    linear_combination hn
  have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  have h3 : x - y - n * fullTurn = 0 := by exact_mod_cast h2
  linarith

theorem argOf_add_turn {x : ℝ} {z : ℂ} (h : ArgOf x z) (n : ℤ) : ArgOf (x + n * fullTurn) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n, ?_⟩
  unfold fullTurn
  push_cast
  ring

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_of_pos {r : ℝ} (hr : 0 < r) : ArgOf 0 (r : ℂ) := by
  refine ⟨by exact_mod_cast hr.ne', ?_⟩
  simp [cis, abs_of_pos hr]

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  unfold cis; rw [Complex.exp_ofReal_mul_I_re]

theorem cis_im (x : ℝ) : (cis x).im = Real.sin x := by
  unfold cis; rw [Complex.exp_ofReal_mul_I_im]

theorem argOf_im {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.im = ‖z‖ * Real.sin x := by
  conv_lhs => rw [h.2]
  rw [Complex.im_ofReal_mul, cis_im]

theorem argOf_re {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.re = ‖z‖ * Real.cos x := by
  conv_lhs => rw [h.2]
  rw [Complex.re_ofReal_mul, cis_re]

theorem argOf_neg {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x + π) (-z) := by
  refine ⟨neg_ne_zero.2 h.1, ?_⟩
  rw [norm_neg]
  conv_lhs => rw [h.2]
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem argOf_neg' {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x - π) (-z) := by
  have := argOf_add_turn (argOf_neg h) (-1)
  convert this using 1
  unfold fullTurn; push_cast; ring

theorem argOf_star {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) (star z) := by
  refine ⟨star_ne_zero.2 h.1, ?_⟩
  rw [norm_star]
  conv_lhs => rw [h.2]
  unfold cis
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.ofReal_neg]
  congr 2; ring

theorem argOf_mul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x + y) (z * w) :=
  N29_1.argOf_product hz hw

/-- An argument of a point of the closed upper half-plane. -/
theorem winP {x : ℝ} {z : ℂ} (h : ArgOf x z) (hz : 0 ≤ z.im) :
    ∃ j : ℤ, x - j * fullTurn ∈ Icc 0 (0 + π) := by
  obtain ⟨j, hj⟩ := argOf_diff h (argOf_arg h.1)
  refine ⟨j, ?_⟩
  rw [show x - j * fullTurn = z.arg by linarith, zero_add]
  exact ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩

/-- An argument of a point of the closed lower half-plane. -/
theorem winN {x : ℝ} {z : ℂ} (h : ArgOf x z) (hz : z.im ≤ 0) :
    ∃ j : ℤ, x - j * fullTurn ∈ Icc (-π) (-π + π) := by
  obtain ⟨j, hj⟩ := winP (argOf_star h) (by simpa using hz)
  refine ⟨-j, ?_⟩
  push_cast
  constructor <;> linarith [hj.1, hj.2]

/-- **A continuous argument with values in the windows `c + [0, π]` modulo full turns stays in one
window on a connected set.** -/
theorem window_const {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U)
    {x : X → ℝ} (hx : ContinuousOn x U) {c : ℝ}
    (h : ∀ u ∈ U, ∃ j : ℤ, x u - j * fullTurn ∈ Icc c (c + π)) {u₀ : X} (hu₀ : u₀ ∈ U) {j₀ : ℤ}
    (h₀ : x u₀ - j₀ * fullTurn ∈ Icc c (c + π)) :
    ∀ u ∈ U, x u - j₀ * fullTurn ∈ Icc c (c + π) := by
  have hpi := Real.pi_pos
  have key : ∀ u ∈ U, ∀ v ∈ U, ∀ i j : ℤ, x u - i * fullTurn ∈ Icc c (c + π) →
      x v - j * fullTurn ∈ Icc c (c + π) → ¬ i < j := by
    intro u hu v hv i j hi hj hij
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h1 : (i + 1 : ℝ) * fullTurn ≤ j * fullTurn := mul_le_mul_of_nonneg_right hij' ft_pos.le
    unfold fullTurn at hi hj h1
    obtain ⟨w, hw, hwe⟩ := hU.intermediate_value hu hv hx
      (show c + i * fullTurn + 3 * π / 2 ∈ Icc (x u) (x v) by
        unfold fullTurn
        constructor <;> nlinarith [hi.1, hi.2, hj.1, hj.2])
    obtain ⟨l, hl⟩ := h w hw
    rw [hwe] at hl
    unfold fullTurn at hl
    rcases lt_trichotomy l i with h2 | h2 | h2
    · have h3 : (l : ℝ) + 1 ≤ i := by exact_mod_cast h2
      nlinarith [hl.1, hl.2]
    · subst h2; linarith [hl.1, hl.2]
    · have h3 : (i : ℝ) + 1 ≤ l := by exact_mod_cast h2
      nlinarith [hl.1, hl.2]
  intro u hu
  obtain ⟨j, hj⟩ := h u hu
  rcases lt_trichotomy j j₀ with h1 | h1 | h1
  · exact absurd h1 (key u hu u₀ hu₀ j j₀ hj h₀)
  · exact h1 ▸ hj
  · exact absurd h1 (key u₀ hu₀ u hu j₀ j h₀ hj)

/-- Two arguments of one point in the same closed half-turn away from its ends agree. -/
theorem eq_of_window {x y c : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z)
    (h1 : x ∈ Icc c (c + π)) (h2 : y ∈ Icc c (c + π)) : x = y := by
  obtain ⟨j, hj⟩ := argOf_diff hx hy
  have hpi := Real.pi_pos
  unfold fullTurn at hj
  have h3 : j = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [h3] at hj
  simp at hj
  linarith

/-- The closed half disc without its centre is connected. -/
theorem closedHalf_preconnected (ρ : ℝ) :
    IsPreconnected {w : ℂ | w ∈ Metric.ball (0 : ℂ) ρ ∧ 0 ≤ w.im ∧ w ≠ 0} := by
  rcases le_or_gt ρ 0 with h | h
  · rw [show {w : ℂ | w ∈ Metric.ball (0 : ℂ) ρ ∧ 0 ≤ w.im ∧ w ≠ 0} = ∅ by
      rw [Metric.ball_eq_empty.2 h]; simp]
    exact isPreconnected_empty
  have hc : Convex ℝ (Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.im}) :=
    (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  refine hc.isPreconnected.subset_closure (fun w hw => ⟨hw.1, le_of_lt hw.2, ?_⟩) ?_
  · rintro rfl
    exact absurd hw.2 (by simp)
  · rintro w ⟨hw, hw0, -⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hw' : ‖w‖ < ρ := by simpa using hw
    set δ := min (ε / 2) ((ρ - ‖w‖) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨w + δ * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      linarith [min_le_right (ε / 2) ((ρ - ‖w‖) / 2)]
    · show 0 < (w + δ * Complex.I).im
      simp; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      linarith [min_le_left (ε / 2) ((ρ - ‖w‖) / 2)]

/-! ### Pair lifts -/

theorem pairLift_mono {U V : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L) (hV : V ⊆ U) :
    PairLift V f L :=
  ⟨h.1.mono fun _ hz => ⟨hV hz.1, hV hz.2.1, hz.2.2⟩,
    fun z hz w hw hzw => h.2 z (hV hz) w (hV hw) hzw⟩

theorem pairLift_ne {U : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L) {z w : ℂ}
    (hz : z ∈ U) (hw : w ∈ U) (hzw : z ≠ w) : f z ≠ f w := fun he =>
  (h.2 z hz w hw hzw).1.1 (by rw [he, sub_self, zero_div])

/-- An argument of the secant gives an argument of the image secant. -/
theorem pairLift_add {U : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L) {z w : ℂ}
    (hz : z ∈ U) (hw : w ∈ U) {x : ℝ} (hx : ArgOf x (w - z)) : ArgOf (x + L z w) (f w - f z) := by
  have hzw : z ≠ w := fun e => hx.1 (by rw [e, sub_self])
  have := argOf_mul hx (h.2 z hz w hw hzw).1
  rwa [mul_div_cancel₀ _ hx.1] at this

theorem pairLift_comp {U V : Set ℂ} {f g : ℂ → ℂ} {L M : ℂ → ℂ → ℝ} (hf : PairLift U f L)
    (hc : ContinuousOn f U) (hg : PairLift V g M) (hm : MapsTo f U V) :
    PairLift U (g ∘ f) fun z w => L z w + M (f z) (f w) := by
  refine ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · have h1 : ContinuousOn (fun q : ℂ × ℂ => (f q.1, f q.2)) {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} :=
      (hc.comp continuousOn_fst fun _ hq => hq.1).prodMk
        (hc.comp continuousOn_snd fun _ hq => hq.2.1)
    exact hf.1.add (hg.1.comp h1 fun q hq =>
      ⟨hm hq.1, hm hq.2.1, pairLift_ne hf hq.1 hq.2.1 hq.2.2⟩)
  · have h1 := (hf.2 z hz w hw hzw).1
    have h2 := (hg.2 (f z) (hm hz) (f w) (hm hw) (pairLift_ne hf hz hw hzw)).1
    have h3 := argOf_mul h1 h2
    have h4 : f w - f z ≠ 0 := sub_ne_zero.2 (pairLift_ne hf hz hw hzw).symm
    rwa [div_mul_div_comm, mul_comm (w - z), mul_div_mul_left _ _ h4] at h3
  · show L z w + M (f z) (f w) = L w z + M (f w) (f z)
    rw [(hf.2 z hz w hw hzw).2, (hg.2 (f z) (hm hz) (f w) (hm hw) (pairLift_ne hf hz hw hzw)).2]

theorem pairLift_id : PairLift univ id fun _ _ => 0 := by
  refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
  have : (w - z) ≠ 0 := sub_ne_zero.2 hzw.symm
  rw [show (id w - id z) / (w - z) = ((1 : ℝ) : ℂ) by simp [div_self this]]
  exact argOf_of_pos one_pos

/-- Conjugation on both sides. -/
theorem pairLift_star {U : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L) :
    PairLift (star '' U) (star ∘ f ∘ star) fun z w => -L (star z) (star w) := by
  have hm : ∀ z ∈ star '' U, star z ∈ U := by rintro _ ⟨z, hz, rfl⟩; simpa using hz
  refine ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · refine (h.1.comp (f := fun q : ℂ × ℂ => (star q.1, star q.2)) (by fun_prop) ?_).neg
    exact fun q hq => ⟨hm _ hq.1, hm _ hq.2.1, fun e => hq.2.2 (star_injective e)⟩
  · have h1 := argOf_star (h.2 _ (hm z hz) _ (hm w hw) fun e => hzw (star_injective e)).1
    simpa using h1
  · show -L (star z) (star w) = -L (star w) (star z)
    rw [(h.2 _ (hm z hz) _ (hm w hw) fun e => hzw (star_injective e)).2]

end IGBlueprint.Lib.N27_3Fin
