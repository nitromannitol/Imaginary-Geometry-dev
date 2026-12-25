import IGBlueprint.Lib.PrintedP8bChartSide

/-!
# A chart covers a small disc, and the argument on a closed side

`chart_inv`: a chart at `p` takes every small value near `p`, with a continuous inverse; otherwise the image of a small
circle would not turn around the missed value. `hf_unique`: the argument on a closed side is the one between zero and
half a turn. `half_disc`: a closed half disc without its centre is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedP8bLoopGap

open IGBlueprint
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N27_1Fin (argOf_im argOf_diff)

variable {p : ℂ} {ρ : ℝ} {G : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ}

/-- **A chart takes all small values** near its centre. -/
theorem chart_onto (hc : Chart p ρ G Λ) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∀ᶠ q in 𝓝 (0 : ℂ), ∃ w ∈ ball p r, G w = q := by
  let u : ℝ → ℂ := fun β => p + Complex.exp ((Real.log (r / 2) : ℝ) + β * Complex.I)
  have hsub : ball p r ⊆ ball p ρ := ball_subset_ball hrρ.le
  have huc : Continuous u := by fun_prop
  have hud : ∀ β, u β - p = Complex.exp ((Real.log (r / 2) : ℝ) + β * Complex.I) := fun β => add_sub_cancel_left _ _
  have hun : ∀ β, ‖u β - p‖ = r / 2 := fun β => by
    rw [hud, Complex.norm_exp]
    simp [Real.exp_log (half_pos hr)]
  have hub : ∀ β, u β ∈ ball p r := fun β => by
    rw [mem_ball, dist_eq_norm, hun]; linarith
  have hup : ∀ β, p ≠ u β := fun β h => by
    have h1 := hun β
    rw [← h, sub_self, norm_zero] at h1
    linarith
  have hp := mem_ball_self (x := p) hc.pos
  have hG0 : ∀ β, G (u β) ≠ 0 := fun β h => hup β (hc.inj hp (hsub (hub β)) (hc.zero.trans h.symm))
  have hv : ContinuousOn (fun β => G (u β)) (Icc 0 (2 * π)) :=
    hc.cont.comp huc.continuousOn fun β _ => hsub (hub β)
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  have hper : u (2 * π) = u 0 := by
    change p + _ = p + _
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast; ring
  -- around the centre the circle turns once
  have key : (turn (fun β => G (u β)) 0 (2 * π) 0).im = 2 * π := by
    obtain ⟨L, hL⟩ := exists_liftOn h2 hv (z := 0) fun β _ => hG0 β
    have c1 : ContinuousOn (fun β : ℝ => β + Λ p (u β)) (Icc 0 (2 * π)) :=
      continuousOn_id.add (hc.lift.comp (f := fun β => (p, u β)) (by fun_prop) fun β _ => ⟨hp, hsub (hub β), hup β⟩)
    obtain ⟨k, hk⟩ := lift_const (B := fun β => G (u β)) isPreconnected_Icc ⟨0, le_rfl, h2⟩
      (Complex.continuous_im.comp_continuousOn hL.1) c1
      (fun β hβ => argOf_im ((hL.2 β hβ).trans (sub_zero _))) (fun β _ => by
        have h3 := hc.add hp (hsub (hub β)) (hup β) (hud β).symm
        rw [hc.zero, sub_zero] at h3
        simpa using h3)
    rw [hL.turn_eq h2, Complex.sub_im]
    have k1 := hk _ (right_mem_Icc.2 h2)
    have k2 := hk _ (left_mem_Icc.2 h2)
    simp only [Function.comp, hper] at k1 k2
    linarith
  filter_upwards [turn_near h2 hv (z₀ := 0) fun β _ => hG0 β] with q hq
  by_contra hno
  push Not at hno
  obtain ⟨l, hl, hle⟩ := exists_log_convex (convex_ball p r) isOpen_ball ⟨p, mem_ball_self hr⟩
    ((hc.cont.mono hsub).sub (continuousOn_const (c := q))) fun w hw => sub_ne_zero.2 (hno w hw)
  have hl' : LiftOn (fun β => G (u β)) 0 (2 * π) q (fun β => l (u β)) :=
    ⟨hl.comp huc.continuousOn fun β _ => hub β, fun β _ => hle _ (hub β)⟩
  rw [hl'.turn_eq h2] at hq
  simp only [hper, sub_self, add_zero] at hq
  rw [← hq, Complex.zero_im] at key
  linarith [Real.pi_pos]

/-- **A continuous inverse of a chart** on a small disc. -/
theorem chart_inv (hc : Chart p ρ G Λ) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∃ η > 0, ∃ g : ℂ → ℂ, ContinuousOn g (ball 0 η) ∧ ∀ q ∈ ball (0 : ℂ) η, g q ∈ closedBall p r ∧ G (g q) = q := by
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 (chart_onto hc hr hrρ)
  choose! g hg using h1
  have hsub : closedBall p r ⊆ ball p ρ := closedBall_subset_ball hrρ
  refine ⟨η, hη, g, ?_, fun q hq => ⟨ball_subset_closedBall (hg q hq).1, (hg q hq).2⟩⟩
  have : CompactSpace (closedBall p r) := isCompact_iff_compactSpace.1 (isCompact_closedBall p r)
  have hG : Continuous ((closedBall p r).domRestrict G) := (hc.cont.mono hsub).domRestrict
  have he := hG.isClosedEmbedding ((hc.inj.mono hsub).injective)
  let h : ball (0 : ℂ) η → closedBall p r := fun q => ⟨g q, ball_subset_closedBall (hg q q.2).1⟩
  have hh : Continuous h := he.isEmbedding.continuous_iff.2 (by
    have e1 : (closedBall p r).domRestrict G ∘ h = Subtype.val := funext fun q => (hg q q.2).2
    rw [e1]; exact continuous_subtype_val)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hh)

/-! ## The argument on a closed side -/

theorem hf_range (e : Side) {w : ℂ} (hw : w ∈ Cl e) : 0 ≤ -e.sign * hf e w ∧ -e.sign * hf e w ≤ π := by
  have h := hw.1
  cases e with
  | left =>
    change 0 ≤ -(-1) * w.arg ∧ -(-1) * w.arg ≤ π
    have h1 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 (by simpa [Side.sign] using h)
    exact ⟨by linarith, by linarith [Complex.arg_le_pi w]⟩
  | right =>
    change 0 ≤ -1 * -(star w).arg ∧ -1 * -(star w).arg ≤ π
    have h1 : 0 ≤ (star w).arg := Complex.arg_nonneg_iff.2 (by simpa [Side.sign] using h)
    exact ⟨by linarith, by linarith [Complex.arg_le_pi (star w)]⟩

theorem hf_unique (e : Side) {w : ℂ} {φ : ℝ} (h : ArgOf φ w) (h0 : 0 ≤ -e.sign * φ) (h1 : -e.sign * φ ≤ π) :
    w ∈ Cl e ∧ hf e w = φ := by
  have hs : 0 ≤ -e.sign * Real.sin φ := by
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    cases e
    · simpa [Side.sign] using h2
    · simpa [Side.sign] using h2
  have hw : w ∈ Cl e := ⟨by
    rw [N27_3Fin.argOf_im h, mul_left_comm]; exact mul_nonneg (norm_nonneg _) hs, h.1⟩
  refine ⟨hw, ?_⟩
  obtain ⟨i, hi⟩ := argOf_diff (hf_arg e h.1) h
  obtain ⟨h2, h3⟩ := hf_range e hw
  have hT : fullTurn = 2 * π := rfl
  have hp := Real.pi_pos
  have h4 : |(i : ℝ) * fullTurn| < 1 * fullTurn := by
    rw [← hi, abs_lt, hT]
    cases e <;> simp only [Side.sign] at h0 h1 h2 h3 <;> constructor <;> linarith
  rw [abs_mul, abs_of_pos turn_pos] at h4
  have h5 : |i| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h4 turn_pos.le
  rw [Int.abs_lt_one_iff.1 h5, Int.cast_zero, zero_mul] at hi
  linarith

/-- The closed half disc without its centre is connected. -/
theorem half_disc (e : Side) {η : ℝ} (hη : 0 < η) : IsPreconnected (Cl e ∩ ball 0 η) := by
  let P : ℝ × ℝ → ℂ := fun z => Complex.exp (z.1 + (-e.sign * z.2 : ℝ) * Complex.I)
  have hP : Cl e ∩ ball 0 η = P '' (Iio (Real.log η) ×ˢ Icc 0 π) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_ball_zero_iff] at h2
      have h3 : 0 < ‖q‖ := norm_pos_iff.2 h1.2
      refine ⟨(Real.log ‖q‖, -e.sign * hf e q), ⟨Real.log_lt_log h3 h2, hf_range e h1⟩, ?_⟩
      have h4 := (hf_arg e h1.2).2
      have h5 : -e.sign * (-e.sign * hf e q) = hf e q := by linear_combination hf e q * sign_mul_self e
      change Complex.exp ((Real.log ‖q‖ : ℝ) + (-e.sign * (-e.sign * hf e q) : ℝ) * Complex.I) = q
      rw [h5, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h3]
      exact h4.symm
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      have h3 : ArgOf (-e.sign * z.2) (P z) := by
        have h4 := argOf_im (L := z.1 + (-e.sign * z.2 : ℝ) * Complex.I) rfl
        have h5 : (z.1 + (-e.sign * z.2 : ℝ) * Complex.I : ℂ).im = -e.sign * z.2 := by simp
        rw [h5] at h4
        exact h4
      have h5 : -e.sign * (-e.sign * z.2) = z.2 := by linear_combination z.2 * sign_mul_self e
      refine ⟨(hf_unique e h3 (by rw [h5]; exact h2.1) (by rw [h5]; exact h2.2)).1, ?_⟩
      rw [mem_ball_zero_iff, Complex.norm_exp]
      have h6 : (z.1 + (-e.sign * z.2 : ℝ) * Complex.I : ℂ).re = z.1 := by simp
      rw [h6]
      exact (Real.lt_log_iff_exp_lt hη).1 h1
  rw [hP]
  exact ((convex_Iio _).prod (convex_Icc _ _)).isPreconnected.image P (by fun_prop)

end IGBlueprint.Lib.PrintedP8bLoopGap
