import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N79_1PosStaLch
import IGBlueprint.Lib.N5_2FinC

/-!
# `BeginStep` of node 79.1: the chart and the two launches

In the coordinate `z` of the half disc of radius 4: launch `flatA` is `z ↦ s z` with the word `w`, launch `flatB` is `gee Υ s y`, that is
`z ↦ Υ(s z) + y`, with the word of the steps `b` from the point `-y`. Both words have the only mark 0 there and the same heights.
`launches`: 4.1 gives one function for both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedBeg

open IGBlueprint
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1Fed (Cht)
open IGBlueprint.Lib.N5_2Fin (limL limR)
open IGBlueprint.Lib.N79_1PosSta (flatA flatB flatA_valid matches_AB isOpen_half4 half4_near)

variable {Υ : ℂ → ℂ} {δ s y q v₁ v₂ : ℝ} {b : Steps} {w : Word}

/-- The chart in the common coordinate, moved to 0. -/
def gee (Υ : ℂ → ℂ) (s y : ℝ) (z : ℂ) : ℂ := Υ ((s : ℂ) * z) + (y : ℂ)

/-- What a launch needs of its chart. -/
structure Flt (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (ball 0 4)
  inj : InjOn G (ball 0 4)
  zero : G 0 = 0
  maps : MapsTo G (halfDisk 4) H
  real : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0
  pos : ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ)
  mono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4)

theorem real_ball {x : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) 4 ↔ |x| < 4 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

theorem scale_ball (hs : 0 < s) (hsδ : 4 * s ≤ δ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) : (s : ℂ) * z ∈ ball (((0 : ℝ) : ℂ)) δ := by
  rw [Complex.ofReal_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs
  linarith

/-- An injective map of the disc which is real on the real line and keeps the half-plane is increasing there. -/
theorem flt_of {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (ball 0 4)) (hi : InjOn G (ball 0 4)) (h0 : G 0 = 0) (hH : MapsTo G (halfDisk 4) H)
    (hr : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0) : Flt G := by
  have hsub : halfDisk 4 ⊆ ball (0 : ℂ) 4 := fun _ h => h.2
  have hl : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 4 → Tendsto (fun z => (G z).im) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have h1 := (Complex.continuous_im.continuousAt.comp (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hx))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := H))
    have h2 : (Complex.im ∘ G) (x : ℂ) = 0 := hr x (abs_lt.1 (real_ball.1 hx))
    rwa [h2] at h1
  obtain ⟨G', h1, h2, -, h4, h5, -⟩ := N27_4.flat_reflect (hd.mono hsub) (hi.mono hsub) hH hl
  have hz0 : (Complex.I : ℂ) ∈ halfDisk 4 := ⟨by show 0 < Complex.I.im; simp, by simp⟩
  have he : EqOn G' G (ball 0 4) := (h1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz0.2
    (Filter.eventuallyEq_of_mem (isOpen_half4.mem_nhds hz0) fun z hz => h2 hz)
  have hb : ∀ x ∈ Ioo (-4 : ℝ) 4, (x : ℂ) ∈ ball (0 : ℂ) 4 := fun x hx => real_ball.2 (abs_lt.2 hx)
  refine ⟨hd, hi, h0, hH, hr, fun x hx => ?_, fun a ha c hc hac => ?_⟩
  · obtain ⟨d, hd0, e⟩ := h4 x hx
    exact ⟨d, hd0, by rw [← e]; exact (he.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hb x hx))).deriv_eq⟩
  · have := h5 ha hc hac
    simp only [he (hb a ha), he (hb c hc)] at this
    exact this

theorem gee_flt (h : Cht Υ 0 δ) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) (hs : 0 < s) (hsδ : 4 * s ≤ δ) : Flt (gee Υ s y) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine flt_of ?_ ?_ ?_ ?_ ?_
  · exact (h.diff.comp (differentiable_id.const_mul _).differentiableOn fun z hz => scale_ball hs hsδ hz).add_const _
  · intro a ha c hc e
    exact mul_left_cancel₀ hs' (h.inj (scale_ball hs hsδ ha) (scale_ball hs hsδ hc) (add_right_cancel e))
  · show Υ ((s : ℂ) * 0) + (y : ℂ) = 0
    rw [mul_zero, h0]; push_cast; ring
  · intro z hz
    show 0 < (Υ ((s : ℂ) * z) + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact h.up _ (scale_ball hs hsδ hz.2) (by rw [Complex.im_ofReal_mul]; exact mul_pos hs hz.1)
  · intro x hx
    show (Υ ((s : ℂ) * (x : ℂ)) + (y : ℂ)).im = 0
    rw [Complex.add_im, Complex.ofReal_im, add_zero, ← Complex.ofReal_mul]
    refine h.real _ ?_
    rw [sub_zero, abs_mul, abs_of_pos hs]
    have := mul_lt_mul_of_pos_left (abs_lt.2 hx) hs
    linarith

/-- **The word of the steps from `-y`**: the only mark is 0, and the heights are the two values. -/
theorem steps_word (hq : 0 < q) (hb : b.valid) (hv : ∀ x ∉ b.changes, (x < -y → b.value x = v₁) ∧ (-y < x → b.value x = v₂))
    {X : ℝ} (hX : X ≠ 0) : X ∉ (b.word q (-y) 0).marks ∧ (b.word q (-y) 0).heights q X = if X < 0 then v₁ else v₂ := by
  have key : limL b.value (X + -y) = (if X < 0 then v₁ else v₂) ∧ limR b.value (X + -y) = if X < 0 then v₁ else v₂ := by
    have hv' : ∀ᶠ t in 𝓝 (X + -y), t ∉ b.changes → b.value t = if X < 0 then v₁ else v₂ := by
      rcases lt_or_gt_of_ne hX with h | h
      · filter_upwards [Iio_mem_nhds (show X + -y < -y by linarith)] with t ht hn
        rw [ite_eq_left h]; exact (hv t hn).1 ht
      · filter_upwards [Ioi_mem_nhds (show -y < X + -y by linarith)] with t ht hn
        rw [ite_eq_right h.le.not_gt]; exact (hv t hn).2 ht
    constructor
    · obtain ⟨t, h1, h2⟩ := ((N5_2Fin.eventually_limL hb (X + -y)).and (nhdsWithin_le_nhds hv')).exists
      rw [← h1.2]; exact h2 h1.1
    · obtain ⟨t, h1, h2⟩ := ((N5_2Fin.eventually_limR hb (X + -y)).and (nhdsWithin_le_nhds hv')).exists
      rw [← h1.2]; exact h2 h1.1
  have hm : X ∉ (b.word q (-y) 0).marks := by
    rw [N5_2Fin.word_marks hb, not_or, not_not]
    exact ⟨hX, key.1.trans key.2.symm⟩
  exact ⟨hm, by rw [N5_2Fin.word_heights hq hb _ _ hm, key.2, zero_mul, add_zero]⟩

/-- **4.1 for the word `w` and the steps `b`.** -/
theorem launches (hq : 0 < q) (hw : w.ready) (hb : b.valid) (hW : (b.word q (-y) 0).ready)
    (hv : ∀ x ∉ b.changes, (x < -y → b.value x = v₁) ∧ (-y < x → b.value x = v₂)) (hs : 0 < s) (hsδ : 4 * s ≤ δ)
    (hd : ∀ x : ℝ, |x| < δ → x ≠ 0 → x ∉ w.marks ∧ w.heights q x = if x < 0 then v₁ else v₂) {G : ℂ → ℂ} (hG : Flt G) :
    ∃ α : ℂ → ℝ, Lift (ball 0 4) G α ∧ (∀ x ∈ Ioo (-4 : ℝ) 4, α x = 0) ∧ (flatA w s).valid (semiNest 1) ∧
      (flatB (b.word q (-y) 0) G α).valid (semiNest 1) ∧ ∃ R : Fld (semiNest 1).middle.inside → Curve, Measurable R ∧
        (∀ᵐ x ∂paired q w, R ((flatA w s).localField (semiNest 1) q x.2) = (flatA w s).segment (semiNest 1) x.1) ∧
        ∀ᵐ g ∂(b.word q (-y) 0).field q, R ((flatB (b.word q (-y) 0) G α).localField (semiNest 1) q g) =
          (flatB (b.word q (-y) 0) G α).segment (semiNest 1) (graphPath q (b.word q (-y) 0) g) := by
  obtain ⟨α, a1, a2, -, a3⟩ := N27_4.reflected_launch hW hG.diff hG.inj hG.pos hG.zero hG.maps hG.real hG.mono
  have a4 := flatA_valid hw hs
  have m0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
  have hz : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hG.zero, Complex.zero_re]
  have hsx : ∀ x : ℝ, |x| < 4 → |s * x| < δ := fun x hx => by
    rw [abs_mul, abs_of_pos hs]
    have := mul_lt_mul_of_pos_left hx hs
    linarith
  have hlt : ∀ x : ℝ, |x| < 4 → ((G x).re < 0 ↔ x < 0) := fun x hx => by
    have := hG.mono.lt_iff_lt (abs_lt.1 hx) m0
    simpa only [hz] using this
  have hne : ∀ x : ℝ, |x| < 4 → x ≠ 0 → (G x).re ≠ 0 := fun x hx h0 h => h0 (hG.mono.injOn (abs_lt.1 hx) m0 (h.trans hz.symm))
  obtain ⟨-, R, hR, r1, r2⟩ := (n4_1 q hq).1 (semiNest 1) (flatA w s) (flatB (b.word q (-y) 0) G α) (semiNest_valid one_pos) a4 a3
    (matches_AB a1 a2 hG.zero (fun x hx h0 => (hd _ (hsx x hx) (mul_ne_zero hs.ne' h0)).1)
      (fun x hx h0 => (steps_word hq hb hv (hne x hx h0)).1) fun x hx h0 => by
        rw [(hd _ (hsx x hx) (mul_ne_zero hs.ne' h0)).2, (steps_word hq hb hv (hne x hx h0)).2]
        have e : s * x < 0 ↔ (G x).re < 0 := by rw [hlt x hx]; exact
            ⟨fun h => by by_contra h'; exact absurd (mul_nonneg hs.le (not_lt.1 h')) (not_le.2 h), fun h => mul_neg_of_pos_of_neg hs h⟩
        simp only [e])
  exact ⟨α, a1, a2, a4, a3, R, hR, r1.1, N5_4.graph_agreement_field hq hW.1 r2⟩

end IGBlueprint.Lib.N79_1FedBeg
