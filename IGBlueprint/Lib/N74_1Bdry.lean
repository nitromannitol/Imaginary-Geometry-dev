import IGBlueprint.Lib.MathlibAll
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 74.1: boundary uniqueness on a circle arc

A step of the reflection at the seed (D2), used for the single access at the end of the arc:
an injective holomorphic map on the part of the unit disc near an open arc of the circle,
continuous up to the arc, is not constant on it (`not_const_on_arc`). The proof moves the arc to a real segment by
`w ↦ ζ (i - w)/(i + w)`, reflects (Leo's `exists_reflection_extension`), and uses the identity
theorem.
-/

noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N74_1Bdry

local notation "D" => ball (0 : ℂ) 1

/-- The Cayley map sending `0` to `ζ` and `ℍ` into the disc. -/
def M (ζ w : ℂ) : ℂ := ζ * (I - w) / (I + w)

theorem I_add_ne {w : ℂ} (hw : ‖w‖ < 1) : I + w ≠ 0 := by
  intro h
  have : w = -I := by linear_combination h
  rw [this, norm_neg, norm_I] at hw
  exact lt_irrefl _ hw

theorem normSq_sub_add (w : ℂ) : normSq (I + w) - normSq (I - w) = 4 * w.im := by
  simp [normSq_apply]; ring

theorem norm_M_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {w : ℂ} (hw : ‖w‖ < 1) (him : 0 ≤ w.im) :
    ‖M ζ w‖ ≤ 1 := by
  have hne := I_add_ne hw
  rw [M, norm_div, norm_mul, hζ, one_mul, div_le_one (norm_pos_iff.2 hne)]
  have h := normSq_sub_add w
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (I + w), norm_nonneg (I - w)]

theorem norm_M_lt {ζ : ℂ} (hζ : ‖ζ‖ = 1) {w : ℂ} (hw : ‖w‖ < 1) (him : 0 < w.im) :
    ‖M ζ w‖ < 1 := by
  have hne := I_add_ne hw
  rw [M, norm_div, norm_mul, hζ, one_mul, div_lt_one (norm_pos_iff.2 hne)]
  have h := normSq_sub_add w
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (I + w), norm_nonneg (I - w)]

theorem norm_M_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {w : ℂ} (hw : ‖w‖ < 1) (him : w.im = 0) :
    ‖M ζ w‖ = 1 := by
  have hne := I_add_ne hw
  rw [M, norm_div, norm_mul, hζ, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  have h := normSq_sub_add w
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, him, mul_zero, sub_eq_zero] at h
  have := congrArg Real.sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), eq_comm] at this

theorem M_zero (ζ : ℂ) : M ζ 0 = ζ := by
  simp [M, I_ne_zero]

theorem M_I_mul (ζ : ℂ) {s : ℝ} (hs : s ≠ -1) : M ζ (I * s) = ζ * (((1 - s) / (1 + s) : ℝ) : ℂ) := by
  have h1 : (1 + s : ℂ) ≠ 0 := by exact_mod_cast (show (1 + s : ℝ) ≠ 0 by
    intro h; exact hs (by linarith))
  have h2 : I + I * s = I * (1 + s) := by ring
  rw [M, h2, show I - I * s = I * (1 - s) by ring]
  push_cast
  field_simp

theorem differentiableAt_M (ζ : ℂ) {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ (M ζ) w := by
  unfold M
  exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div
    ((differentiableAt_const _).add differentiableAt_id) (I_add_ne hw)

/-- **Boundary uniqueness**: a map injective and holomorphic on `D ∩ ball ζ δ`, continuous up to the
arc of the circle in `ball ζ δ`, is not constant on that arc. -/
theorem not_const_on_arc {F : ℂ → ℂ} {ζ : ℂ} {δ : ℝ} (hd : DifferentiableOn ℂ F (D ∩ ball ζ δ))
    (hinj : InjOn F (D ∩ ball ζ δ)) (hζ : ‖ζ‖ = 1) (hδ : 0 < δ) (hc : ContinuousOn F (closedBall 0 1 ∩ ball ζ δ))
    (c : ℂ) : ¬ ∀ z : ℂ, ‖z‖ = 1 → z ∈ ball ζ δ → F z = c := by
  intro harc
  -- a small ball mapped near `ζ`
  have hMc : ContinuousAt (M ζ) 0 :=
    (differentiableAt_M ζ (by simp)).continuousAt
  obtain ⟨r₀, hr₀, hr₀M⟩ := Metric.continuousAt_iff.1 hMc δ hδ
  set r := min r₀ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hr₀ (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hball : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r → ‖w‖ < 1 := fun {w} hw =>
    (mem_ball_zero_iff.1 hw).trans hr1
  have hMδ : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r → M ζ w ∈ ball ζ δ := fun {w} hw => by
    have := hr₀M (show dist w 0 < r₀ from (mem_ball.1 hw).trans_le (min_le_left _ _))
    rwa [M_zero] at this
  set g : ℂ → ℂ := fun w => F (M ζ w) - c with hg
  have hB : ball ((0 : ℝ) : ℂ) r = ball (0 : ℂ) r := by simp
  have hgd : DifferentiableOn ℂ g (QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) r) := by
    rw [hB]
    intro w hw
    have hwD : M ζ w ∈ D := mem_ball_zero_iff.2 (norm_M_lt hζ (hball hw.2) hw.1)
    exact (((hd.differentiableAt ((isOpen_ball.inter isOpen_ball).mem_nhds
      ⟨hwD, hMδ hw.2⟩)).comp w
      (differentiableAt_M ζ (hball hw.2))).sub_const c).differentiableWithinAt
  have hgc : ContinuousOn g (QuantumZipper.Hbar ∩ ball ((0 : ℝ) : ℂ) r) := by
    rw [hB]
    intro w hw
    have hmem : M ζ w ∈ closedBall 0 1 ∩ ball ζ δ :=
      ⟨mem_closedBall_zero_iff.2 (norm_M_le hζ (hball hw.2) hw.1), hMδ hw.2⟩
    refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    refine (hc _ hmem).comp (differentiableAt_M ζ (hball hw.2)).continuousAt.continuousWithinAt
      fun v hv => ?_
    exact ⟨mem_closedBall_zero_iff.2 (norm_M_le hζ (hball hv.2) hv.1), hMδ hv.2⟩
  have hzero : ∀ w ∈ ball (0 : ℂ) r, w.im = 0 → g w = 0 := fun w hw him => by
    simp only [hg]
    rw [harc _ (norm_M_eq hζ (hball hw) him) (hMδ hw), sub_self]
  have hgreal : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, z.im = 0 → (g z).im = 0 := fun z hz him => by
    rw [hB] at hz; rw [hzero z hz him, zero_im]
  obtain ⟨G, hGd, hGg, -⟩ := QuantumZipper.CA.exists_reflection_extension hgd hgc hgreal
  rw [hB] at hGd hGg
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set t : ℝ := min ε r / 2 with ht
    have ht0 : 0 < t := by positivity
    have htε : t < ε := by
      have := min_le_left ε r; rw [ht]; linarith
    have htr : t < r := by
      have := min_le_right ε r; rw [ht]; linarith
    have htB : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact htr
    refine ⟨t, hεU ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact htε
    · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]; exact ht0.ne'
    · rw [hGg ⟨show (0 : ℝ) ≤ ((t : ℂ)).im by simp, htB⟩]
      exact hzero _ htB (by simp)
  have hG0 := (hGd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self hr0) hfreq
  -- two points of `ℍ` with the same image
  have hpt : ∀ {s : ℝ}, 0 < s → s < r → F (M ζ (I * s)) = c ∧ M ζ (I * s) ∈ D ∩ ball ζ δ := by
    intro s hs0 hsr
    have hsB : I * (s : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]; exact hsr
    have him : 0 < (I * (s : ℂ)).im := by simpa using hs0
    have h1 := hG0 hsB
    rw [hGg ⟨him.le, hsB⟩] at h1
    exact ⟨sub_eq_zero.1 h1, mem_ball_zero_iff.2 (norm_M_lt hζ (hball hsB) him), hMδ hsB⟩
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨h1, hD1⟩ := hpt hr2 (by linarith)
  obtain ⟨h2, hD2⟩ := hpt (show 0 < r / 4 by positivity) (by linarith)
  have heq := hinj hD1 hD2 (h1.trans h2.symm)
  rw [M_I_mul ζ (by linarith), M_I_mul ζ (by linarith)] at heq
  have hn := congrArg norm heq
  rw [norm_mul, norm_mul, hζ, one_mul, one_mul, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by apply div_pos <;> linarith),
    abs_of_pos (by apply div_pos <;> linarith), div_eq_div_iff (by linarith) (by linarith)] at hn
  nlinarith

end IGBlueprint.Lib.N74_1Bdry
