import IGBlueprint.Lib.N66_1FinRFar
import IGBlueprint.Lib.N65_3FinStm

/-!
# Node 66.1, `ReadStep`: the lift of the increments near infinity

`far_lift`: see `N66_1FinRFar`. `far_sec`: along a curve which goes to infinity the lift of the secants of the image stays in one window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {R : ℝ}

/-- **The lift of the increments near infinity.** -/
theorem far_lift (h : Far F θ R) : ∃ T : ℂ → ℂ → ℝ, PairLift (farH (2 * R)) F T ∧ (∀ z ∈ farH (2 * R), Tendsto (T z) (𝓝[≠] z) (𝓝 (θ z))) ∧
    ∀ z ∈ farH (2 * R), Tendsto (fun w => T z w - ((F w).arg - w.arg)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 0) := by
  have hR := h.pos
  have h2R : R ≤ 2 * R := by linarith
  set r : ℝ := (2 * R)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hrR : r < R⁻¹ := (inv_lt_inv₀ (by positivity) hR).2 (by linarith)
  have hcl : closure (halfDisk r) ⊆ base R⁻¹ := fun z hz => by
    obtain ⟨a1, a2⟩ := N65_3Fin.closure_half hz
    exact ⟨a1, a2.trans_lt hrR⟩
  have hbb : base r ⊆ base R⁻¹ := base_sub_closure.trans hcl
  have hhh : halfDisk r ⊆ halfDisk R⁻¹ := fun z hz => ⟨hz.1, ball_subset_ball hrR.le hz.2⟩
  have fl := h.flip_lift
  have hd : DifferentiableOn ℂ (flip F) (halfDisk r) := fun ζ hζ => (h.flip_deriv (hhh hζ)).differentiableAt.differentiableWithinAt
  have hl : Lift (halfDisk r) (flip F) (fun ζ => θ (-ζ⁻¹) - 2 * (F (-ζ⁻¹)).arg + 2 * (-ζ⁻¹).arg) := ⟨fl.1.mono hhh, fun z hz => fl.2 z (hhh hz)⟩
  obtain ⟨L, hL, hLd⟩ := exists_lift hr0 (h.flip_cont.mono hcl) (h.flip_inj.mono hcl) hd hl
  have hLb : PairLift (base r) (flip F) L := N27_3Fin.pairLift_mono hL base_sub_closure
  -- the real points
  have hreal : ∀ x ∈ Ioo 0 r, (flip F ((Side.right.sign * x : ℝ) : ℂ)).im = 0 := fun x hx => by
    have h0 : ((Side.right.sign * x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by simp [Side.sign, hx.1.ne'])
    rw [flip_ne h0, show -((Side.right.sign * x : ℝ) : ℂ)⁻¹ = ((-(Side.right.sign * x)⁻¹ : ℝ) : ℂ) by push_cast; ring, inv_im, h.real, zero_div]
    rw [show Side.right.sign * x = x by simp [Side.sign], abs_neg, abs_inv, abs_of_pos hx.1]
    exact (lt_inv_comm₀ hR hx.1).2 (hx.2.trans hrR)
  have hlim : ∀ x ∈ Ioo 0 r, Tendsto (fun ζ => θ (-ζ⁻¹) - 2 * (F (-ζ⁻¹)).arg + 2 * (-ζ⁻¹).arg) (𝓝[H] ((Side.right.sign * x : ℝ) : ℂ))
      (𝓝 (((0 : ℤ) : ℝ) * (2 * π))) := fun x hx => by
    have e1 : Side.right.sign * x = x := by simp [Side.sign]
    rw [e1]
    have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.ne'
    have hy : R < |-x⁻¹| := by rw [abs_neg, abs_inv, abs_of_pos hx.1]; exact (lt_inv_comm₀ hR hx.1).2 (hx.2.trans hrR)
    have h1 := (h.flat _ hy).sub ((h.arg_lim hy).const_mul 2)
    have h2 : Tendsto (fun ζ : ℂ => -ζ⁻¹) (𝓝[H] (x : ℂ)) (𝓝[H] ((-x⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Tendsto (fun ζ : ℂ => -ζ⁻¹) (𝓝 (x : ℂ)) (𝓝 (-(x : ℂ)⁻¹)) := (tendsto_inv₀ h0).neg
        rw [show -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) by push_cast; ring] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using inv_im_pos hz
    have h3 := h1.comp h2
    rw [mul_zero, sub_zero] at h3
    simp only [Int.cast_zero, zero_mul]
    refine h3.congr fun ζ => ?_
    show θ (-ζ⁻¹) - 2 * ((F (-ζ⁻¹)).arg - (-ζ⁻¹).arg) = _
    ring
  have hup : ∀ z ∈ base r, 0 ≤ (flip F z).im := fun z hz => by
    by_cases h0 : z = 0
    · rw [h0, flip_zero]; simp
    · rw [flip_ne h0]
      obtain ⟨a1, a2⟩ := h.far_of h0 hz.1 (hz.2.trans hrR)
      exact inv_im_nonneg (h.im_nonneg _ a1 a2)
  have tip := fun z (hz : z ∈ base r) (h0 : z ≠ 0) => tip_lift (σ := .right) (m := 0) hr0 hLb hd hl hLd hreal (by rw [flip_zero]; simp) hlim hup hz h0
  -- the lift
  have near : ∀ z ∈ farH (2 * R), z ≠ 0 ∧ -z⁻¹ ∈ halfDisk r ∧ F z ∈ H ∧ z ∈ H := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hz.2)
    refine ⟨hz0, ⟨inv_im_pos hz.1, ?_⟩, h.up (farH_mono h2R hz), hz.1⟩
    rw [mem_ball_zero_iff, inv_norm]; exact (inv_lt_inv₀ (norm_pos_iff.2 hz0) (by positivity)).2 hz.2
  have up0 : ∀ z ∈ H, z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz => ⟨le_of_lt hz, by rintro rfl; exact lt_irrefl (0 : ℝ) hz⟩
  let S : ℂ → ℝ := fun z => (F z).arg - z.arg
  refine ⟨fun z w => L (-z⁻¹) (-w⁻¹) + (S z + S w), ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have c1 : ContinuousOn (fun z : ℂ => -z⁻¹) (farH (2 * R)) := (ContinuousOn.inv₀ continuousOn_id fun z hz => (near z hz).1).neg
    have c2 : ContinuousOn S (farH (2 * R)) := h.arg_cont.mono fun z hz => ⟨le_of_lt hz.1, h2R.trans_lt hz.2⟩
    refine ContinuousOn.add (hLb.1.comp (f := fun q : ℂ × ℂ => (-q.1⁻¹, -q.2⁻¹)) ((c1.comp continuousOn_fst fun q hq => hq.1).prodMk
      (c1.comp continuousOn_snd fun q hq => hq.2.1)) fun q hq => ⟨half_sub_base (near _ hq.1).2.1, half_sub_base (near _ hq.2.1).2.1, fun e => hq.2.2 ?_⟩)
      ((c2.comp continuousOn_fst fun q hq => hq.1).add (c2.comp continuousOn_snd fun q hq => hq.2.1))
    exact inv_injective (neg_injective e)
  · obtain ⟨z0, z1, z2, z3⟩ := near z hz
    obtain ⟨w0, w1, w2, w3⟩ := near w hw
    have hne : -z⁻¹ ≠ -w⁻¹ := fun e => hzw (inv_injective (neg_injective e))
    have a1 := (hLb.2 _ (half_sub_base z1) _ (half_sub_base w1) hne).1
    rw [flip_inv z0, flip_inv w0] at a1
    have fz := (up0 _ z2).2
    have fw := (up0 _ w2).2
    have a2 := N27_3Fin.argOf_mul a1 (N27_1Fin.argOf_div' (N27_3Fin.argOf_mul (N27_3Fin.argOf_arg fz) (N27_3Fin.argOf_arg fw))
      (N27_3Fin.argOf_mul (N27_3Fin.argOf_arg z0) (N27_3Fin.argOf_arg w0)))
    convert a2 using 1
    · show _ + ((F z).arg - z.arg + ((F w).arg - w.arg)) = _; ring
    · have h1 : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
      have h2 : -w⁻¹ - -z⁻¹ = (w - z) / (z * w) := by field_simp; ring
      have h3 : -(F w)⁻¹ - -(F z)⁻¹ = (F w - F z) / (F z * F w) := by field_simp; ring
      rw [h2, h3]; field_simp
  · obtain ⟨z0, z1, z2, z3⟩ := near z hz
    obtain ⟨w0, w1, w2, w3⟩ := near w hw
    have hne : -z⁻¹ ≠ -w⁻¹ := fun e => hzw (inv_injective (neg_injective e))
    show L _ _ + _ = L _ _ + _
    rw [(hLb.2 _ (half_sub_base z1) _ (half_sub_base w1) hne).2, add_comm (S z)]
  · obtain ⟨z0, z1, z2, z3⟩ := near z hz
    have c1 : ContinuousAt (fun z : ℂ => -z⁻¹) z := (continuousAt_inv₀ z0).neg
    have h1 : Tendsto (fun w : ℂ => -w⁻¹) (𝓝[≠] z) (𝓝[≠] (-z⁻¹)) :=
      tendsto_nhdsWithin_iff.2 ⟨c1.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with w hw using fun e => hw (inv_injective (neg_injective e))⟩
    have h2 : ContinuousAt S z := (h.arg_cont.mono fun z (hz : z ∈ farH (2 * R)) => ⟨le_of_lt hz.1, h2R.trans_lt hz.2⟩).continuousAt ((farH_open _).mem_nhds hz)
    have h3 := ((hLd _ z1).comp h1).add ((h2.tendsto.const_add (S z)).mono_left nhdsWithin_le_nhds)
    refine (h3.congr fun w => rfl).trans (le_of_eq ?_)
    rw [inv_inv']; congr 1
    show _ + ((F z).arg - z.arg + ((F z).arg - z.arg)) = _; ring
  · obtain ⟨z0, z1, z2, z3⟩ := near z hz
    have a1 := tip _ (half_sub_base z1) (neg_ne_zero.2 (inv_ne_zero z0))
    rw [flip_zero, sub_zero, flip_inv z0, inv_arg z3, inv_arg z2, Int.cast_zero, zero_mul, add_zero] at a1
    have h0b : (0 : ℂ) ∈ base r := ⟨by simp, by simpa using hr0⟩
    have hne : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero z0)
    have a2 := (hLb.2 _ (half_sub_base z1) _ h0b hne).2
    have a3 := hLb.1 (-z⁻¹, 0) ⟨half_sub_base z1, h0b, hne⟩
    have a4 : Tendsto (fun w : ℂ => (-z⁻¹, -w⁻¹)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝[{q : ℂ × ℂ | q.1 ∈ base r ∧ q.2 ∈ base r ∧ q.1 ≠ q.2}] (-z⁻¹, 0)) := by
      have b1 : Tendsto (fun w : ℂ => -w⁻¹) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 0) := by
        have := (tendsto_inv₀_cobounded (α := ℂ)).neg
        rw [neg_zero] at this
        exact this.mono_left inf_le_left
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds b1, ?_⟩
      filter_upwards [b1.eventually (ball_mem_nhds 0 hr0), b1.eventually (isOpen_ne.mem_nhds hne.symm), mem_inf_of_right (mem_principal_self H)] with w b2 b3 b4
      exact ⟨half_sub_base z1, ⟨le_of_lt (inv_im_pos b4), mem_ball_zero_iff.1 b2⟩, b3.symm⟩
    have a5 := (a3.tendsto.comp a4).add_const (S z)
    refine (a5.congr fun w => ?_).trans (le_of_eq ?_)
    · show L _ _ + S z = L _ _ + (S z + S w) - S w; ring
    · congr 1
      show L (-z⁻¹) 0 + ((F z).arg - z.arg) = 0
      rw [a2]; linarith

end IGBlueprint.Lib.N66_1Fin
