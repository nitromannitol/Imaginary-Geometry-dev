import IGBlueprint.Lib.N79_1FedRchPts
import IGBlueprint.Lib.RingGrowth

/-!
# `ReachStep` of node 79.1: the half disc as a half-plane with the corner at infinity

`tj e z = -(z + 1/z) ± 2` maps the half disc of radius 1 onto the half-plane, `0` to `∞`, the point `e` of the circle to `0`, the side `e` of the
diameter onto the opposite ray, and the other side onto the part of the ray `e` off `[-4,4]`. `jou e` is its inverse and `joa e` a lift of the argument of the
derivative of the inverse, which is 0 on the ray of the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib

/-- The Joukowski map of the half disc. -/
def tj (e : Side) (z : ℂ) : ℂ := -(z + z⁻¹) + 2 * (e.sign : ℂ)

/-- The closed half disc of radius 1. -/
def cap1 : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- The inverse. -/
def jou (e : Side) : ℂ → ℂ := Function.invFunOn (tj e) (cap1 \ {0})

/-- A lift of the argument of the derivative of the inverse. -/
def joa (e : Side) (ζ : ℂ) : ℝ := 2 * (jou e ζ).arg - (1 - jou e ζ ^ 2).arg + e.select (-(2 * π)) 0

variable {e : Side} {z w ζ : ℂ}

theorem half_cap {r : ℝ} (hr : 0 < r) : closure (halfDisk r) = {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  have h : halfDisk r = ball (0:ℂ) r ∩ {z : ℂ | 0 < z.im} := by ext z; exact and_comm
  have hne : (ball (0:ℂ) r ∩ {z : ℂ | 0 < z.im}).Nonempty := ⟨((r/2 : ℝ) : ℂ) * Complex.I, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith, by simp [hr]⟩
  rw [h]
  refine subset_antisymm ?_ fun z hz => ?_
  · refine closure_minimal (fun z hz => ⟨(mem_ball_zero_iff.1 hz.1).le, (show 0 < z.im from hz.2).le⟩) ?_
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  · obtain ⟨w, hw⟩ := hne
    have hl : Tendsto (fun t : ℝ => (1 - t) • z + t • w) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => (1 - t) • z + t • w := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with t ht
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 := norm_add_le ((1 - t) • z) (t • w)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1.le] at h1
      have h2 := mem_ball_zero_iff.1 hw.1
      nlinarith [mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ 1 - t by linarith [ht.2]), mul_lt_mul_of_pos_left h2 ht.1]
    · show 0 < ((1 - t) • z + t • w).im
      have h2 : 0 < w.im := hw.2
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have := mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2]) hz.2
      have := mul_pos ht.1 h2
      linarith

theorem sg_sq (e : Side) : (e.sign : ℂ) * e.sign = 1 := by cases e <;> simp [Side.sign]

theorem tj_im (z : ℂ) : (tj e z).im = z.im * ((Complex.normSq z)⁻¹ - 1) := by
  unfold tj
  simp only [Complex.add_im, Complex.neg_im, Complex.inv_im, Complex.mul_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem tj_eq (h0 : z ≠ 0) : tj e z = ζ ↔ z ^ 2 + (ζ - 2 * (e.sign : ℂ)) * z + 1 = 0 := by
  unfold tj
  constructor
  · rintro rfl; field_simp; ring
  · intro h
    field_simp
    linear_combination -h

theorem tj_inj : InjOn (tj e) (cap1 \ {0}) := by
  rintro z ⟨hz, hz0⟩ w ⟨hw, hw0⟩ h
  replace hz0 : z ≠ 0 := hz0
  replace hw0 : w ≠ 0 := hw0
  have h1 : (z - w) * (1 - z * w) = 0 := by
    unfold tj at h
    have h2 : z + z⁻¹ = w + w⁻¹ := by linear_combination -h
    field_simp at h2
    linear_combination -h2
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have h3 : z * w = 1 := (sub_eq_zero.1 h2).symm
    have h4 : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, h3, norm_one]
    have h5 : ‖z‖ = 1 := by nlinarith [hz.1, hw.1, norm_nonneg z, norm_nonneg w]
    have h6 : w = (starRingEnd ℂ) z := by
      rw [← Complex.inv_eq_conj h5]; exact eq_inv_of_mul_eq_one_right h3
    have h7 : z.im = 0 := by
      have := hw.2; rw [h6, Complex.conj_im] at this
      linarith [hz.2]
    rw [h6]; exact (Complex.conj_eq_iff_im.2 h7).symm

theorem tj_surj (hζ : 0 ≤ ζ.im) : ∃ z ∈ cap1 \ {0}, tj e z = ζ := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 + (ζ - 2 * (e.sign : ℂ)) * z + 1 = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ - 2 * (e.sign : ℂ)) ^ 2 - 4) two_pos
    exact ⟨(-(ζ - 2 * (e.sign : ℂ)) + s) / 2, by linear_combination hs / 4⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hi : z⁻¹ ^ 2 + (ζ - 2 * (e.sign : ℂ)) * z⁻¹ + 1 = 0 := by field_simp; linear_combination hz
  -- one of the two roots is in the closed disc
  obtain ⟨w, hw, hw0, hwn⟩ : ∃ w : ℂ, w ^ 2 + (ζ - 2 * (e.sign : ℂ)) * w + 1 = 0 ∧ w ≠ 0 ∧ ‖w‖ ≤ 1 := by
    rcases le_total ‖z‖ 1 with h | h
    · exact ⟨z, hz, h0, h⟩
    · exact ⟨z⁻¹, hi, inv_ne_zero h0, by rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩
  have hT := (tj_eq hw0).2 hw
  have him : w.im * ((Complex.normSq w)⁻¹ - 1) = ζ.im := by rw [← hT, tj_im]
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
  rcases hwn.lt_or_eq with h | h
  · refine ⟨w, ⟨⟨hwn, ?_⟩, hw0⟩, hT⟩
    have h1 : 0 < (Complex.normSq w)⁻¹ - 1 := by
      rw [sub_pos, one_lt_inv₀ hn, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    by_contra h2
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 h2) h1]
  · rcases le_total 0 w.im with h2 | h2
    · exact ⟨w, ⟨⟨hwn, h2⟩, hw0⟩, hT⟩
    · have hc : w⁻¹ = (starRingEnd ℂ) w := Complex.inv_eq_conj h
      refine ⟨w⁻¹, ⟨⟨by rw [norm_inv, h, inv_one], by rw [hc, Complex.conj_im]; linarith⟩, inv_ne_zero hw0⟩, ?_⟩
      rw [← hT]; unfold tj; rw [inv_inv, add_comm w⁻¹]

theorem jou_spec (hζ : 0 ≤ ζ.im) : jou e ζ ∈ cap1 ∧ jou e ζ ≠ 0 ∧ tj e (jou e ζ) = ζ := by
  have h := tj_surj (e := e) hζ
  exact ⟨(Function.invFunOn_mem h).1, (Function.invFunOn_mem h).2, Function.invFunOn_eq h⟩

theorem jou_tj (hz : z ∈ cap1) (h0 : z ≠ 0) : jou e (tj e z) = z := by
  have h1 : 0 ≤ (tj e z).im := by
    rw [tj_im]
    refine mul_nonneg hz.2 ?_
    rw [sub_nonneg, one_le_inv₀ (Complex.normSq_pos.2 h0), Complex.normSq_eq_norm_sq]
    nlinarith [hz.1, norm_nonneg z]
  obtain ⟨h2, h3, h4⟩ := jou_spec (e := e) h1
  exact tj_inj ⟨h2, h3⟩ ⟨hz, h0⟩ h4

theorem jou_half (hζ : 0 < ζ.im) : jou e ζ ∈ halfDisk 1 := by
  obtain ⟨h1, h2, h3⟩ := jou_spec (e := e) hζ.le
  have h4 : (jou e ζ).im * ((Complex.normSq (jou e ζ))⁻¹ - 1) = ζ.im := by rw [← tj_im (e := e), h3]
  have h5 : (jou e ζ).im ≠ 0 := fun h => by rw [h, zero_mul] at h4; exact hζ.ne h4
  have h6 : ‖jou e ζ‖ ≠ 1 := fun h => by
    rw [Complex.normSq_eq_norm_sq, h] at h4; norm_num at h4; exact hζ.ne h4
  exact ⟨lt_of_le_of_ne h1.2 h5.symm, mem_ball_zero_iff.2 (lt_of_le_of_ne h1.1 h6)⟩

theorem tj_half (hz : z ∈ halfDisk 1) : 0 < (tj e z).im := by
  have h0 : z ≠ 0 := fun h => by have h1 : 0 < z.im := hz.1; rw [h] at h1; exact lt_irrefl _ h1
  rw [tj_im]
  refine mul_pos hz.1 ?_
  rw [sub_pos, one_lt_inv₀ (Complex.normSq_pos.2 h0), Complex.normSq_eq_norm_sq]
  nlinarith [mem_ball_zero_iff.1 hz.2, norm_nonneg z]

/-- The inverse is a conformal bijection of the half-plane onto the half disc. -/
theorem jou_conf (e : Side) : DifferentiableOn ℂ (jou e) H ∧ InjOn (jou e) H ∧ MapsTo (jou e) H (halfDisk 1) := by
  have hm : MapsTo (jou e) H (halfDisk 1) := fun ζ hζ => jou_half hζ
  have hne : ∀ z ∈ halfDisk 1, z ≠ 0 := fun z hz h => by have h1 : 0 < z.im := hz.1; rw [h] at h1; exact lt_irrefl _ h1
  have hsub : halfDisk 1 ⊆ cap1 \ {0} := fun z hz => ⟨⟨(mem_ball_zero_iff.1 hz.2).le, (show 0 < z.im from hz.1).le⟩, hne z hz⟩
  have ho : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hd : DifferentiableOn ℂ (tj e) (halfDisk 1) := fun z hz =>
    ((differentiableAt_id.add (differentiableAt_inv (hne z hz))).neg.add_const _).differentiableWithinAt
  have hb : BijOn (tj e) (halfDisk 1) H := ⟨fun z hz => tj_half hz, tj_inj.mono hsub, fun ζ hζ => ⟨jou e ζ, hm hζ, (jou_spec (le_of_lt hζ)).2.2⟩⟩
  refine ⟨(RingGrowth.differentiableOn_inv ho hd hb).congr fun ζ hζ => ?_, fun ζ hζ ξ hξ h => ?_, hm⟩
  · have h1 := hb.surjOn hζ
    exact tj_inj (hsub (hm hζ)) (hsub (Function.invFunOn_mem h1)) ((jou_spec (le_of_lt hζ)).2.2.trans (Function.invFunOn_eq h1).symm)
  · rw [← (jou_spec (e := e) (le_of_lt hζ)).2.2, h, (jou_spec (le_of_lt hξ)).2.2]

/-- Far points go near the corner. -/
theorem jou_small (hζ : 0 ≤ ζ.im) {R : ℝ} (hR : 0 < R) (h : R + 3 < ‖ζ‖) : ‖jou e ζ‖ < R⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := jou_spec (e := e) hζ
  have h4 : ‖ζ‖ ≤ ‖jou e ζ‖ + ‖jou e ζ‖⁻¹ + 2 := by
    calc ‖ζ‖ = ‖-(jou e ζ + (jou e ζ)⁻¹) + 2 * (e.sign : ℂ)‖ := congrArg norm h3.symm
      _ ≤ ‖jou e ζ + (jou e ζ)⁻¹‖ + ‖2 * (e.sign : ℂ)‖ := by rw [← norm_neg (jou e ζ + (jou e ζ)⁻¹)]; exact norm_add_le _ _
      _ ≤ _ := by
        have h5 := norm_add_le (jou e ζ) (jou e ζ)⁻¹
        rw [norm_inv] at h5
        have h6 : ‖2 * (e.sign : ℂ)‖ = 2 := by cases e <;> simp [Side.sign]
        rw [h6]; linarith
  have h5 : R < ‖jou e ζ‖⁻¹ := by linarith [h1.1]
  exact (lt_inv_comm₀ hR (norm_pos_iff.2 h2)).1 h5

/-- A far point of the ray `e` goes to the other side of the diameter. -/
theorem jou_flank {x : ℝ} (hx : 4 < e.sign * x) : ∃ a ∈ e.opp.ray, |a| ≤ 1 ∧ jou e x = a := by
  obtain ⟨h1, h2, h3⟩ := jou_spec (e := e) (ζ := (x : ℂ)) (by simp)
  set z := jou e x with hz
  have him : z.im * ((Complex.normSq z)⁻¹ - 1) = 0 := by rw [← tj_im (e := e), h3, Complex.ofReal_im]
  have hr : (x : ℂ) = -(z + z⁻¹) + 2 * (e.sign : ℂ) := h3.symm
  have hs : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have h0 : z.im = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · exact h
    · exfalso
      have h5 : Complex.normSq z = 1 := by rw [← inv_inv (Complex.normSq z), sub_eq_zero.1 h, inv_one]
      have h6 : ‖z‖ = 1 := by rw [Complex.normSq_eq_norm_sq] at h5; nlinarith [norm_nonneg z]
      have h7 := congrArg Complex.re hr
      rw [Complex.inv_eq_conj h6] at h7
      simp only [Complex.ofReal_re, Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h7
      have h8 := abs_le.1 ((Complex.abs_re_le_norm z).trans h1.1)
      rw [h7] at hx
      cases e <;> simp only [Side.sign] at hx <;> linarith [h8.1, h8.2]
  have h5 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have h6 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h1.1
  refine ⟨z.re, ?_, h6, h5⟩
  have h7 : z.re ≠ 0 := fun h => h2 (by rw [h5, h, Complex.ofReal_zero])
  have h8 : x = -(z.re + z.re⁻¹) + 2 * e.sign := by
    rw [h5] at hr; exact_mod_cast hr
  show 0 < e.opp.sign * z.re
  rw [h8] at hx
  by_contra hn
  have key : ∀ y : ℝ, 0 < y → -(y + y⁻¹) + 2 ≤ 0 := fun y hy => by
    have := mul_inv_cancel₀ hy.ne'
    nlinarith [sq_nonneg (y - 1), inv_pos.2 hy, mul_nonneg (sq_nonneg (y - 1)) (inv_pos.2 hy).le]
  cases e
  · simp only [Side.sign, Side.opp, one_mul, not_lt] at hn hx
    have h9 := key (-z.re) (by linarith [lt_of_le_of_ne hn h7])
    rw [inv_neg] at h9; linarith
  · simp only [Side.sign, Side.opp, not_lt] at hn hx
    have h9 := key z.re (lt_of_le_of_ne (by linarith) h7.symm)
    linarith

theorem joa_cont (e : Side) : ContinuousOn (joa e) H := by
  obtain ⟨h1, -, h3⟩ := jou_conf e
  have k1 : ContinuousOn (fun ζ => (jou e ζ).arg) H := fun ζ hζ =>
    ContinuousAt.comp_continuousWithinAt (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (h3 hζ).1)))) (h1.continuousOn ζ hζ)
  have k2 : ContinuousOn (fun ζ => (1 - jou e ζ ^ 2).arg) H := fun ζ hζ => by
    have hn : ‖jou e ζ ^ 2‖ < 1 := by
      rw [norm_pow]; have := mem_ball_zero_iff.1 (h3 hζ).2; nlinarith [norm_nonneg (jou e ζ)]
    have hs : 1 - jou e ζ ^ 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by
      have := (Complex.re_le_norm (jou e ζ ^ 2)).trans_lt hn
      rw [Complex.sub_re, Complex.one_re]; linarith))
    exact ContinuousAt.comp_continuousWithinAt (f := fun ζ => 1 - jou e ζ ^ 2) (Complex.continuousAt_arg hs)
      (continuousWithinAt_const.sub ((h1.continuousOn ζ hζ).pow 2))
  exact ((continuousOn_const.mul k1).sub k2).add continuousOn_const

end IGBlueprint.Lib.N79_1FedRch
