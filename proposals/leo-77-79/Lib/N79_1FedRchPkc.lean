import IGBlueprint.Lib.N79_1FedRchJlm
import IGBlueprint.Lib.N9_4CutLocal

/-!
# `PockStep` of node 79.1: a chart of the closed half-plane from a map of the closed half disc

`thru e`: the map `tj e`, from the closed half disc onto the closed half-plane with its point at infinity. `pch e F`: the map `F` of the closed half disc,
read in the half-plane. It is continuous and injective when `F` is (`pch_cont`, `pch_inj`), because `thru e` is a continuous bijection of compact spaces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib

variable {e : Side} {F : ℂ → ℂ} {z ζ : ℂ}

theorem cap1_compact : IsCompact cap1 := by
  have : cap1 = closedBall (0:ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by ext z; simp [cap1]
  rw [this]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem zero_cap : (0:ℂ) ∈ cap1 := ⟨by simp, by simp⟩

/-- The closed half disc onto the closed half-plane. -/
def thru (e : Side) (z : ℂ) : Sph := if z = 0 then pole else pt (tj e z)

theorem thru_zero : thru e 0 = pole := ite_eq_left rfl

theorem thru_ne (h : z ≠ 0) : thru e z = pt (tj e z) := ite_eq_right h

theorem tj_big : Tendsto (tj e) (𝓝[≠] (0:ℂ)) (coclosedCompact ℂ) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ => ‖z⁻¹‖ - 3) (𝓝[≠] (0:ℂ)) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_atTop_iff_cobounded.2 tendsto_inv₀_nhdsNE_zero)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos)] with z hz
  have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h3 : ‖2 * (e.sign : ℂ)‖ = 2 := by cases e <;> simp [Side.sign]
  have h4 : z⁻¹ = -tj e z + (-z + 2 * (e.sign : ℂ)) := by unfold tj; ring
  have h5 := norm_add_le (-tj e z) (-z + 2 * (e.sign : ℂ))
  have h6 := norm_add_le (-z) (2 * (e.sign : ℂ))
  rw [← h4, norm_neg] at h5
  rw [norm_neg, h3] at h6
  show ‖z⁻¹‖ - 3 ≤ ‖tj e z‖
  linarith

theorem thru_cont (e : Side) : Continuous (thru e) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : z = 0
  · subst h
    rw [continuousAt_iff_punctured_nhds, thru_zero]
    refine (OnePoint.tendsto_coe_infty.comp (tj_big (e := e))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (thru_ne hz).symm
  · have h1 : ContinuousAt (fun z => pt (tj e z)) z :=
      OnePoint.continuous_coe.continuousAt.comp (((continuousAt_id.add (continuousAt_inv₀ h)).neg).add continuousAt_const)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with w hw using (thru_ne hw).symm

theorem jou_ne_pole : pt ζ ≠ pole := OnePoint.coe_ne_infty _

theorem cap_im (hz : z ∈ cap1) (h : z ≠ 0) : 0 ≤ (tj e z).im := by
  rw [tj_im]
  refine mul_nonneg hz.2 (sub_nonneg.2 ((one_le_inv₀ (Complex.normSq_pos.2 h)).2 ?_))
  rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hz.1

theorem shut_cases {q : Sph} (hq : q ∈ closure half) : q = pole ∨ ∃ ζ : ℂ, 0 ≤ ζ.im ∧ q = pt ζ := by
  induction q using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe ζ => exact Or.inr ⟨ζ, N9_4.pt_mem_closure_half.1 hq, rfl⟩

theorem thru_bij (e : Side) : BijOn (thru e) cap1 (closure half) := by
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun q hq => ?_⟩
  · by_cases h : z = 0
    · rw [h, thru_zero]; exact N1_1.pole_mem_closure_half
    · rw [thru_ne h]; exact N9_4.pt_mem_closure_half.2 (cap_im hz h)
  · by_cases h1 : z = 0 <;> by_cases h2 : w = 0
    · rw [h1, h2]
    · rw [h1, thru_zero, thru_ne h2] at h; exact (jou_ne_pole h.symm).elim
    · rw [h2, thru_zero, thru_ne h1] at h; exact (jou_ne_pole h).elim
    · rw [thru_ne h1, thru_ne h2] at h
      exact tj_inj ⟨hz, h1⟩ ⟨hw, h2⟩ (OnePoint.coe_injective h)
  · rcases shut_cases hq with rfl | ⟨ζ, h, rfl⟩
    · exact ⟨0, zero_cap, thru_zero⟩
    · obtain ⟨h1, h2, h3⟩ := jou_spec (e := e) h
      exact ⟨_, h1, by rw [thru_ne h2, h3]⟩

/-- The map `F` of the half disc, read in the half-plane. -/
def pch (e : Side) (F : ℂ → ℂ) : SphereMap := fun q => if q = pole then pt (F 0) else pt (F (jou e (value q)))

theorem pch_pole : pch e F pole = pt (F 0) := ite_eq_left rfl

theorem pch_pt : pch e F (pt ζ) = pt (F (jou e ζ)) := ite_eq_right jou_ne_pole

theorem pch_thru (hz : z ∈ cap1) : pch e F (thru e z) = pt (F z) := by
  by_cases h : z = 0
  · rw [h, thru_zero, pch_pole]
  · rw [thru_ne h, pch_pt, jou_tj hz h]

theorem pch_cont (hF : ContinuousOn F cap1) : ContinuousOn (pch e F) (closure half) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have h1 : ContinuousOn (fun z => pt (F z)) cap1 := OnePoint.continuous_coe.comp_continuousOn hF
  have h2 : IsCompact (cap1 ∩ (fun z => pt (F z)) ⁻¹' C) :=
    cap1_compact.of_isClosed_subset (h1.preimage_isClosed_of_isClosed cap1_compact.isClosed hC) inter_subset_left
  refine ⟨thru e '' (cap1 ∩ (fun z => pt (F z)) ⁻¹' C), (h2.image (thru_cont e)).isClosed, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hq'⟩
    obtain ⟨z, hz, rfl⟩ := (thru_bij e).surjOn hq'
    refine ⟨⟨z, ⟨hz, ?_⟩, rfl⟩, hq'⟩
    show pt (F z) ∈ C
    rw [← pch_thru (e := e) hz]; exact hq
  · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hq'⟩
    refine ⟨?_, hq'⟩
    show pch e F (thru e z) ∈ C
    rw [pch_thru hz]; exact hzC

theorem pch_inj (hF : InjOn F cap1) : InjOn (pch e F) (closure half) := by
  intro p hp q hq h
  obtain ⟨z, hz, rfl⟩ := (thru_bij e).surjOn hp
  obtain ⟨w, hw, rfl⟩ := (thru_bij e).surjOn hq
  rw [pch_thru hz, pch_thru hw] at h
  rw [hF hz hw (OnePoint.coe_injective h)]

/-! ### The two rays -/

/-- The ray on the other side is the image of the segment from `0` to `e.sign`. -/
theorem jou_wall {x : ℝ} (hx : x ∈ e.opp.ray) : ∃ a : ℝ, a ∈ e.ray ∧ |a| < 1 ∧ jou e x = a := by
  obtain ⟨h1, h2, h3⟩ := jou_spec (e := e) (ζ := (x : ℂ)) (by simp)
  set z := jou e x with hz
  have him : z.im * ((Complex.normSq z)⁻¹ - 1) = 0 := by rw [← tj_im (e := e), h3, Complex.ofReal_im]
  have hr : (x : ℂ) = -(z + z⁻¹) + 2 * (e.sign : ℂ) := h3.symm
  have hx' : e.sign * x < 0 := by
    have : 0 < e.opp.sign * x := hx
    cases e <;> simp only [Side.opp, Side.sign] at this ⊢ <;> linarith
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
      cases e <;> simp only [Side.sign] at h7 hx' <;> linarith [h8.1, h8.2]
  have h5 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have h6 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h1.1
  have h7 : z.re ≠ 0 := fun h => h2 (by rw [h5, h, Complex.ofReal_zero])
  have h8 : z.re * x = -(z.re ^ 2 + 1) + 2 * e.sign * z.re := by
    have h9 : x = -(z.re + z.re⁻¹) + 2 * e.sign := by rw [h5] at hr; exact_mod_cast hr
    rw [h9]; field_simp
  have h10 := abs_le.1 h6
  have h11 : z.re * x < 0 := by
    have h12 : z.re ≠ e.sign := fun h => by
      rw [h] at h8; cases e <;> simp only [Side.sign] at h8 hx' <;> linarith
    have h13 : 0 < (z.re - e.sign) ^ 2 := by have := sub_ne_zero.2 h12; positivity
    have h14 : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
    nlinarith
  have h15 : z.re ∈ e.ray := by
    show 0 < e.sign * z.re
    cases e <;> simp only [Side.sign] at hx' ⊢ <;> by_contra hn <;> nlinarith
  refine ⟨z.re, h15, lt_of_le_of_ne h6 fun h => ?_, h5⟩
  have h16 : z.re = e.sign := by
    have : 0 < e.sign * z.re := h15
    rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h] at this ⊢ <;> cases e <;> simp only [Side.sign] at this ⊢ <;> linarith
  rw [h16] at h8
  cases e <;> simp only [Side.sign] at h8 hx' <;> linarith

theorem wall_back {a : ℝ} (ha : a ∈ e.ray) (h1 : |a| < 1) : ∃ x ∈ e.opp.ray, jou e (x : ℝ) = a := by
  have h0 : a ≠ 0 := by rintro rfl; simp [Side.ray] at ha
  have hc : (a : ℂ) ∈ cap1 := ⟨by rw [Complex.norm_real]; exact h1.le, by simp⟩
  have h2 := jou_tj (e := e) hc (Complex.ofReal_ne_zero.2 h0)
  have h3 : tj e a = ((-(a + a⁻¹) + 2 * e.sign : ℝ) : ℂ) := by unfold tj; push_cast; ring
  rw [h3] at h2
  refine ⟨_, ?_, h2⟩
  have ha' : 0 < e.sign * a := ha
  have h4 := abs_lt.1 h1
  have h5 : a * (-(a + a⁻¹) + 2 * e.sign) = -(a - e.sign) ^ 2 := by
    have : e.sign ^ 2 = 1 := by cases e <;> norm_num [Side.sign]
    field_simp; linear_combination this
  have h6 : 0 < (a - e.sign) ^ 2 := by
    have : a - e.sign ≠ 0 := by cases e <;> simp only [Side.sign] <;> intro h <;> linarith [h4.1, h4.2]
    positivity
  show 0 < e.opp.sign * _
  set x := -(a + a⁻¹) + 2 * e.sign
  cases e <;> simp only [Side.opp, Side.sign] at ha' ⊢ <;> by_contra hn <;> nlinarith

end IGBlueprint.Lib.N79_1FedRch
