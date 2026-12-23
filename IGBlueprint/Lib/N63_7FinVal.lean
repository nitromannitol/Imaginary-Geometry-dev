import IGBlueprint.Lib.N63_7FinDst
import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 63.7: a univalent map of a half-disk is a valid shared end

`valid_of`: the map `z ↦ G (R z)` of the half-disk of radius 2 is a valid shared end, if `G` is univalent on a half-disk of radius `ρ > 2R`, real on
the diameter, with an angle which vanishes there. The curve from infinity to the top of the arc: the vertical ray to the highest point of a larger arc,
then inside the image of the larger half-disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib

/-- The properties of the map. -/
structure Bch (G : ℂ → ℂ) (α : ℂ → ℝ) (ρ : ℝ) : Prop where
  cont : ContinuousOn G (hd0 ρ)
  inj : InjOn G (hd0 ρ)
  hol : DifferentiableOn ℂ G (halfDisk ρ)
  up : MapsTo G (halfDisk ρ) H
  re : ∀ z ∈ hd0 ρ, z.im = 0 → (G z).im = 0
  lift : Lift (halfDisk ρ) G α
  arg0 : ∀ x ∈ hd0 ρ, x.im = 0 → Tendsto α (𝓝[halfDisk ρ] x) (𝓝 0)

/-- The shared end. -/
def shd (G : ℂ → ℂ) (α : ℂ → ℝ) (R : ℝ) : SharedEnd := ⟨fun x => pt (G ((R:ℂ) * value x)), fun z => α (R * z), .right⟩

variable {G : ℂ → ℂ} {α : ℂ → ℝ} {ρ R : ℝ}

theorem cap_im {z : ℂ} (hz : z ∈ closure (halfDisk 2)) : 0 ≤ z.im ∧ ‖z‖ ≤ 2 := by
  have h1 : closure (halfDisk 2) ⊆ {z | 0 ≤ z.im} ∩ closedBall 0 2 :=
    closure_minimal (fun w hw => ⟨(show 0 < w.im from hw.1).le, ball_subset_closedBall hw.2⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
  exact ⟨(h1 hz).1, mem_closedBall_zero_iff.1 (h1 hz).2⟩

theorem scale_mem (hR : 0 < R) {z : ℂ} {a : ℝ} (h : 0 ≤ z.im) (hz : ‖z‖ ≤ a) (ha : a * R < ρ) : (R:ℂ) * z ∈ hd0 ρ := by
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith
  · show 0 ≤ ((R:ℂ) * z).im
    rw [Complex.im_ofReal_mul]; positivity

theorem scale_half (hR : 0 < R) {z : ℂ} {a : ℝ} (h : 0 < z.im) (hz : ‖z‖ ≤ a) (ha : a * R < ρ) : (R:ℂ) * z ∈ halfDisk ρ := by
  refine ⟨?_, (scale_mem hR h.le hz ha).1⟩
  show 0 < ((R:ℂ) * z).im
  rw [Complex.im_ofReal_mul]; positivity

/-- **The curve to the top of the arc.** -/
theorem exists_way (h : Bch G α ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) : ∃ C : Curve, C.start = pole ∧ C.finish = pt (G (R * (2 * Complex.I))) ∧
    C.openTrace ⊆ half \ (fun z : ℂ => pt (G (R * z))) '' closure (halfDisk 2) := by
  obtain ⟨a, ha2, haR⟩ : ∃ a : ℝ, 2 < a ∧ a * R < ρ := by
    refine ⟨(2 + ρ / R) / 2, ?_, ?_⟩
    · have : 2 < ρ / R := by rwa [lt_div_iff₀ hR]
      linarith
    · have : ρ / R * R = ρ := div_mul_cancel₀ _ hR.ne'
      nlinarith
  -- the highest point
  set B : Set ℂ := closedBall 0 a ∩ {z | 0 ≤ z.im} with hB
  have hBc : IsCompact B := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hmap : ∀ z ∈ B, (R:ℂ) * z ∈ hd0 ρ := fun z hz => scale_mem hR hz.2 (mem_closedBall_zero_iff.1 hz.1) haR
  have hGB : ContinuousOn (fun z : ℂ => G (R * z)) B := h.cont.comp (continuous_const.mul continuous_id).continuousOn hmap
  obtain ⟨z₀, hz₀, hmax⟩ := hBc.exists_isMaxOn (f := fun z : ℂ => (G (R * z)).im) ⟨Complex.I, by
    refine ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by simp⟩⟩ (Complex.continuous_im.comp_continuousOn hGB)
  have hpos : 0 < (G (R * z₀)).im := by
    have h1 : 0 < (G (R * Complex.I)).im := h.up (scale_half hR (z := Complex.I) (a := a) (by simp) (by simp; linarith) haR)
    exact h1.trans_le (hmax (show Complex.I ∈ B from ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by simp⟩))
  have him : 0 < z₀.im := (show 0 ≤ z₀.im from hz₀.2).lt_of_ne fun e => by
    have := h.re _ (hmap z₀ hz₀) (by rw [Complex.im_ofReal_mul, ← e, mul_zero])
    exact hpos.ne' this
  have hnorm : ‖z₀‖ = a := by
    refine (mem_closedBall_zero_iff.1 hz₀.1).antisymm (not_lt.1 fun hlt => ?_)
    have hU : IsOpen (halfDisk (a * R)) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
    have hUs : halfDisk (a * R) ⊆ halfDisk ρ := fun w hw => ⟨hw.1, ball_subset_ball haR.le hw.2⟩
    have hO := QuantumZipper.CA.isOpen_image_of_injOn' hU (h.hol.mono hUs) (h.inj.mono fun w hw => mem_half (hUs hw))
    have hm : G (R * z₀) ∈ G '' halfDisk (a * R) := ⟨_, ⟨by show 0 < (_:ℂ).im; rw [Complex.im_ofReal_mul]; positivity, mem_ball_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith)⟩, rfl⟩
    have h1 : Tendsto (fun t : ℝ => G (R * z₀) + t * Complex.I) (𝓝[>] 0) (𝓝 (G (R * z₀))) := by
      have : Tendsto (fun t : ℝ => G (R * z₀) + (t:ℂ) * Complex.I) (𝓝 0) (𝓝 (G (R * z₀) + ((0:ℝ):ℂ) * Complex.I)) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨w, hw, hwe⟩, ht⟩ := ((h1.eventually (hO.mem_nhds hm)).and eventually_mem_nhdsWithin).exists
    have hw' : (R:ℂ) * (w / R) = w := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hR.ne')
    have h2 : w / R ∈ B := by
      constructor
      · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
        exact (mem_ball_zero_iff.1 hw.2).le
      · show 0 ≤ (w / R).im
        rw [Complex.div_ofReal_im]; exact div_nonneg (show 0 < w.im from hw.1).le hR.le
    have h3 := hmax h2
    have h4 : (G (R * (w / R))).im ≤ (G (R * z₀)).im := h3
    rw [hw', hwe] at h4
    simp at h4
    exact absurd ht (not_lt.2 h4)
  -- the part inside the larger half-disk
  have hθ : z₀.arg ∈ Ioo 0 π := ⟨(Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun e => him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2,
    (Complex.arg_le_pi _).lt_of_ne fun e => him.ne' (Complex.arg_eq_pi_iff.1 e).2⟩
  let q : ℝ → ℂ := fun t => ((a + t * (2 - a) : ℝ) : ℂ) * Complex.exp (((z₀.arg + t * (π/2 - z₀.arg) : ℝ) : ℂ) * Complex.I)
  have hq0 : q 0 = z₀ := by
    have := Complex.norm_mul_exp_arg_mul_I z₀
    show ((a + 0 * (2 - a) : ℝ) : ℂ) * Complex.exp (((z₀.arg + 0 * (π/2 - z₀.arg) : ℝ) : ℂ) * Complex.I) = z₀
    rw [zero_mul, zero_mul, add_zero, add_zero, ← hnorm]; exact this
  have hq1 : q 1 = 2 * Complex.I := by
    show ((a + 1 * (2 - a) : ℝ) : ℂ) * Complex.exp (((z₀.arg + 1 * (π/2 - z₀.arg) : ℝ) : ℂ) * Complex.I) = _
    rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  have hqn : ∀ t ∈ Icc (0:ℝ) 1, ‖q t‖ = a + t * (2 - a) := fun t ht => by
    show ‖((a + t * (2 - a) : ℝ) : ℂ) * _‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    nlinarith [ht.1, ht.2]
  have hqi : ∀ t ∈ Icc (0:ℝ) 1, 0 < (q t).im := fun t ht => by
    show 0 < (((a + t * (2 - a) : ℝ) : ℂ) * _).im
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    refine mul_pos (by nlinarith [ht.1, ht.2]) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · nlinarith [ht.1, ht.2, hθ.1, hθ.2, Real.pi_pos]
    · nlinarith [ht.1, ht.2, hθ.1, hθ.2, Real.pi_pos]
  have hqc : Continuous q := by fun_prop
  have hqB : ∀ t ∈ Icc (0:ℝ) 1, q t ∈ B := fun t ht => ⟨mem_closedBall_zero_iff.2 (by rw [hqn t ht]; nlinarith [ht.1]), (hqi t ht).le⟩
  -- the ray
  set y := (G (R * z₀)).im with hy
  let e : ℝ → ℂ := fun t => 2 * t * (G (R * z₀) - Complex.I) + Complex.I
  have hei : ∀ t ∈ Icc (0:ℝ) (1/2), 0 < (e t).im := fun t ht => by
    have : (e t).im = 2 * t * (y - 1) + 1 := by
      show (2 * (t:ℂ) * (G (R * z₀) - Complex.I) + Complex.I).im = _
      rw [show (2 * (t:ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.im_ofReal_mul]; simp [hy]
    rw [this]
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1]; linarith
    · have := mul_nonneg ht.1 hpos.le
      nlinarith
  have he0 : ∀ t ∈ Icc (0:ℝ) (1/2), e t ≠ 0 := fun t ht h0 => by have := hei t ht; rw [h0] at this; exact lt_irrefl _ this
  have hray : ∀ t ∈ Ioc (0:ℝ) (1/2), exchange (pt (-(2 * t) / e t)) = pt (G (R * z₀) + ((1 / (2 * t) - 1 : ℝ) : ℂ) * Complex.I) := fun t ht => by
    have h1 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
    have h2 := he0 t ⟨ht.1.le, ht.2⟩
    rw [N33_1Fin.exchange_pt (div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero h1)) h2)]
    congr 1
    rw [inv_div, div_neg, neg_neg]
    show (2 * (t:ℂ) * (G (R * z₀) - Complex.I) + Complex.I) / (2 * t) = _
    push_cast; field_simp; ring
  let f : ℝ → Sph := fun t => if t ≤ 1/2 then exchange (pt (-(2 * t) / e t)) else pt (G (R * q (2 * t - 1)))
  have hf1 : ∀ t ∈ Icc (0:ℝ) (1/2), f t = exchange (pt (-(2 * t) / e t)) := fun t ht => ite_eq_left ht.2
  have hf2 : ∀ t ∈ Icc (1/2:ℝ) 1, f t = pt (G (R * q (2 * t - 1))) := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, hf1 _ ⟨by norm_num, le_rfl⟩, hray _ ⟨by norm_num, le_rfl⟩, show (2 * (1/2) - 1 : ℝ) = 0 by norm_num, hq0]
      norm_num
    · exact ite_eq_right (not_le.2 h1)
  have hfc : ContinuousOn f (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (N17_2Rev.continuous_exchange.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn ?_)) hf1
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => he0 t ht
    · refine ContinuousOn.congr (OnePoint.continuous_coe.comp_continuousOn ?_) hf2
      exact hGB.comp (hqc.comp (by fun_prop)).continuousOn fun t ht => hqB _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hfc
  refine ⟨Curve.ofFun f, ?_, ?_, ?_⟩
  · rw [hφ.start, hf1 0 ⟨le_rfl, by norm_num⟩]; simp [N33_1Fin.exchange_zero]
  · rw [hφ.finish, hf2 1 ⟨by norm_num, le_rfl⟩, show (2 * 1 - 1 : ℝ) = 1 by norm_num, hq1]
  · refine hφ.openTrace.trans ?_
    rintro _ ⟨t, ht, rfl⟩
    have hsub : closure (halfDisk 2) ⊆ B := fun w hw => ⟨mem_closedBall_zero_iff.2 ((cap_im hw).2.trans ha2.le), (cap_im hw).1⟩
    rcases le_or_gt t (1/2) with h1 | h1
    · rw [hf1 t ⟨ht.1.le, h1⟩, hray t ⟨ht.1, h1⟩]
      have h2 : 0 ≤ 1 / (2 * t) - 1 := by
        rw [sub_nonneg, le_div_iff₀ (by linarith [ht.1])]; linarith
      have h3 : (G (R * z₀) + ((1 / (2 * t) - 1 : ℝ) : ℂ) * Complex.I).im = y + (1 / (2 * t) - 1) := by
        rw [Complex.add_im, Complex.im_ofReal_mul]; simp [hy]
      refine ⟨⟨_, by show 0 < (_:ℂ).im; rw [h3]; linarith, rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      have h4 := OnePoint.coe_injective he
      have h5 : (G (R * w)).im ≤ y := hmax (hsub hw)
      rw [h4, h3] at h5
      have h6 : 1 / (2 * t) - 1 = 0 := by linarith
      have h7 : G (R * w) = G (R * z₀) := by rw [h4, h6]; simp
      have h8 := h.inj (hmap w (hsub hw)) (hmap z₀ hz₀) h7
      have h9 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h8
      have := (cap_im hw).2
      rw [h9, hnorm] at this; linarith
    · rw [hf2 t ⟨h1.le, ht.2.le⟩]
      have h2 : 2 * t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨⟨_, h.up (scale_half hR (hqi _ h2) (mem_closedBall_zero_iff.1 (hqB _ h2).1) haR), rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      have h8 := h.inj (hmap w (hsub hw)) (hmap _ (hqB _ h2)) (OnePoint.coe_injective he)
      have h9 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h8
      have := (cap_im hw).2
      rw [h9, hqn _ h2] at this
      nlinarith [ht.2]

/-- **The shared end is valid.** -/
theorem valid_of (h : Bch G α ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) : (shd G α R).valid := by
  have hR0 : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hcl : ∀ z ∈ closure (halfDisk 2), (R:ℂ) * z ∈ hd0 ρ := fun z hz => scale_mem hR (cap_im hz).1 (cap_im hz).2 hRρ
  have hop : ∀ z ∈ halfDisk 2, (R:ℂ) * z ∈ halfDisk ρ := fun z hz => scale_half hR hz.1 (mem_ball_zero_iff.1 hz.2).le hRρ
  have hd : ∀ z ∈ halfDisk 2, HasDerivAt (fun z : ℂ => G (R * z)) (deriv G (R * z) * R) z := fun z hz => by
    have ho : IsOpen (halfDisk ρ) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
    have h1 := (h.hol.differentiableAt (ho.mem_nhds (hop z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (R:ℂ) * z) R z := by simpa using (hasDerivAt_id z).const_mul (R:ℂ)
    exact HasDerivAt.comp (h₂ := G) z h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.comp_continuousWithinAt (g := pt) (f := fun x => G ((R:ℂ) * value x)) OnePoint.continuous_coe.continuousAt ?_
    refine ContinuousWithinAt.comp (g := G) (t := hd0 ρ) (h.cont _ (hcl z hz)) ?_ ?_
    · exact (continuousAt_const.mul (N1_1.continuousAt_value z)).continuousWithinAt
    · rintro _ ⟨w, hw, rfl⟩; exact hcl w hw
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    exact congrArg pt (mul_left_cancel₀ hR0 (h.inj (hcl z hz) (hcl w hw) (OnePoint.coe_injective e)))
  · exact fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    rw [N63_6Fin.cap_points] at hz
    exact ⟨_, h.up (hop z hz), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, h.up (scale_half hR hz.2 (mem_sphere_zero_iff_norm.1 hz.1).le hRρ), rfl⟩
  · refine ⟨h.lift.1.comp (continuous_const.mul continuous_id).continuousOn hop, fun z hz => ?_⟩
    have h1 := h.lift.2 _ (hop z hz)
    show ArgOf (α (R * z)) (deriv (fun z : ℂ => G (R * z)) z)
    rw [(hd z hz).deriv]
    refine ⟨mul_ne_zero h1.1 hR0, ?_⟩
    conv_lhs => rw [h1.2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; push_cast; ring
  · intro x hx
    have hx' : (R:ℂ) * x ∈ hd0 ρ := scale_mem hR (a := 2) (by simp) (by rw [Complex.norm_real]; exact (abs_lt.2 hx).le) hRρ
    have h0 : ((R:ℂ) * x).im = 0 := by simp
    refine ⟨⟨(G (R * x)).re, congrArg pt (Complex.ext rfl ?_)⟩, ?_⟩
    · rw [Complex.ofReal_im]; exact (h.re _ hx' h0).symm
    · refine (h.arg0 _ hx' h0).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hop⟩)
      exact ((continuous_const.mul continuous_id).tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
  · obtain ⟨C, h1, h2, h3⟩ := exists_way h hR hRρ
    refine ⟨C, h1, ?_, h3.trans fun x hx => ⟨hx.1, fun hn => hx.2 ?_⟩⟩
    · rw [h2]; show _ = pt (G (R * ((2:ℝ) * Complex.I))); push_cast; rfl
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hn
      exact ⟨z, hz, e⟩

end IGBlueprint.Lib.N63_7Fin
