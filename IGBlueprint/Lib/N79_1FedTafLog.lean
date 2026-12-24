import IGBlueprint.Lib.N79_1FedChaFld

/-!
# `follows_edge` of node 79.1: the disk field read in the cover

`logRead`: the disk field in the logarithmic coordinate, in a half disc about a real point. `CapCh`: the logarithmic coordinate of a cap, continued by
reflection. `CapCh.field`: the reading in the cover is the reading of the field of the cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv argDiv isOpen_H convex_H)

variable {q st c ε x₁ δ : ℝ} {o : Opening} {Υ : ℂ → ℂ} {A : ℂ → ℝ}

/-- The disk field in the logarithmic coordinate. -/
def logRead (q st c ε : ℝ) (φ : DiskField) : Fld (halfDisc c ε) :=
  pullAdd (halfDisc c ε) (fun ζ => Complex.exp (Complex.I * ζ)) (fun ζ => st * ζ.re - chi q * (ζ.re + π / 2)) φ

theorem exp_inj (hε : ε ≤ π) : InjOn (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) (points (halfDisc c ε)) := fun a ha b hb e => by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b) from e)
  have h1 : a = b + ((n * (2 * π) : ℝ) : ℂ) := mul_left_cancel₀ Complex.I_ne_zero (by rw [hn]; push_cast; ring)
  have h2 : ‖a - b‖ < 2 * π := by
    have := norm_sub_le (a + c) (b + c)
    rw [add_sub_add_right_eq_sub] at this
    linarith [(mem_hd.1 ha).2, (mem_hd.1 hb).2]
  rw [h1, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h2
  have h3 : |(n : ℝ)| < 1 := by
    by_contra h
    nlinarith [Real.two_pi_pos, not_lt.1 h]
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h1, h4]; simp

theorem exp_maps : MapsTo (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) (points (halfDisc c ε)) (points dWin) := fun ζ hζ => by
  rw [disk_pts]
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_exp]
  have : (Complex.I * ζ).re = -ζ.im := by simp
  rw [this, Real.exp_lt_one_iff]
  linarith [(mem_hd.1 hζ).1]

theorem exp_diff : Differentiable ℂ fun ζ : ℂ => Complex.exp (Complex.I * ζ) := by fun_prop

theorem arg_cont {S : Set ℂ} : ContinuousOn (fun ζ : ℂ => st * ζ.re - chi q * (ζ.re + π / 2)) S :=
  ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul (Complex.continuous_re.add continuous_const))).continuousOn

theorem logRead_meas (hε : ε ≤ π) : Measurable (logRead q st c ε) :=
  N25_6Fin.measurable_pull exp_diff.differentiableOn (exp_inj hε) exp_maps arg_cont

/-- The logarithmic coordinate of the cap near the real point `x₁`. -/
structure CapCh (o : Opening) (Υ : ℂ → ℂ) (x₁ δ : ℝ) : Prop where
  good : Good Υ x₁ δ
  sub : ∀ z ∈ ball (x₁ : ℂ) δ, ‖z‖ < o.R
  eq : ∀ z ∈ ball (x₁ : ℂ) δ, 0 ≤ z.im → Υ z = capT o z

theorem exists_cap (hv : o.valid) (hx : |x₁| < o.R) : ∃ (Υ : ℂ → ℂ) (δ : ℝ), CapCh o Υ x₁ δ := by
  have hR := hv.2.1
  set δ := o.R - |x₁| with hδ
  have hsub : ∀ z ∈ ball (x₁ : ℂ) δ, ‖z‖ < o.R := fun z hz => by
    have h1 : ‖z - x₁‖ < δ := mem_ball_iff_norm.1 hz
    have h2 := norm_add_le (z - x₁) (x₁ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have h3 : ball (x₁ : ℂ) δ ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => by rw [mem_ball_zero_iff]; linarith [hsub z hz]
  obtain ⟨Υ, h1, h2⟩ := exists_ext (ψ := capT o) (x := x₁) (show 0 < δ by linarith) ((cap_diff hv).mono (inter_subset_right.trans h3))
    ((cap_inj hv).mono (inter_subset_inter_right _ h3)) ((cap_diff hv).continuousOn.mono (inter_subset_right.trans h3))
    (fun z hz h0 => by
      have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
      rw [e] at hz ⊢
      exact cap_real hv (h3 hz)) fun z hz => cap_up hv (h3 hz.2) hz.1
  exact ⟨Υ, δ, h1, hsub, h2⟩

variable (L : CapCh o Υ x₁ δ) (hv : o.valid)
include L hv

theorem CapCh.ball3 {z : ℂ} (hz : z ∈ ball (x₁ : ℂ) δ) : z ∈ ball (0 : ℂ) (3 * o.R) := by
  rw [mem_ball_zero_iff]; linarith [L.sub z hz, hv.2.1]

/-- **The turning.** -/
theorem CapCh.turning (a1 : ContinuousOn A (ball (x₁ : ℂ) δ)) (a2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (A z) (deriv Υ z)) (a3 : A x₁ = 0)
    {z : ℂ} (hz : z ∈ ball (x₁ : ℂ) δ) (h : 0 < z.im) : (o.dlift z).im = (capT o z).re + π / 2 + A z := by
  have hxB : (x₁ : ℂ) ∈ ball (x₁ : ℂ) δ := mem_ball_self L.good.cht.pos
  have hx3 := L.ball3 hv hxB
  let B : Set ℂ := H ∩ ball (x₁ : ℂ) δ
  have hBo : IsOpen B := isOpen_H.inter isOpen_ball
  have hBc : IsPreconnected B := (convex_H.inter (convex_ball _ _)).isPreconnected
  obtain ⟨-, d1, -, d3⟩ := N24_1.opening_log_specs o hv.2.1 hv.2.2.1
  let K : ℂ → ℝ := fun z => (capT o z).re + π / 2 + A z - (o.dlift z).im
  have hKc : ContinuousOn K (ball (x₁ : ℂ) δ) := by
    have h3 : ball (x₁ : ℂ) δ ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => L.ball3 hv hz
    exact (((Complex.continuous_re.comp_continuousOn ((cap_diff hv).continuousOn.mono h3)).add continuousOn_const).add a1).sub
      (Complex.continuous_im.comp_continuousOn (d1.continuousOn.mono h3))
  have hKz : ∀ z ∈ B, ∃ n : ℤ, K z = n * fullTurn := fun z hz => by
    have hY := (L.good.cht.diff.differentiableAt (isOpen_ball.mem_nhds hz.2)).hasDerivAt
    have h1 := (hY.const_mul Complex.I).cexp
    have h3 : deriv o.f z = Complex.exp (Complex.I * Υ z) * (Complex.I * deriv Υ z) := by
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [hBo.mem_nhds hz] with u hu
      rw [L.eq u hu.2 (le_of_lt hu.1), cap_exp hv (L.ball3 hv hu.2)]
    have hI : ArgOf (π / 2) Complex.I := by
      have h2 : ArgOf Complex.I.arg Complex.I := N27_1Fin.argOf_arg Complex.I_ne_zero
      rwa [Complex.arg_I] at h2
    have b1 := argMul (N27_1Fin.argOf_im (L := Complex.I * Υ z) rfl) (argMul hI (a2 z hz.2))
    rw [← h3, L.eq z hz.2 (le_of_lt hz.1)] at b1
    obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff b1 (N27_1Fin.argOf_im (d3 z (L.ball3 hv hz.2)))
    refine ⟨n, ?_⟩
    rw [← hn]
    show (capT o z).re + π / 2 + A z - _ = _
    simp; ring
  have hB : ∀ᶠ z in 𝓝[H] (x₁ : ℂ), z ∈ B := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB)] with z h1 h2 using ⟨h1, h2⟩
  have t7 : Tendsto K (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have h1 := ((hKc.continuousAt (isOpen_ball.mem_nhds hxB)).tendsto).mono_left (nhdsWithin_le_nhds (s := H))
    have h3 := (N24_1.opening_real_arguments o hv.2.1 hv.2.2.1 x₁ (real_in.1 hx3)).2.2
    have h4 : K x₁ = 0 := by
      show (capT o x₁).re + π / 2 + A x₁ - (o.dlift x₁).im = 0
      rw [cap_re, h3, a3]; ring
    rwa [h4] at h1
  have hne : (𝓝[H] (x₁ : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : (H : Set ℂ) = Complex.im ⁻¹' Ioi 0 := rfl
    rw [this, Complex.closure_preimage_im, closure_Ioi]
    simp
  have h0 : K z = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hB.mono fun u hu =>
    N29_1.connected_turn_constant hBc (hKc.mono inter_subset_right) hKz (show z ∈ B from ⟨h, hz⟩) hu)) t7
  have h1 : (capT o z).re + π / 2 + A z - (o.dlift z).im = 0 := h0
  linarith

/-- **The reading in the cover is the reading of the field of the cap.** -/
theorem CapCh.field {C : ℝ} (hs : o.a.strength q = st) (hcal : o.calibration q 0 C = 0) (a1 : ContinuousOn A (ball (x₁ : ℂ) δ))
    (a2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (A z) (deriv Υ z)) (a3 : A x₁ = 0) (hε : 0 < ε)
    (hc : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x₁ : ℂ) δ) (φ : DiskField) :
    logRead q st c ε φ = coordField (halfDisc c ε) (bk Υ x₁ δ) (fun ζ => -A (bk Υ x₁ δ ζ)) (chi q) (o.localField q 0 C φ) := by
  have hR := hv.2.1
  have hlt : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ => ⟨(mem_hd.1 hζ).1, by linarith [(mem_hd.1 hζ).2]⟩
  have hin : ∀ ζ ∈ points (halfDisc c ε), bk Υ x₁ δ ζ ∈ ball (x₁ : ℂ) δ ∧ 0 < (bk Υ x₁ δ ζ).im ∧ Υ (bk Υ x₁ δ ζ) = ζ := fun ζ hζ => by
    obtain ⟨h1, h2, -⟩ := bk_spec L.good hc (hlt ζ hζ).2
    exact ⟨h1, L.good.low _ h1 (by rw [h2]; exact (hlt ζ hζ).1), h2⟩
  have f1 : DifferentiableOn ℂ (bk Υ x₁ δ) (points (halfDisc c ε)) := fun ζ hζ =>
    (bk_spec L.good hc (hlt ζ hζ).2).2.2.differentiableAt.differentiableWithinAt
  have f2 : InjOn (bk Υ x₁ δ) (points (halfDisc c ε)) := fun a ha b hb e => by rw [← (hin a ha).2.2, ← (hin b hb).2.2, e]
  have f3 : MapsTo (bk Υ x₁ δ) (points (halfDisc c ε)) (points (hCap (2 * o.R))) := fun ζ hζ =>
    cap_pts.2 ⟨(hin ζ hζ).2.1, by linarith [L.sub _ (hin ζ hζ).1]⟩
  have f4 : ContinuousOn (fun ζ => -chi q * -A (bk Υ x₁ δ ζ)) (points (halfDisc c ε)) :=
    continuousOn_const.mul (a1.comp f1.continuousOn fun ζ hζ => (hin ζ hζ).1).neg
  have hcapB : points (hCap (2 * o.R)) ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => mem_ball_zero_iff.2 (by linarith [(cap_pts.1 hz).2])
  have hconf := N24_1.opening_full_disk o (im_pos hv)
  have hcapH : points (hCap (2 * o.R)) ⊆ points hWin := fun z hz => (cap_pts.1 hz).1
  have g1 : DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) := hconf.1.mono hcapH
  have g2 : InjOn o.f (points (hCap (2 * o.R))) := hconf.2.injOn.mono hcapH
  have g3 : MapsTo o.f (points (hCap (2 * o.R))) (points dWin) := hconf.2.mapsTo.mono_left hcapH
  have g4 : ContinuousOn (fun z => o.correction q 0 z - o.calibration q 0 C) (points (hCap (2 * o.R))) :=
    ((N24_1.continuousOn_correction o hR hv.2.2.1 q 0).mono hcapB).sub continuousOn_const
  have e1 := N4_6FieldCompose.pullAdd_comp g1 g2 g3 g4 f1 f2 f3 f4 φ
  unfold logRead coordField Opening.localField
  simp only at e1 ⊢
  refine Eq.trans ?_ e1.symm
  refine N79_1PosSta.pull_congr (fun ζ hζ => ?_) (fun ζ hζ => ?_) φ
  · obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    show Complex.exp (Complex.I * ζ) = o.f (bk Υ x₁ δ ζ)
    rw [← cap_exp hv (L.ball3 hv b1), ← L.eq _ b1 b2.le, b3]
  · obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    have h6 := L.turning hv a1 a2 a3 b1 b2
    have h7 := L.eq _ b1 b2.le
    rw [b3] at h7
    rw [← h7] at h6
    set z := bk Υ x₁ δ ζ with hz
    have h8 : (o.lift z).im = ζ.re := by rw [h7, cap_re]
    show st * ζ.re - chi q * (ζ.re + π / 2) = o.correction q 0 z - o.calibration q 0 C + -chi q * -A z
    rw [hcal]
    unfold Opening.correction
    rw [hs, h6, h8]
    ring

end IGBlueprint.Lib.N79_1Fed.Taf
