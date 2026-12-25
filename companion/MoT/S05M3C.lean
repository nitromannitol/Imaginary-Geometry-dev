import IGBlueprint.Lib.N29_8Lens
import MoT.S05M3B

/-!
# 5.M3, part C: the two charts near a boundary arc of a Jordan domain (text §7, lines 104 to 106)

`φ` is the Riemann map of the Jordan domain `Ω`, a homeomorphism of the closed disks (`riemann`). In the coordinate `θ` of the circle,
`q z = φ (e^{iz})`, and `K = F⁻¹ ∘ q` is locally univalent on the half-plane, bounded, with `Im K → 0` at the points `θ` of the arc, because the
arc is not in `D = F(ℍ)`. `reflect` gives real boundary values `e(θ)` with `e' > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric
open scoped Real

namespace MoT.S05M3

open Anc

/-- The Riemann map in the coordinate `θ` of the circle. -/
def circ (φ : ℂ → ℂ) (z : ℂ) : ℂ := φ (Complex.exp (z * Complex.I))

theorem norm_exp_I (z : ℂ) : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; simp

theorem exp_ball {z : ℂ} (hz : 0 < z.im) : Complex.exp (z * Complex.I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_exp_I, Real.exp_lt_one_iff]; linarith

theorem exp_closed {z : ℂ} (hz : 0 ≤ z.im) : Complex.exp (z * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_exp_I, Real.exp_le_one_iff]; linarith

theorem exp_sphere (x : ℝ) : Complex.exp (x * Complex.I) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I]; simp

theorem exp_inj {z w : ℂ} (h : Complex.exp (z * Complex.I) = Complex.exp (w * Complex.I)) (hzw : |z.re - w.re| < 2 * π) : z = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : z = w + n * (2 * π) := mul_right_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)
  have h2 : z.re - w.re = n * (2 * π) := by rw [h1]; simp
  have hpi := Real.pi_pos
  have h3 : n = 0 := by
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hzw
    have : |(n : ℝ)| < 1 := by by_contra hc; nlinarith [not_lt.1 hc]
    rw [← Int.cast_abs] at this
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [h1, h3]; simp

/-- Each point of the circle has an angle in `[a, a + 2π)`. -/
theorem exists_angle (a : ℝ) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ∃ x : ℝ, x ∈ Ico a (a + 2 * π) ∧ Complex.exp ((x : ℂ) * Complex.I) = w := by
  have h1 : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [mem_sphere_zero_iff_norm.1 hw, Complex.ofReal_one, one_mul] at this
  refine ⟨toIcoMod Real.two_pi_pos a (Complex.arg w), toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul]
  have h2 : ((Complex.arg w - toIcoDiv Real.two_pi_pos a (Complex.arg w) • (2 * π) : ℝ) : ℂ) * Complex.I =
      (Complex.arg w : ℂ) * Complex.I - (toIcoDiv Real.two_pi_pos a (Complex.arg w) : ℂ) * (2 * π * Complex.I) := by
    push_cast [zsmul_eq_mul]; ring
  rw [h2, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, h1]

/-- The data of a Riemann map of the Jordan domain. -/
structure Rm (Ω : Window) (c : Circle → ℂ) (φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn φ (closedBall 0 1)
  inj : InjOn φ (closedBall 0 1)
  diff : DifferentiableOn ℂ φ (ball 0 1)
  onto : φ '' ball 0 1 = points Ω
  bdry : φ '' sphere 0 1 = range c

section
variable {Ω D : Window} {c : Circle → ℂ} {φ F : ℂ → ℂ} {A : Set Circle}

theorem Rm.mem (h : Rm Ω c φ) {z : ℂ} (hz : 0 < z.im) : circ φ z ∈ points Ω := h.onto ▸ mem_image_of_mem φ (exp_ball hz)

theorem Rm.mem_range (h : Rm Ω c φ) (x : ℝ) : circ φ x ∈ range c := h.bdry ▸ mem_image_of_mem φ (exp_sphere x)

theorem Rm.circ_diff (h : Rm Ω c φ) : DifferentiableOn ℂ (circ φ) (points hWin) :=
  h.diff.comp (by fun_prop) fun _ hz => exp_ball hz

theorem Rm.circ_lim (h : Rm Ω c φ) (x : ℝ) : Tendsto (circ φ) (𝓝[points hWin] (x : ℂ)) (𝓝 (circ φ x)) := by
  have h1 : ContinuousOn (circ φ) {z : ℂ | 0 ≤ z.im} := h.cont.comp (by fun_prop) fun _ hz => exp_closed hz
  exact (h1 (x : ℂ) (by simp)).mono_left (nhdsWithin_mono _ fun z hz => (show 0 < z.im from hz).le)

theorem Rm.circ_real (h : Rm Ω c φ) : Continuous fun x : ℝ => circ φ x :=
  h.cont.comp_continuous (by fun_prop) fun x => sphere_subset_closedBall (exp_sphere x)

/-- The angles of the arc. -/
def angles (φ : ℂ → ℂ) (c : Circle → ℂ) (A : Set Circle) : Set ℝ := {x | circ φ x ∈ c '' A}

theorem angles_open (h : Rm Ω c φ) (hc : IsJordan Ω c) (hA : IsOpen A) : IsOpen (angles φ c A) := by
  obtain ⟨O, hO, rfl⟩ := (hc.cont.isClosedEmbedding hc.inj).isInducing.isOpen_iff.1 hA
  have : angles φ c (c ⁻¹' O) = (fun x : ℝ => circ φ x) ⁻¹' O := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨u, hu, he⟩
      show circ φ x ∈ O
      rw [← he]; exact hu
    · obtain ⟨u, hu⟩ := h.mem_range x
      exact ⟨u, show c u ∈ O by rw [hu]; exact hx, hu⟩
  rw [this]
  exact hO.preimage h.circ_real

/-- The chart in the coordinate of the circle. -/
def pullK (φ F : ℂ → ℂ) (z : ℂ) : ℂ := Function.invFunOn F (points hWin) (circ φ z)

theorem pullK_spec (h : Rm Ω c φ) (hD : Ω ≤ D) (hF : ConfOnto F hWin D) {z : ℂ} (hz : 0 < z.im) :
    pullK φ F z ∈ points hWin ∧ F (pullK φ F z) = circ φ z := by
  have h1 : circ φ z ∈ F '' points hWin := hF.2.image_eq ▸ hD (h.mem hz)
  exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩

theorem pullK_diff (h : Rm Ω c φ) (hD : Ω ≤ D) (hF : ConfOnto F hWin D) : DifferentiableOn ℂ (pullK φ F) (points hWin) := by
  have h1 : DifferentiableOn ℂ (Function.invFunOn F (points hWin)) (points D) := hF.2.image_eq ▸
    SmallGammaGeodesics.CC.differentiableOn_leftInv hWin.isOpen hF.1 hF.2.injOn fun _ hy => hF.2.injOn.leftInvOn_invFunOn hy
  exact h1.comp h.circ_diff fun z hz => hD (h.mem hz)

/-- The imaginary part tends to zero at the arc. -/
theorem pullK_im (h : Rm Ω c φ) (hD : Ω ≤ D) (hF : ConfOnto F hWin D) {R : ℝ} (hR : ∀ z : ℂ, 0 < z.im → ‖pullK φ F z‖ ≤ R)
    {x : ℝ} (hx : circ φ x ∉ points D) : Tendsto (fun w => (pullK φ F w).im) (𝓝[points hWin] (x : ℂ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C : Set ℂ := closedBall 0 R ∩ {z | ε ≤ z.im} with hC
  have hCc : IsCompact C := (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hCH : C ⊆ points hWin := fun z hz => hε.trans_le hz.2
  have h1 : IsCompact (F '' C) := hCc.image_of_continuousOn (hF.1.continuousOn.mono hCH)
  have h2 : circ φ x ∉ F '' C := fun hm => hx (hF.2.mapsTo.mono_left hCH |>.image_subset hm)
  filter_upwards [(h.circ_lim x).eventually (h1.isClosed.isOpen_compl.mem_nhds h2), self_mem_nhdsWithin] with w hw hwH
  obtain ⟨h3, h4⟩ := pullK_spec h hD hF hwH
  have h5 : 0 < (pullK φ F w).im := h3
  rw [Real.dist_eq, sub_zero, abs_of_pos h5]
  by_contra hlt
  exact hw ⟨_, ⟨mem_closedBall_zero_iff.2 (hR w hwH), not_lt.1 hlt⟩, h4⟩

/-- The boundary value of the chart in the coordinate of the circle. -/
def bd (φ F : ℂ → ℂ) (x : ℝ) : ℝ := (extendFrom (points hWin) (pullK φ F) x).re

/-- **The chart at a point of the arc.** -/
theorem local_chart (h : Rm Ω c φ) (hc : IsJordan Ω c) (hA : IsOpen A) (hD : Ω ≤ D) (hF : ConfOnto F hWin D)
    (hJ : Disjoint (c '' A) (points D)) (hb : Bornology.IsBounded (points hWin ∩ F ⁻¹' points Ω)) {x : ℝ} (hx : x ∈ angles φ c A) :
    𝓝[points hWin] (bd φ F x : ℂ) ≤ map (pullK φ F) (𝓝[points hWin] (x : ℂ)) ∧
    Tendsto (pullK φ F) (𝓝[points hWin] (x : ℂ)) (𝓝 (bd φ F x : ℂ)) ∧
    ∃ d : ℝ, 0 < d ∧ HasStrictDerivAt (bd φ F) d x := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hR' : ∀ z : ℂ, 0 < z.im → ‖pullK φ F z‖ ≤ R := fun z hz => hR _
    ⟨(pullK_spec h hD hF hz).1, show F _ ∈ points Ω by rw [(pullK_spec h hD hF hz).2]; exact h.mem hz⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR' Complex.I (by simp))
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 (angles_open h hc hA) x hx
  set s := min r 1 with hs
  have hs0 : 0 < s := lt_min hr one_pos
  have hinj : InjOn (pullK φ F) (points hWin ∩ ball (x : ℂ) s) := by
    intro z hz w hw he
    have h1 : circ φ z = circ φ w := by rw [← (pullK_spec h hD hF hz.1).2, ← (pullK_spec h hD hF hw.1).2, he]
    refine exp_inj (h.inj (exp_closed (show 0 < z.im from hz.1).le) (exp_closed (show 0 < w.im from hw.1).le) h1) ?_
    have h2 : ‖z - w‖ < 2 := by
      rw [← dist_eq_norm]
      calc dist z w ≤ dist z x + dist w x := dist_triangle_right _ _ _
        _ < 1 + 1 := add_lt_add ((mem_ball.1 hz.2).trans_le (min_le_right _ _)) ((mem_ball.1 hw.2).trans_le (min_le_right _ _))
        _ = 2 := by norm_num
    have h3 := (Complex.abs_re_le_norm (z - w)).trans_lt h2
    rw [Complex.sub_re] at h3
    linarith [Real.pi_gt_three]
  obtain ⟨hE, hext, hlim⟩ := reflect hs0 hR0 ((pullK_diff h hD hF).mono inter_subset_left) hinj
    (fun z hz => (pullK_spec h hD hF hz.1).1) (fun z hz => (Complex.im_le_norm _).trans (hR' z hz.1))
    fun y hy => pullK_im h hD hF hR' (disjoint_left.1 hJ (hrA (by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hy
      exact mem_ball.2 (hy.trans_le (min_le_left _ _)))))
  set E := extendFrom (points hWin) (pullK φ F) with hEdef
  set S := QuantumZipper.CA.schwarzReflect E with hS
  have hxB : (x : ℂ) ∈ ball (x : ℂ) (s / 2) := mem_ball_self (half_pos hs0)
  have hSr : ∀ y : ℝ, S y = E y := fun y => by simp [hS, QuantumZipper.CA.schwarzReflect]
  have hEx : E x = (bd φ F x : ℂ) := Complex.ext rfl (by simpa using hE.2.2.1 x hxB (by simp))
  have hdp := hE.deriv_schwarzReflect_pos hxB
  have hst : HasStrictDerivAt S (deriv S x) x :=
    (hE.differentiableOn_schwarzReflect.analyticAt (isOpen_ball.mem_nhds hxB)).hasStrictDerivAt
  refine ⟨?_, hEx ▸ hlim x hxB (by simp), (deriv S x).re, hdp.2, ?_⟩
  · intro N hN
    have hmap := hst.map_nhds_eq (fun h0 => by have := hdp.2; rw [h0] at this; simp at this)
    obtain ⟨O, hO, hON⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hN)
    have h1 : S '' (O ∩ ball (x : ℂ) (s / 2)) ∈ 𝓝 (bd φ F x : ℂ) := by
      rw [← hEx, ← hSr, ← hmap]
      exact image_mem_map (inter_mem hO (isOpen_ball.mem_nhds hxB))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z hz hzH
    obtain ⟨w, hw, rfl⟩ := hz
    have him := hE.im_schwarzReflect hw.2
    have hz0 : 0 < (S w).im := hzH
    have hw0 : 0 < w.im := by
      rcases lt_trichotomy w.im 0 with h0 | h0 | h0
      · exact absurd (him.2.2 h0) hz0.not_gt
      · exact absurd (him.2.1 h0) hz0.ne'
      · exact h0
    have h2 : S w = pullK φ F w := by
      rw [hS, QuantumZipper.CA.schwarzReflect, ite_eq_left hw0.le]
      exact hext w ⟨hw0, hw.2⟩
    rw [h2]
    exact hON ⟨hw.1, hw0⟩
  · have h1 := hst.real_of_complex
    have e : (fun y : ℝ => (S y).re) = bd φ F := funext fun y => by rw [hSr]; rfl
    rwa [e] at h1

end

end MoT.S05M3
