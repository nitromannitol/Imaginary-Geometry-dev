import IGBlueprint.Lib.N79_1FedRchJou
import IGBlueprint.Lib.N25_6FinCollar

/-!
# `ReachStep` of node 79.1: the map `jou` at the boundary

`jou_real`: a real point off `[-4,4]` goes to a real point of `(-1,1)`, on the other side. `jou_lim`: the limit of `jou` there. `joa_wall`, `joa_flank`: the limits of the
argument, 0 on the ray of the wall and `± 2π` on the other ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib

variable {e : Side} {x a : ℝ}

theorem jou_real (hx : 4 < |x|) : ∃ a : ℝ, jou e x = a ∧ 0 < |a| ∧ |a| < 1 ∧ x = -(a + a⁻¹) + 2 * e.sign ∧ a * x < 0 := by
  obtain ⟨h1, h2, h3⟩ := jou_spec (e := e) (ζ := (x : ℂ)) (by simp)
  set z := jou e x with hz
  have him : z.im * ((Complex.normSq z)⁻¹ - 1) = 0 := by rw [← tj_im (e := e), h3, Complex.ofReal_im]
  have hr : (x : ℂ) = -(z + z⁻¹) + 2 * (e.sign : ℂ) := h3.symm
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
      refine absurd hx (not_lt.2 (abs_le.2 ?_))
      cases e <;> simp only [Side.sign] <;> constructor <;> linarith [h8.1, h8.2]
  have h5 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have h6 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h1.1
  have h7 : z.re ≠ 0 := fun h => h2 (by rw [h5, h, Complex.ofReal_zero])
  have h8 : x = -(z.re + z.re⁻¹) + 2 * e.sign := by
    rw [h5] at hr; exact_mod_cast hr
  have h9 : |z.re| ≠ 1 := fun h => by
    rw [h8] at hx
    refine absurd hx (not_lt.2 (abs_le.2 ?_))
    rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h] <;> cases e <;> norm_num [Side.sign]
  refine ⟨z.re, h5, abs_pos.2 h7, lt_of_le_of_ne h6 h9, h8, ?_⟩
  have h10 : z.re * x = -(z.re ^ 2 + 1) + 2 * e.sign * z.re := by
    rw [h8]; field_simp
  rw [h10]
  have h11 := abs_lt.1 (lt_of_le_of_ne h6 h9)
  cases e <;> simp only [Side.sign] <;> nlinarith [h11.1, h11.2]

theorem jou_lim (hx : 4 < |x|) (ha : jou e x = a) : Tendsto (jou e) (𝓝[H] (x : ℂ)) (𝓝[H] (a : ℂ)) := by
  obtain ⟨a', h1, h2, h3, h4, -⟩ := jou_real (e := e) hx
  have h5 : a' = a := by exact_mod_cast h1.symm.trans ha
  subst h5
  have hm : ∀ᶠ ζ in 𝓝[H] (x : ℂ), jou e ζ ∈ H := by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using ((jou_conf e).2.2 hζ).1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hm⟩
  have h0 : (a' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_pos.1 h2)
  have hd : 0 < |a'|⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ h2).2 h3)
  rw [tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun ζ : ℂ => ‖ζ - x‖ / (|a'|⁻¹ - 1)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h6 : Continuous fun ζ : ℂ => ‖ζ - x‖ / (|a'|⁻¹ - 1) := by fun_prop
    have := (h6.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  obtain ⟨k1, k2, k3⟩ := jou_spec (e := e) (le_of_lt hζ)
  set z := jou e ζ
  have k4 := (tj_eq k2).1 k3
  have k5 : ((a' : ℂ)) ^ 2 + ((x : ℂ) - 2 * (e.sign : ℂ)) * a' + 1 = 0 :=
    (tj_eq h0).1 (by unfold tj; rw [h4]; push_cast; ring)
  have k6 : (z - a') * (z - (a' : ℂ)⁻¹) = -(ζ - x) * z := by
    field_simp
    linear_combination (a' : ℂ) * k4 - z * k5
  have k7 : |a'|⁻¹ - 1 ≤ ‖z - (a' : ℂ)⁻¹‖ := by
    have h7 := norm_sub_norm_le ((a' : ℂ)⁻¹) z
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h7
    linarith [k1.1]
  have k8 := congrArg norm k6
  rw [norm_mul, norm_mul, norm_neg] at k8
  rw [dist_eq_norm, le_div_iff₀ hd]
  calc ‖z - a'‖ * (|a'|⁻¹ - 1) ≤ ‖z - a'‖ * ‖z - (a' : ℂ)⁻¹‖ := by gcongr
    _ = ‖ζ - x‖ * ‖z‖ := k8
    _ ≤ ‖ζ - x‖ := mul_le_of_le_one_right (norm_nonneg _) k1.1

/-- The limit of the argument. -/
theorem joa_lim (hx : 4 < |x|) (ha : jou e x = a) : Tendsto (joa e) (𝓝[H] (x : ℂ)) (𝓝 ((if a < 0 then 2 * π else 0) + e.select (-(2 * π)) 0)) := by
  obtain ⟨a', h1, h2, h3, -, -⟩ := jou_real (e := e) hx
  have h5 : a' = a := by exact_mod_cast h1.symm.trans ha
  subst h5
  have hl := jou_lim hx ha
  have hl' : Tendsto (jou e) (𝓝[H] (x : ℂ)) (𝓝 (a' : ℂ)) := hl.mono_right nhdsWithin_le_nhds
  have k1 : Tendsto (fun ζ => (1 - jou e ζ ^ 2).arg) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h6 : (0:ℝ) < 1 - a' ^ 2 := by nlinarith [abs_lt.1 h3, sq_abs a', abs_nonneg a']
    have h7 : (1 : ℂ) - (a' : ℂ) ^ 2 = ((1 - a' ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h8 : Tendsto (fun ζ => 1 - jou e ζ ^ 2) (𝓝[H] (x : ℂ)) (𝓝 ((1 - a' ^ 2 : ℝ) : ℂ)) := by
      rw [← h7]; exact tendsto_const_nhds.sub (hl'.pow 2)
    have h9 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h6)).tendsto.comp h8
    rwa [Complex.arg_ofReal_of_nonneg h6.le] at h9
  have k2 : Tendsto (fun ζ => 2 * (jou e ζ).arg) (𝓝[H] (x : ℂ)) (𝓝 (if a' < 0 then 2 * π else 0)) := by
    by_cases h : a' < 0
    · rw [ite_eq_left h]
      have h6 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (a' : ℂ)) (by rwa [Complex.ofReal_re]) (Complex.ofReal_im _)
      exact (h6.comp (hl.mono_right (nhdsWithin_mono _ fun z (hz : 0 < z.im) => hz.le))).const_mul 2
    · rw [ite_eq_right h]
      have h7 : 0 < a' := lt_of_le_of_ne (not_lt.1 h) (abs_pos.1 h2).symm
      have h9 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h7)).tendsto.comp hl'
      rw [Complex.arg_ofReal_of_nonneg h7.le] at h9
      simpa using h9.const_mul 2
  have := (k2.sub k1).add_const (e.select (-(2 * π)) 0)
  rwa [sub_zero] at this

theorem joa_harm (e : Side) {ζ : ℂ} (hζ : ζ ∈ H) : InnerProductSpace.HarmonicAt (joa e) ζ := by
  obtain ⟨h1, -, h3⟩ := jou_conf e
  have hj : AnalyticAt ℂ (jou e) ζ := h1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hζ)
  have k1 : InnerProductSpace.HarmonicAt (Complex.arg ∘ jou e) ζ := N4_1.harmonicAt_comp (N25_6Fin.harmonicAt_arg (Or.inr (ne_of_gt (h3 hζ).1))) hj
  have hs : 1 - jou e ζ ^ 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by
    have hn : ‖jou e ζ ^ 2‖ < 1 := by
      rw [norm_pow]; have := mem_ball_zero_iff.1 (h3 hζ).2; nlinarith [norm_nonneg (jou e ζ)]
    have := (Complex.re_le_norm (jou e ζ ^ 2)).trans_lt hn
    rw [Complex.sub_re, Complex.one_re]; linarith))
  have k2 : InnerProductSpace.HarmonicAt (Complex.arg ∘ fun ζ => 1 - jou e ζ ^ 2) ζ :=
    N4_1.harmonicAt_comp (f := fun ζ => 1 - jou e ζ ^ 2) (N25_6Fin.harmonicAt_arg (Complex.mem_slitPlane_iff.1 hs)) (analyticAt_const.sub (hj.pow 2))
  have k3 := ((k1.const_smul (c := (2:ℝ))).add (k2.const_smul (c := (-1:ℝ)))).add (InnerProductSpace.harmonicAt_const (e.select (-(2 * π)) 0) (x := ζ))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 k3
  show _ = 2 * (jou e z).arg - (1 - jou e z ^ 2).arg + e.select (-(2 * π)) 0
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp, smul_eq_mul]
  ring

end IGBlueprint.Lib.N79_1FedRch
