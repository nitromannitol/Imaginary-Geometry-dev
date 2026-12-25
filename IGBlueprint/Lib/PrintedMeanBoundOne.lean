import IGBlueprint.Lib.PrintedMeanBoundHelp
import IGBlueprint.Lib.PrintedMeanBoundArc
import IGBlueprint.Lib.PrintedMeanBoundDistortion

/-!
One bound near an old arc for the change of the mean, uniform in the time.  The two logarithms
of the radial transition are a constant of an old point, plus the distortion of the two
coordinates near the centre.
-/

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N21_2Fin
  N27_5

set_option maxHeartbeats 2000000 in
theorem mean_uniform_one (p : Seed) {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {t0 T : ℝ}
    (hT : t0 < T) (hTB : T ≤ B) {f : ℂ → ℂ} {z0 : ℂ}
    (hfc : ContinuousOn f (closure (halfDisk 1))) (hfi : InjOn f (closure (halfDisk 1)))
    (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hext : ∀ t ∈ Ico t0 T, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ}
    (hτ : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), τ y ≤ t0 ∧ f y - z0 = e.η (τ y)) :
    ∃ r > 0, ∃ M : ℝ, ∀ t ∈ Ico t0 T, ∀ w ∈ halfDisk 1 ∩ ball (x0 : ℂ) r,
      |e.mean p t (f w - z0) - e.mean p t0 (f w - z0)| ≤ M := by
  obtain ⟨c, hc0, hc4, hdist⟩ := univalent_omitting_zero_distortion
  have htip : ∀ v ≤ B, e.atTip v := fun v hv => (he.2.2.2 v hv).2.1
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.2.1.mono (fun u (hu : u ∈ Icc t0 T) => show u ≤ B from hu.2.trans hTB))
  have hU : ∀ u ∈ Icc t0 T, |e.U u| ≤ MU := fun u hu => hMU u hu
  have hMU0 : 0 ≤ MU := (abs_nonneg _).trans (hU t0 (left_mem_Icc.2 hT.le))
  choose! E hE using fun u (hu : u ∈ Ico t0 T) =>
    arc_coordinate he hTB hfc hfi hfd hext hδ hsub hI hτ hu
  set H0 := |p.C| + (MU + |p.ρ| * (MU + fullTurn) / 2) / |Real.sqrt p.q|
    + |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π with hH0
  set D0 := 2 * π + 2 * MU with hD0
  have hπ := Real.pi_pos
  have hft : 0 ≤ fullTurn := by unfold fullTurn; positivity
  have hharm : ∀ s ∈ Icc t0 T, ∀ z : ℂ, |(e.lifted p.ρ s).harmonic p.q p.C z| ≤ H0 := by
    intro s hs z
    refine (abs_reciprocal_harmonic_le _ _ _ _ _ _).trans ?_
    rw [hH0]
    gcongr
    rw [abs_div]
    gcongr
    have hX := (he.2.2.2 s (hs.2.trans hTB)).1
    have hV : |e.V s| ≤ MU + fullTurn := by
      unfold PlaneRay.V
      refine (abs_add_le _ _).trans (add_le_add (hU s hs) ?_)
      rw [abs_of_nonneg hX.1]; exact hX.2
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hU s hs) ?_)
    rw [abs_div, abs_mul, abs_neg, abs_two]
    gcongr
  have hH00 : 0 ≤ H0 := (abs_nonneg _).trans (hharm t0 (left_mem_Icc.2 hT.le) 0)
  have hD00 : 0 ≤ D0 := by rw [hD0]; positivity
  set M := 2 * H0 + |p.a| * (D0 + 3 / 2) + |p.σ| * (D0 + 2 * π) + |p.b| * (D0 + 3 / 2) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hr : 0 < c * δ := mul_pos hc0 hδ
  refine ⟨c * δ, hr, M, fun t ht w hw => ?_⟩
  rcases ht.1.eq_or_lt with h0 | hst
  · rw [← h0, sub_self, abs_zero]; exact hM0
  have htB : t ≤ B := ht.2.le.trans hTB
  have hmemI : ∀ u ∈ Icc t0 t, u ∈ Ico t0 T := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  have htI : t ∈ Icc t0 t := right_mem_Icc.2 hst.le
  have ht0I : t0 ∈ Icc t0 t := left_mem_Icc.2 hst.le
  have hang : ∀ u ∈ Icc t0 t, ∃ g : ℝ, cis g = E u x0 ∧ g + e.U u ∈ Ioo 0 fullTurn := by
    intro u hu
    obtain ⟨-, -, -, -, h1E, -, htipx⟩ := hE u (hmemI u hu)
    set ζ := E u x0 with hζ
    set θ := toIcoMod Real.two_pi_pos 0 (ζ.arg + e.U u) with hθ
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 (ζ.arg + e.U u)
    rw [← hθ, zero_add] at h1
    have h2 : cis (θ - e.U u) = ζ := by
      have h3 : θ = ζ.arg + e.U u
          - (toIcoDiv Real.two_pi_pos 0 (ζ.arg + e.U u) : ℝ) * (2 * π) := by
        rw [hθ, toIcoMod, zsmul_eq_mul]
      have h4 : θ - e.U u = ζ.arg
          + ((-(toIcoDiv Real.two_pi_pos 0 (ζ.arg + e.U u)) : ℤ) : ℝ) * fullTurn := by
        rw [h3]; unfold fullTurn; push_cast; ring
      rw [h4, N26_1.cis_add_int_fullTurn]
      have h5 := norm_mul_exp_arg_mul_I ζ
      rw [h1E, ofReal_one, one_mul] at h5
      exact h5
    refine ⟨θ - e.U u, h2, ?_⟩
    rw [sub_add_cancel]
    refine ⟨lt_of_le_of_ne h1.1 fun h0 => htipx ?_, h1.2⟩
    rw [← h2, ← h0, zero_sub]
    unfold PlaneRay.w fracTurn cis
    have h7 := norm_mul_exp_arg_mul_I (Complex.exp ((e.U u : ℂ) * I))
    rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h7
    push_cast
    rw [neg_mul, neg_mul, exp_neg, exp_neg, h7]
  choose! g hgc hgg using hang
  haveI := neBot_halfDisk_one hx0
  set L := 𝓝[halfDisk 1] (x0 : ℂ) with hL
  have hOld : e.oldPoint t0 t (g t0 + e.U t0) (g t + e.U t) := by
    refine physical_old_anchor_to he hst htB hgg (L := L)
      (f := fun w => f w - z0) (fun u hu => ?_) (fun u hu => ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw using hext u (hmemI u hu) w hw
    · rw [hgc u hu]; exact (hE u (hmemI u hu)).2.2.2.2.2.1
  obtain ⟨hQ, hJ, -⟩ := old_point_log_limits_to he hst htB hOld
  simp only [add_sub_cancel_right] at hQ hJ
  set dg := g t0 - g t with hdg
  have hdgb : |dg| ≤ D0 := by
    have h1 := hgg t0 ht0I
    have h2 := hgg t htI
    have h3 := abs_le.1 (hU t0 ⟨le_rfl, hT.le⟩)
    have h4 := abs_le.1 (hU t ⟨hst.le, ht.2.le⟩)
    unfold fullTurn at h1 h2
    rw [abs_le, hD0, hdg]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  set τ' := (t - t0).toNNReal with hτ'
  set W := (e.inward t0).W with hWdef
  have hTs : t0 + (τ' : ℝ) = t := by rw [hτ', Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]; ring
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (τ' : ℝ)) :=
    inward_continuous_to he t0 τ' (by rw [hTs]; exact htB)
  set G := radialInv W τ' with hG
  obtain ⟨hEd1, hEi1, hEn1, hEu1, h1x1, hlim1, -⟩ := hE t (hmemI t htI)
  obtain ⟨hEd0, hEi0, hEn0, hEu0, h1x0, -, -⟩ := hE t0 (hmemI t0 ht0I)
  obtain ⟨hd1, hb1⟩ := hdist (E t) x0 δ hδ hEd1 hEi1 hEn1 h1x1
  obtain ⟨hd0, hb0⟩ := hdist (E t0) x0 δ hδ hEd0 hEi0 hEn0 h1x0
  set Ω := IGBlueprint.H ∩ ball (x0 : ℂ) (c * δ) with hΩ
  have hrδ : c * δ ≤ δ := by nlinarith
  have hΩb : Ω ⊆ ball (x0 : ℂ) δ := fun v hv => ball_subset_ball hrδ hv.2
  have hΩh : ∀ v ∈ Ω, v ∈ halfDisk 1 := fun v hv => hsub ⟨hΩb hv, hv.1⟩
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hΩo : IsOpen Ω := hHo.inter isOpen_ball
  have hΩc : IsPreconnected Ω :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (x0 : ℂ) (c * δ))).isPreconnected
  have hE1D : ∀ v ∈ Ω, E t v ∈ D := by
    intro v hv
    rw [hEu1 v hv.1]
    exact (jCoord_mem (e := e) (htip t htB).1 (hext t (hmemI t htI) v (hΩh v hv))).1
  have hsew : ∀ v ∈ Ω, E t0 v = G (E t v) := by
    intro v hv
    rw [hEu0 v hv.1, hEu1 v hv.1]
    exact (exterior_anchor_sew_to he hst htB (hext t (hmemI t htI) v (hΩh v hv))).1
  have hxb : (x0 : ℂ) ∈ ball (x0 : ℂ) δ := mem_ball_self hδ
  have hx10 : E t x0 ≠ 0 := hEn1 _ hxb
  have hx00 : E t0 x0 ≠ 0 := hEn0 _ hxb
  set A0 : ℂ → ℂ := fun v => E t0 v / E t0 x0 with hA0
  set A1 : ℂ → ℂ := fun v => E t v / E t x0 with hA1
  set B0 : ℂ → ℂ := fun v => deriv (E t0) v / deriv (E t0) x0 with hB0
  set B1 : ℂ → ℂ := fun v => deriv (E t) v / deriv (E t) x0 with hB1
  have hslit : ∀ a : ℂ, ‖a - 1‖ ≤ 1 / 2 → a ∈ Complex.slitPlane := by
    intro a ha
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (a - 1)).trans ha)).1
    rw [Complex.sub_re, Complex.one_re] at h1
    exact Or.inl (by linarith)
  have hlog : ∀ a : ℂ, ‖a - 1‖ ≤ 1 / 2 → ‖Complex.log a‖ ≤ 3 / 4 := by
    intro a ha
    have h1 := Complex.norm_log_one_add_half_le_self ha
    rw [add_sub_cancel] at h1
    linarith
  have hΩr : ∀ v ∈ Ω, v ∈ ball (x0 : ℂ) (c * δ) := fun v hv => hv.2
  have hA0c : ContinuousOn A0 (ball (x0 : ℂ) δ) := hEd0.continuousOn.div_const _
  have hA1c : ContinuousOn A1 (ball (x0 : ℂ) δ) := hEd1.continuousOn.div_const _
  have hB0c : ContinuousOn B0 (ball (x0 : ℂ) δ) := (hEd0.deriv isOpen_ball).continuousOn.div_const _
  have hB1c : ContinuousOn B1 (ball (x0 : ℂ) δ) := (hEd1.deriv isOpen_ball).continuousOn.div_const _
  set HH : ℂ → ℂ := fun v => logRatio D G (-(τ' : ℝ)) (E t v) with hHH
  set K : ℂ → ℂ := fun v => jacobianIntegral W τ' (E t v) with hK
  have hE1c : ContinuousOn (E t) Ω := hEd1.continuousOn.mono hΩb
  have hHHc : ContinuousOn HH Ω := (logRatio_radialInv hW).1.continuousOn.comp hE1c hE1D
  have hKc : ContinuousOn K Ω := (jacobianIntegral_contOn hW).comp hE1c hE1D
  set φ : ℂ → ℂ := fun v => HH v - Complex.log (A0 v) + Complex.log (A1 v) with hφ
  set ψ : ℂ → ℂ := fun v => K v - Complex.log (B0 v) + Complex.log (B1 v) with hψ
  have hφc : ContinuousOn φ Ω :=
    (hHHc.sub ((hA0c.mono hΩb).clog fun v hv => hslit _ (hb0 v (hΩr v hv)).1)).add
      ((hA1c.mono hΩb).clog fun v hv => hslit _ (hb1 v (hΩr v hv)).1)
  have hψc : ContinuousOn ψ Ω :=
    (hKc.sub ((hB0c.mono hΩb).clog fun v hv => hslit _ (hb0 v (hΩr v hv)).2)).add
      ((hB1c.mono hΩb).clog fun v hv => hslit _ (hb1 v (hΩr v hv)).2)
  have hφe : ∀ v ∈ Ω, exp (φ v) = E t0 x0 / E t x0 := by
    intro v hv
    have h10 : E t v ≠ 0 := hEn1 _ (hΩb hv)
    have h00 : E t0 v ≠ 0 := hEn0 _ (hΩb hv)
    have h1 : exp (HH v) = E t0 v / E t v := by
      change exp (logRatio D G (-(τ' : ℝ)) (E t v)) = _
      rw [(logRatio_radialInv hW).2.2 _ (hE1D v hv), if_neg h10, hsew v hv]
    change exp (HH v - Complex.log (A0 v) + Complex.log (A1 v)) = _
    rw [Complex.exp_add, Complex.exp_sub, h1,
      Complex.exp_log (show A0 v ≠ 0 from div_ne_zero h00 hx00),
      Complex.exp_log (show A1 v ≠ 0 from div_ne_zero h10 hx10)]
    simp only [hA0, hA1]
    field_simp
  have hψe : ∀ v ∈ Ω, exp (ψ v) = deriv (E t0) x0 / deriv (E t) x0 := by
    intro v hv
    have h10 : deriv (E t) v ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hEd1 hEi1 (hΩb hv)
    have h00 : deriv (E t0) v ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hEd0 hEi0 (hΩb hv)
    have hGd : DifferentiableAt ℂ G (E t v) :=
      (radialInv_differentiableOn hW).differentiableAt (isOpen_ball.mem_nhds (hE1D v hv))
    have h1d : DifferentiableAt ℂ (E t) v :=
      hEd1.differentiableAt (isOpen_ball.mem_nhds (hΩb hv))
    have hev : E t0 =ᶠ[𝓝 v] G ∘ E t := by
      filter_upwards [hΩo.mem_nhds hv] with y hy using hsew y hy
    have hch : deriv (E t0) v = deriv G (E t v) * deriv (E t) v := by
      rw [hev.deriv_eq, deriv_comp v hGd h1d]
    have h1 : exp (K v) = deriv G (E t v) := exp_jacobianIntegral hW (hE1D v hv)
    have hGne : deriv G (E t v) ≠ 0 := by rw [← h1]; exact exp_ne_zero _
    change exp (K v - Complex.log (B0 v) + Complex.log (B1 v)) = _
    rw [Complex.exp_add, Complex.exp_sub, h1,
      Complex.exp_log (show B0 v ≠ 0 from div_ne_zero h00 hd0),
      Complex.exp_log (show B1 v ≠ 0 from div_ne_zero h10 hd1)]
    simp only [hB0, hB1]
    rw [hch]
    field_simp
  have hwΩ : w ∈ Ω := ⟨hw.1.1, hw.2⟩
  have hev : ∀ᶠ v in L, v ∈ Ω := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x0 : ℂ) hr)]
      with v hv hv' using ⟨hv.1, hv'⟩
  have hF1 : Tendsto (E t) L (𝓝[D] (cis (g t))) := by
    rw [hgc t htI]
    refine hlim1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using (hEu1 v hv.1).symm
  have hlog1 : ∀ F : ℂ → ℂ, ContinuousOn F (ball (x0 : ℂ) δ) → F x0 = 1 →
      Tendsto (fun v => Complex.log (F v)) L (𝓝 0) := by
    intro F hF h1
    have h2 : ContinuousAt F x0 := hF.continuousAt (ball_mem_nhds _ hδ)
    have h3 := (h2.clog (by rw [h1]; exact Complex.one_mem_slitPlane)).tendsto
    rw [h1, Complex.log_one] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have lA0 := hlog1 A0 hA0c (div_self hx00)
  have lA1 := hlog1 A1 hA1c (div_self hx10)
  have lB0 := hlog1 B0 hB0c (div_self hd0)
  have lB1 := hlog1 B1 hB1c (div_self hd1)
  have hφv : φ w = (dg : ℂ) * I := by
    have h1 : Tendsto φ L (𝓝 ((dg : ℂ) * I - 0 + 0)) := ((hQ.comp hF1).sub lA0).add lA1
    rw [sub_zero, add_zero] at h1
    have h2 : Tendsto φ L (𝓝 (φ w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with v hv using const_of_exp_const hΩc hφc hφe hwΩ hv
    exact tendsto_nhds_unique h2 h1
  have hψv : (ψ w).im = dg := by
    have h1 : Tendsto (fun v => (ψ v).im) L (𝓝 (dg - (0 : ℂ).im + (0 : ℂ).im)) :=
      ((hJ.comp hF1).sub ((Complex.continuous_im.tendsto _).comp lB0)).add
        ((Complex.continuous_im.tendsto _).comp lB1)
    rw [Complex.zero_im, sub_zero, add_zero] at h1
    have h2 : Tendsto (fun v => (ψ v).im) L (𝓝 (ψ w).im) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with v hv
      rw [const_of_exp_const hΩc hψc hψe hwΩ hv]
    exact tendsto_nhds_unique h2 h1
  have hHn : ‖HH w‖ ≤ D0 + 3 / 2 := by
    have h1 : HH w = (dg : ℂ) * I + Complex.log (A0 w) - Complex.log (A1 w) := by
      rw [← hφv]; simp only [hφ]; ring
    have h2 : ‖(dg : ℂ) * I‖ ≤ D0 := by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hdgb
    have h3 := hlog _ (hb0 w (hΩr w hwΩ)).1
    have h4 := hlog _ (hb1 w (hΩr w hwΩ)).1
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h5 := norm_add_le ((dg : ℂ) * I) (Complex.log (A0 w))
    linarith
  have hKn : |(K w).im| ≤ D0 + 2 * π := by
    have h1 : (K w).im = dg + (B0 w).arg - (B1 w).arg := by
      rw [← hψv]; simp only [hψ, Complex.add_im, Complex.sub_im, Complex.log_im]; ring
    have h3 := abs_le.1 (abs_arg_le_pi (B0 w))
    have h4 := abs_le.1 (abs_arg_le_pi (B1 w))
    have h5 := abs_le.1 hdgb
    rw [h1, abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hzt := hext t (hmemI t htI) w hw.1
  have hzs := hext t0 (hmemI t0 ht0I) w hw.1
  have h2 := (exterior_anchor_sew_to he hst htB hzt).1
  have hz' : e.jCoord t (f w - z0) = E t w := (hEu1 w hwΩ.1).symm
  obtain ⟨hq, hl⟩ := extLogs_step_to he t0 τ' (by rw [hTs]; exact htB) (E t w) (hE1D w hwΩ)
  rw [hTs] at hq hl
  rw [← hz'] at hq hl
  rw [← h2] at hq hl
  rw [mean_eq_meanDisc (htip t htB).1 hzt,
    mean_eq_meanDisc (htip t0 (hst.le.trans htB)).1 hzs]
  unfold meanDisc
  rw [hq, hl, hz']
  change |_ + (p.a * (_ - HH w - _).im - p.σ * (_ - K w - _).im + p.b * (_ - HH w - _).re
    + _ - _) - _| ≤ M
  have hτc : (τ' : ℝ) = t - t0 := by linarith
  simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im,
    Complex.ofReal_re]
  have a1 := abs_le.1 (hharm t ⟨hst.le, ht.2.le⟩ (E t w))
  have a2 := abs_le.1 (hharm t0 ⟨le_rfl, hT.le⟩ (e.jCoord t0 (f w - z0)))
  have a3 : |p.a * (HH w).im| ≤ |p.a| * (D0 + 3 / 2) := by
    rw [abs_mul]; gcongr; exact (Complex.abs_im_le_norm _).trans hHn
  have a4 : |p.σ * (K w).im| ≤ |p.σ| * (D0 + 2 * π) := by rw [abs_mul]; gcongr
  have a5 : |p.b * (HH w).re| ≤ |p.b| * (D0 + 3 / 2) := by
    rw [abs_mul]; gcongr; exact (Complex.abs_re_le_norm _).trans hHn
  have b3 := abs_le.1 a3
  have b4 := abs_le.1 a4
  have b5 := abs_le.1 a5
  rw [abs_le, hM, hτc]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

end IGBlueprint.PrintedP5
