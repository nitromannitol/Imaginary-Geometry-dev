import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.N27_1_ExteriorFar
import IGBlueprint.Lib.N27_1_ExteriorPairs
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3
namespace Items

variable {U : Window} {b : PlaneRay} {T q : ℝ}

open N4_2

theorem const_of_turns {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {g : X → ℝ} (hg : ContinuousOn g S) (h : ∀ x ∈ S, ∃ n : ℤ, g x = n * (2*π))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : g x = g y := by
  have key : ∀ u ∈ S, ∀ v ∈ S, g u < g v → False := by
    intro u hu v hv huv
    obtain ⟨n, hn⟩ := h u hu
    obtain ⟨m, hm⟩ := h v hv
    have h2 : (0:ℝ) < 2*π := by positivity
    have hnm : n < m := by
      rw [hn, hm] at huv
      exact_mod_cast lt_of_mul_lt_mul_right huv h2.le
    have hnm' : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmid : ((n:ℝ) + 1/2) * (2*π) ∈ Icc (g u) (g v) := by
      rw [hn, hm]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) h2.le,
        mul_le_mul_of_nonneg_right (by linarith) h2.le⟩
    obtain ⟨w, hw, hgw⟩ := hS.intermediate_value hu hv hg hmid
    obtain ⟨k, hk⟩ := h w hw
    have h3 : (k:ℝ) = (n:ℝ) + 1/2 := mul_right_cancel₀ h2.ne' (hk.symm.trans hgw)
    have h4 : 2*k = 2*n+1 := by exact_mod_cast (show (2:ℝ)*k = 2*n+1 by linarith)
    omega
  rcases lt_trichotomy (g x) (g y) with h1 | h1 | h1
  · exact (key x hx y hy h1).elim
  · exact h1
  · exact (key y hy x hx h1).elim

private theorem disk_far (hf : reciprocalDisk (b.trace q) q (b.inv q)) :
    Tendsto (fun r : ℝ => diskLogPt b q r) atTop (cocompact ℂ) := by
  have hK0 : (0:ℂ) ∈ b.trace q := mem_insert _ _
  set ζ : ℝ → ℂ := fun r => Complex.exp (-(b.U q : ℂ)*I-(r:ℂ)) with hζ
  have hζn : ∀ r, ‖ζ r‖ = Real.exp (-r) := fun r => by simp [hζ, Complex.norm_exp]
  have hζt : Tendsto ζ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.congr fun r => (hζn r).symm
  have hRd := differentiableOn_recipChart hf hK0
  have hRi := injOn_recipChart hf hK0
  have h0D : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hP : ∀ᶠ r : ℝ in atTop, ζ r ∈ (puncDisc : Set ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine ⟨?_, fun h0 => Complex.exp_ne_zero _ h0⟩
    rw [mem_ball_zero_iff, hζn, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have hRt : Tendsto (fun r => recipChart (b.inv q) (ζ r)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := (hRd.differentiableAt (isOpen_ball.mem_nhds h0D)).continuousAt
      have := hc.tendsto.comp hζt
      rwa [recipChart_zero hf] at this
    · filter_upwards [hP] with r hr h0
      have h1 : recipChart (b.inv q) (ζ r) = recipChart (b.inv q) 0 := by
        rw [recipChart_zero hf]
        exact h0
      exact Complex.exp_ne_zero _ (hRi hr.1 h0D h1)
  rw [← Metric.cobounded_eq_cocompact]
  have h1 := Filter.tendsto_inv₀_nhdsNE_zero.comp hRt
  refine h1.congr' ?_
  filter_upwards [hP] with r hr
  simp only [Function.comp_apply]
  rw [recipChart_eq hf hr, inv_inv]
  rfl

/-- IG 27.1 piece 7.13: the lift of the divided difference which equals `alpha` on the diagonal. -/
theorem normPairs {ψ : ℂ → ℂ} (h : ExitReg U b T) (hq : q ≤ T)
    (hl : LogExterior b q ψ) :
    ∃ A, NormPairs ψ (alpha b q) A := by
  have hgeo := h.1.1
  have hf : reciprocalDisk (b.trace q) q (b.inv q) := (hgeo.2.2.2 q hq).2.1.1
  obtain ⟨hd, hinj, hform, hin, hbd, -⟩ := hl
  have hexpt : ∀ t ≤ T, Complex.exp (b.tipLog t) = b.η t := h.2.2.2.2.2.1
  have hη0 : b.η q ≠ 0 := by
    rw [← hexpt q hq]
    exact Complex.exp_ne_zero _
  have hz0 : diskLogPt b q 0 = b.η q := by
    have htip : b.inv q (cpt (b.w q)) = pt (b.η q) := (hgeo.2.2.2 q hq).2.1.2
    have harg : cis (cis (b.U q)).arg = cis (b.U q) := by
      have h3 := Complex.norm_mul_exp_arg_mul_I (cis (b.U q))
      rw [show ‖cis (b.U q)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, Complex.ofReal_one,
        one_mul] at h3
      exact h3
    have key : ∀ u : ℝ, cis (-u) = (cis u)⁻¹ := fun u => by simp [cis, ← Complex.exp_neg]
    have h2 : cpt (b.w q) = pt (Complex.exp (-(b.U q : ℂ)*I-0)) := by
      show pt (cis (-(cis (b.U q)).arg)) = _
      rw [key, harg, ← key]
      congr 1
      simp [cis]
    show value (b.inv q (pt (Complex.exp (-(b.U q : ℂ)*I-0)))) = b.η q
    rw [← h2, htip]
    rfl
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have h00 : (0:ℂ) ∈ {w : ℂ | w.re = 0} := by simp
  have hbd0 := hbd 0 (by rw [hz0]; exact hη0) (by simp)
  have hc : ContinuousOn ψ (insert (0:ℂ) {w : ℂ | 0 < w.re}) := by
    rintro w (rfl | hw)
    · exact hbd0.1
    · exact ((hd w hw).differentiableAt (hopen.mem_nhds hw)).continuousAt.continuousWithinAt
  have hηt : b.η q ∈ b.trace q := mem_insert_of_mem _ ⟨q, le_refl q, rfl⟩
  have hne0 : ∀ w ∈ rightHP, ψ w ≠ ψ 0 := by
    intro w hw hww
    have h1 := congrArg Complex.exp hww
    rw [(hin w hw).1, hbd0.2, hz0] at h1
    have h2 : pt (diskLogPt b q w) ∈ unboundedComp (b.trace q) := (hin w hw).2.1
    rw [h1] at h2
    exact unboundedComp_subset _ h2 ⟨_, hηt, rfl⟩
  have hi : InjOn ψ (insert (0:ℂ) {w : ℂ | 0 < w.re}) := by
    have h0 : (0:ℂ) ∉ {w : ℂ | 0 < w.re} := by simp
    refine (injOn_insert h0).2 ⟨hinj, ?_⟩
    rintro ⟨w, hw, hww⟩
    exact hne0 w hw hww
  have hd0 : ∀ w : ℂ, 0 < w.re → deriv ψ w ≠ 0 := by
    intro w hw
    rw [(hin w hw).2.2]
    exact Complex.exp_ne_zero _
  have hQs : DifferentiableOn ℂ (qLog b q) (b.exterior q) ∧
      Tendsto (qLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q, Complex.exp (qLog b q z) = z * b.jCoord q z / Real.exp q :=
    extLog_Q_spec hf
  have hLs : DifferentiableOn ℂ (lLog b q) (b.exterior q) ∧
      Tendsto (lLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q,
        Complex.exp (lLog b q z) = -z ^ 2 * deriv (b.jCoord q) z / Real.exp q :=
    extLog_L_spec hf
  have hzc := disk_far hf
  have hqlim : Tendsto (fun r : ℝ => qLog b q (diskLogPt b q r)) atTop (𝓝 0) := hQs.2.1.comp hzc
  have hllim : Tendsto (fun r : ℝ => lLog b q (diskLogPt b q r)) atTop (𝓝 0) := hLs.2.1.comp hzc
  have hdlim : Tendsto (fun r : ℝ => qLog b q (diskLogPt b q r) - lLog b q (diskLogPt b q r))
      atTop (𝓝 0) := by simpa using hqlim.sub hllim
  have hα : Tendsto (fun r : ℝ => alpha b q r) atTop (𝓝 0) := by
    have := (Complex.continuous_im.tendsto 0).comp hdlim
    simpa [alpha, Function.comp_def] using this
  have hrp : ∀ r : ℝ, 0 < r → (r:ℂ) ∈ rightHP := fun r hr => by
    show (0:ℝ) < (r:ℂ).re
    simpa using hr
  have hder : Tendsto (fun r : ℝ => deriv ψ r) atTop (𝓝 1) := by
    have h1 := (Complex.continuous_exp.tendsto 0).comp hdlim
    rw [Complex.exp_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact ((hin r (hrp r hr)).2.2).symm
  have hdpos : ∀ᶠ r : ℝ in atTop, 0 < (deriv ψ r).re := by
    have h1 := (Complex.continuous_re.tendsto 1).comp hder
    exact h1.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re))
  have hInf : Tendsto (fun r : ℝ => (ψ r).re) atTop atTop := by
    have h1 := (Complex.continuous_re.tendsto 0).comp hqlim
    have h2 : ∀ᶠ r : ℝ in atTop, (q - 1) + r ≤ (ψ r).re := by
      filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds
        (by norm_num : (-1:ℝ) < (0:ℂ).re))] with r hr h3
      rw [hform r (hrp r hr)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      simp only [Function.comp_apply] at h3
      linarith
    exact tendsto_atTop_mono' _ h2 (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hreD : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => (ψ r).re) (deriv ψ r).re r := by
    intro r hr
    exact ((hd _ (hrp r hr)).differentiableAt (hopen.mem_nhds (hrp r hr))).hasDerivAt.real_of_complex
  have hm : ∃ a : ℝ, 0 < a ∧ StrictMonoOn (fun r : ℝ => (ψ r).re) (Ici a) := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hdpos
    refine ⟨max a 1, lt_max_of_lt_right one_pos, ?_⟩
    have h1 : ∀ r ∈ Ici (max a 1), 0 < r := fun r hr =>
      lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun r hr => (hreD r (h1 r hr)).continuousAt.continuousWithinAt) fun r hr => ?_
    have hr' : r ∈ Ici (max a 1) := interior_subset hr
    rw [(hreD r (h1 r hr')).deriv]
    exact ha r ((le_max_left _ _).trans hr')
  obtain ⟨R0, hR0⟩ := eventually_atTop.1
    ((hα.abs).eventually (gt_mem_nhds (by simpa using Real.pi_pos : |(0:ℝ)| < π)))
  have hcR : ContinuousOn (fun r : ℝ => (ψ r).re) (Icc 0 R0) := by
    refine Complex.continuous_re.comp_continuousOn
      (hc.comp Complex.continuous_ofReal.continuousOn fun r hr => ?_)
    rcases hr.1.lt_or_eq with h1 | h1
    · exact mem_insert_of_mem _ (hrp r h1)
    · rw [← h1]
      exact mem_insert _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcR).bddAbove
  obtain ⟨R, hR, hMR, hpos⟩ := ExteriorFar hc hInf hdpos hm M
  have hRR0 : R0 < R := by
    by_contra hle
    rw [not_lt] at hle
    exact absurd (hM ⟨R, ⟨hR.le, hle⟩, rfl⟩) (not_le.2 hMR)
  obtain ⟨A, ⟨hAc, hArg⟩, -, hAR⟩ := ExteriorPairs hc hd hi hd0 hR hpos
  have hsub : rightHP ⊆ insert (0:ℂ) {w : ℂ | 0 < w.re} := fun w hw => mem_insert_of_mem _ hw
  have hArgR : ∀ z ∈ rightHP, ArgOf (alpha b q z) (deriv ψ z) := by
    intro z hz
    refine ⟨hd0 z hz, ?_⟩
    rw [(hin z hz).2.2, Complex.norm_exp]
    show _ = (Real.exp _ : ℂ) * Complex.exp ((alpha b q z : ℂ) * I)
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im _).symm
  refine ⟨A, hAc.mono (prod_mono hsub (Subset.refl _)),
    fun z hz w hw => hArg z (hsub hz) w hw, ?_⟩
  have hdiag : ContinuousOn (fun z => A (z, z)) rightHP :=
    hAc.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hsub hz, hz⟩
  have hzcont : ContinuousOn (diskLogPt b q) rightHP := by
    have h1 : ContinuousOn (fun w => Complex.exp (ψ w)) rightHP :=
      Complex.continuous_exp.comp_continuousOn hd.continuousOn
    exact h1.congr fun w hw => ((hin w hw).1).symm
  have hmaps : MapsTo (diskLogPt b q) rightHP (b.exterior q) := fun w hw => (hin w hw).2.1
  have hαc : ContinuousOn (alpha b q) rightHP :=
    Complex.continuous_im.comp_continuousOn
      ((hQs.1.continuousOn.comp hzcont hmaps).sub (hLs.1.continuousOn.comp hzcont hmaps))
  set g : ℂ → ℝ := fun z => A (z, z) - alpha b q z with hg
  have hgn : ∀ z ∈ rightHP, ∃ n : ℤ, g z = n * (2*π) := by
    intro z hz
    have h1 : ArgOf (A (z, z)) (deriv ψ z) := by
      have := hArg z (hsub hz) z hz
      rwa [dd, if_pos rfl] at this
    have h2 := hArgR z hz
    have hn0 : (‖deriv ψ z‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 h1.1
    have h3 : cis (A (z, z)) = cis (alpha b q z) := mul_left_cancel₀ hn0 (h1.2.symm.trans h2.2)
    have h4 : Complex.exp (((A (z,z) - alpha b q z : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      show cis (A (z,z)) / cis (alpha b q z) = 1
      rw [h3, div_self (show cis (alpha b q z) ≠ 0 from Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
    refine ⟨n, ?_⟩
    have h5 := congrArg Complex.im hn
    simpa [hg] using h5
  have hRm : (R:ℂ) ∈ rightHP := hrp R hR
  have hgR : g R = 0 := by
    have h1 := hArgR R hRm
    have h2 : |alpha b q R| < π := hR0 R hRR0.le
    have h3 : (deriv ψ R).arg = alpha b q R := by
      conv_lhs => rw [h1.2]
      rw [show cis (alpha b q R) = Complex.cos (alpha b q R) + Complex.sin (alpha b q R) * I from
        Complex.exp_mul_I _]
      exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h1.1)
        ⟨(abs_lt.1 h2).1, (abs_lt.1 h2).2.le⟩
    rw [hg]
    simp only
    rw [hAR, h3, sub_self]
  have hpre : IsPreconnected rightHP := (convex_halfSpace_re_gt 0).isPreconnected
  intro z hz
  have h1 : g z = g R := const_of_turns hpre (hdiag.sub hαc) hgn hz hRm
  rw [hgR] at h1
  exact sub_eq_zero.1 h1

end Items
end IGBlueprint.Lib.N27_1.Q025
