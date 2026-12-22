import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N29_1T
import IGBlueprint.Lib.N29_1V
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N29_1
namespace Items

variable {U : Window} {b : PlaneRay} {T q : ℝ}

open N4_2

/-- The logarithmic coordinate of the exterior, from the reciprocal disk alone. -/
theorem exteriorLog_of_disk (hf : reciprocalDisk (b.trace q) q (b.inv q)) :
    ∃ ψ : ℂ → ℂ, LogExterior b q ψ := by
  have hK0 : (0:ℂ) ∈ b.trace q := mem_insert _ _
  obtain ⟨hGd, hG0, hGe⟩ := logAt_diskB hf hK0
  set G := logAt D (diskB q (b.inv q)) 0 0 with hG
  set ζ : ℂ → ℂ := fun w => Complex.exp (-(b.U q : ℂ)*I-w) with hζ
  set ψ : ℂ → ℂ := fun w => (q:ℂ) + w + b.U q * I + bdLog q (b.inv q) (ζ w) with hψ
  have hz_eq : ∀ w, diskLogPt b q w = chart (b.inv q) (ζ w) := fun _ => rfl
  have hζn : ∀ w, ‖ζ w‖ = Real.exp (-w.re) := by
    intro w
    simp [hζ, Complex.norm_exp]
  have hζ0 : ∀ w, ζ w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hP : ∀ w ∈ rightHP, ζ w ∈ (puncDisc : Set ℂ) := by
    intro w hw
    refine ⟨?_, fun h0 => hζ0 w h0⟩
    rw [mem_ball_zero_iff, hζn, Real.exp_lt_one_iff, neg_lt_zero]
    exact hw
  have hζd : ∀ w, HasDerivAt ζ (-(ζ w)) w := by
    intro w
    have h1 := ((hasDerivAt_id w).const_sub (-(b.U q : ℂ)*I)).cexp
    simpa [hζ] using h1
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun w => (hζd w).continuousAt
  have hbd : ∀ ξ ∈ D, bdLog q (b.inv q) ξ = G ξ := by
    intro ξ hξ
    have : (𝓝[D] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hξ)
    exact (hGd.continuousOn ξ hξ).tendsto.limUnder_eq
  have hext : ∀ ξ ∈ (puncDisc : Set ℂ), chart (b.inv q) ξ ∈ b.exterior q := by
    intro ξ hξ
    rw [← exterior_eq hf]
    exact mem_image_of_mem _ hξ
  have hexo : IsOpen (b.exterior q) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hQs : DifferentiableOn ℂ (qLog b q) (b.exterior q) ∧
      Tendsto (qLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q, Complex.exp (qLog b q z) = z * b.jCoord q z / Real.exp q :=
    extLog_Q_spec hf
  have hLs : DifferentiableOn ℂ (lLog b q) (b.exterior q) ∧
      Tendsto (lLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q,
        Complex.exp (lLog b q z) = -z ^ 2 * deriv (b.jCoord q) z / Real.exp q :=
    extLog_L_spec hf
  obtain ⟨hQd, hQ0, hQe⟩ := hQs
  obtain ⟨-, -, hLe⟩ := hLs
  have hj : ∀ ξ ∈ (puncDisc : Set ℂ), b.jCoord q (chart (b.inv q) ξ) = ξ :=
    fun ξ hξ => jCoord_chart hf hξ
  have heq0 : (Real.exp q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hexpQ : ∀ ξ ∈ (puncDisc : Set ℂ),
      Complex.exp (qLog b q (chart (b.inv q) ξ)) = diskB q (b.inv q) ξ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := fun h0 => hξ.2 h0
    rw [hQe _ (hext ξ hξ), hj ξ hξ, diskB_eq_extB hξ0]
    show chart (b.inv q) ξ * ξ / (Real.exp q : ℂ) =
      (Real.exp (-q) : ℂ) * ξ * chart (b.inv q) ξ
    rw [Real.exp_neg, Complex.ofReal_inv]
    field_simp
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected rightHP := (convex_halfSpace_re_gt 0).isPreconnected
  have hF := isConformalBijection_chart hf
  have hzd : ∀ w ∈ rightHP, HasDerivAt (fun w => chart (b.inv q) (ζ w))
      (deriv (chart (b.inv q)) (ζ w) * -(ζ w)) w := by
    intro w hw
    exact ((hF.1.differentiableAt (puncDisc.isOpen.mem_nhds (hP w hw))).hasDerivAt).comp w (hζd w)
  have hQz : ∀ w ∈ rightHP, HasDerivAt (fun w => qLog b q (chart (b.inv q) (ζ w)))
      (deriv (qLog b q) (chart (b.inv q) (ζ w)) *
        (deriv (chart (b.inv q)) (ζ w) * -(ζ w))) w := by
    intro w hw
    exact ((hQd.differentiableAt (hexo.mem_nhds (hext _ (hP w hw)))).hasDerivAt).comp w
      (hzd w hw)
  have hDw : ∀ w ∈ rightHP, ζ w ∈ D := fun w hw => (hP w hw).1
  have hGz : ∀ w ∈ rightHP, HasDerivAt (fun w => G (ζ w)) (deriv G (ζ w) * -(ζ w)) w := by
    intro w hw
    have hDo : IsOpen D := isOpen_ball
    exact ((hGd.differentiableAt (hDo.mem_nhds (hDw w hw))).hasDerivAt).comp w (hζd w)
  set H : ℂ → ℂ := fun w => qLog b q (chart (b.inv q) (ζ w)) - G (ζ w) with hH
  have hHexp : ∀ w ∈ rightHP, Complex.exp (H w) = 1 := by
    intro w hw
    have h1 : Complex.exp (G (ζ w)) = diskB q (b.inv q) (ζ w) := hGe _ (hDw w hw)
    rw [hH]
    simp only [Complex.exp_sub]
    rw [hexpQ _ (hP w hw), ← h1, div_self (Complex.exp_ne_zero _)]
  have hHd : ∀ w ∈ rightHP, HasDerivAt H 0 w := by
    intro w hw
    have h0 := (hQz w hw).sub (hGz w hw)
    have h1 := h0.cexp
    have h2 : HasDerivAt (fun w => Complex.exp (H w)) 0 w :=
      (hasDerivAt_const w (1:ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (hopen.mem_nhds hw) hHexp)
    have h3 := (mul_eq_zero.1 (h1.unique h2)).resolve_left (Complex.exp_ne_zero _)
    rwa [h3] at h0
  have hconst : ∀ w ∈ rightHP, H w = H 1 := by
    intro w hw
    have h1 : (1:ℂ) ∈ rightHP := by
      show (0:ℝ) < (1:ℂ).re
      norm_num
    exact hopen.is_const_of_deriv_eq_zero hpre
      (fun x hx => (hHd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hHd x hx).deriv) hw h1
  have hH1 : H 1 = 0 := by
    have hζt : Tendsto (fun n : ℕ => ζ n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr fun n => ?_
      simp [hζn]
    have hRd := differentiableOn_recipChart hf hK0
    have hRi := injOn_recipChart hf hK0
    have h0D : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
    have hev : ∀ᶠ n : ℕ in atTop, (n:ℂ) ∈ rightHP := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      show (0:ℝ) < (n:ℂ).re
      simpa using hn
    have hRt : Tendsto (fun n : ℕ => recipChart (b.inv q) (ζ n)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc := (hRd.differentiableAt (isOpen_ball.mem_nhds h0D)).continuousAt
        have := hc.tendsto.comp hζt
        rwa [recipChart_zero hf] at this
      · filter_upwards [hev] with n hn h0
        have h1 : recipChart (b.inv q) (ζ n) = recipChart (b.inv q) 0 := by
          rw [recipChart_zero hf]
          exact h0
        exact hζ0 _ (hRi (hP _ hn).1 h0D h1)
    have hzt : Tendsto (fun n : ℕ => chart (b.inv q) (ζ n)) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      have h1 := Filter.tendsto_inv₀_nhdsNE_zero.comp hRt
      refine h1.congr' ?_
      filter_upwards [hev] with n hn
      simp only [Function.comp_apply]
      rw [recipChart_eq hf (hP _ hn), inv_inv]
    have hGt : Tendsto (fun n : ℕ => G (ζ n)) atTop (𝓝 0) := by
      have hDo : IsOpen D := isOpen_ball
      have hc := (hGd.differentiableAt (hDo.mem_nhds h0D)).continuousAt
      have := hc.tendsto.comp hζt
      rwa [hG0] at this
    have hHt : Tendsto (fun n : ℕ => H n) atTop (𝓝 (0 - 0)) := (hQ0.comp hzt).sub hGt
    rw [sub_zero] at hHt
    have hHt' : Tendsto (fun n : ℕ => H n) atTop (𝓝 (H 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      exact (hconst _ hn).symm
    exact tendsto_nhds_unique hHt' hHt
  have hQG : ∀ w ∈ rightHP, qLog b q (chart (b.inv q) (ζ w)) = G (ζ w) := by
    intro w hw
    have h1 := (hconst w hw).trans hH1
    exact sub_eq_zero.1 h1
  have hform : ∀ w ∈ rightHP,
      ψ w = (q:ℂ) + w + b.U q * I + qLog b q (chart (b.inv q) (ζ w)) := by
    intro w hw
    rw [hψ]
    simp only
    rw [hbd _ (hDw w hw), hQG w hw]
  have hmul : ∀ w, Complex.exp ((q:ℂ) + w + b.U q * I) * extB q (b.inv q) (ζ w) =
      chart (b.inv q) (ζ w) := by
    intro w
    have h1 : Complex.exp ((q:ℂ) + w + b.U q * I) * (Real.exp (-q) : ℂ) * ζ w = 1 := by
      rw [Complex.ofReal_exp, hζ]
      simp only
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    show Complex.exp ((q:ℂ) + w + b.U q * I) *
      ((Real.exp (-q) : ℂ) * ζ w * chart (b.inv q) (ζ w)) = chart (b.inv q) (ζ w)
    linear_combination chart (b.inv q) (ζ w) * h1
  have hexpψ : ∀ w ∈ rightHP, Complex.exp (ψ w) = chart (b.inv q) (ζ w) := by
    intro w hw
    have hξ0 : ζ w ≠ 0 := hζ0 w
    rw [hψ]
    simp only
    rw [hbd _ (hDw w hw), Complex.exp_add, hGe _ (hDw w hw), diskB_eq_extB hξ0]
    exact hmul w
  have hderiv : ∀ w ∈ rightHP, HasDerivAt ψ
      (Complex.exp (qLog b q (chart (b.inv q) (ζ w)) -
        lLog b q (chart (b.inv q) (ζ w)))) w := by
    intro w hw
    set z := chart (b.inv q) (ζ w) with hz
    set c := deriv (chart (b.inv q)) (ζ w) with hc
    have hzm : z ∈ b.exterior q := hext _ (hP w hw)
    have hjz : b.jCoord q z = ζ w := hj _ (hP w hw)
    have hjd : HasDerivAt (b.jCoord q) c⁻¹ z := by
      have := hasDerivAt_jCoord hf hzm
      rwa [hjz] at this
    have hQz' := hQe z hzm
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 : Complex.exp (qLog b q z) = 0 := by rw [hQz', h0]; simp
      exact Complex.exp_ne_zero _ h1
    have hLz := hLe z hzm
    rw [hjd.deriv] at hLz
    have hc0 : c ≠ 0 := by
      intro h0
      have h1 : Complex.exp (lLog b q z) = 0 := by rw [hLz, h0]; simp
      exact Complex.exp_ne_zero _ h1
    have hξ0 : ζ w ≠ 0 := hζ0 w
    have hA : HasDerivAt (fun x => Complex.exp (qLog b q x))
        (Complex.exp (qLog b q z) * deriv (qLog b q) z) z :=
      ((hQd.differentiableAt (hexo.mem_nhds hzm)).hasDerivAt).cexp
    have hB : HasDerivAt (fun x => Complex.exp (qLog b q x))
        ((1 * b.jCoord q z + z * c⁻¹) / (Real.exp q : ℂ)) z :=
      (((hasDerivAt_id z).mul hjd).div_const _).congr_of_eventuallyEq
        (eventually_of_mem (hexo.mem_nhds hzm) hQe)
    have hAB := hA.unique hB
    rw [hQz', hjz] at hAB
    have hQ' : deriv (qLog b q) z = 1/z + 1/(c * ζ w) := by
      field_simp at hAB ⊢
      linear_combination hAB
    have hval : Complex.exp (qLog b q z - lLog b q z) = -(c * ζ w) / z := by
      rw [Complex.exp_sub, hQz', hLz, hjz]
      field_simp
    have h1 := (((hasDerivAt_id w).const_add (q:ℂ)).add_const (b.U q * I)).add (hQz w hw)
    have h2 : HasDerivAt ψ (1 + deriv (qLog b q) z * (c * -(ζ w))) w :=
      h1.congr_of_eventuallyEq (eventually_of_mem (hopen.mem_nhds hw) hform)
    have h3 : 1 + deriv (qLog b q) z * (c * -(ζ w)) =
        Complex.exp (qLog b q z - lLog b q z) := by
      rw [hQ', hval]
      field_simp
      ring
    rwa [h3] at h2
  refine ⟨ψ, fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt, ?_, hform,
    ?_, ?_, ?_⟩
  · intro w hw w' hw' hww
    have h1 : chart (b.inv q) (ζ w) = chart (b.inv q) (ζ w') := by
      rw [← hexpψ w hw, ← hexpψ w' hw', hww]
    have h2 : ζ w = ζ w' := by
      rw [← hj _ (hP w hw), ← hj _ (hP w' hw'), h1]
    rw [hψ] at hww
    simp only at hww
    rw [h2] at hww
    linear_combination hww
  · intro w hw
    exact ⟨hexpψ w hw, hext _ (hP w hw), (hderiv w hw).deriv⟩
  · intro w hne hre
    have hξc : ζ w ∈ closure D := by
      rw [closure_D_eq, mem_closedBall_zero_iff, hζn, hre]
      simp
    obtain ⟨v, hv0, hv⟩ : ∃ v : ℂ, v ≠ 0 ∧ b.inv q (pt (ζ w)) = pt v := by
      have hne' : value (b.inv q (pt (ζ w))) ≠ 0 := hne
      cases hc : b.inv q (pt (ζ w)) using OnePoint.rec with
      | infty => rw [hc] at hne'; exact absurd rfl hne'
      | coe v =>
        rw [hc] at hne'
        exact ⟨v, hne', rfl⟩
    obtain ⟨hcont, hexpb, -⟩ := bdLog_props hf hK0 hξc hv0 hv
    have hmaps : MapsTo ζ (insert w rightHP) (closure D) := by
      rintro x (rfl | hx)
      · exact hξc
      · exact subset_closure (hDw x hx)
    refine ⟨?_, ?_⟩
    · have h1 : ContinuousWithinAt (fun x => bdLog q (b.inv q) (ζ x)) (insert w rightHP) w :=
        ContinuousWithinAt.comp (g := bdLog q (b.inv q)) (f := ζ) hcont
          hζc.continuousWithinAt hmaps
      exact (((continuous_const.add continuous_id).add continuous_const).continuousWithinAt).add h1
    · rw [hψ]
      simp only
      rw [Complex.exp_add, hexpb]
      exact hmul w
  · rw [tipLog_eq_drvLog]
    have h1 : ζ 0 = cis (-b.U q) := by
      simp [hζ, cis]
    rw [hψ]
    simp only [drvLog, h1]
    ring

/-- The behaviour of the exterior logarithm far out along a horizontal line. -/
theorem exteriorLog_far_of_disk {ψ : ℂ → ℂ}
    (hf : reciprocalDisk (b.trace q) q (b.inv q))
    (hl : LogExterior b q ψ) {u : ℂ} (hu : u.re = 0) :
    Tendsto (fun r : ℝ => alpha b q (u + r)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => deriv ψ (u + r)) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => (ψ (u + r)).re) atTop atTop := by
  obtain ⟨-, -, hform, hin, -, -⟩ := hl
  have hK0 : (0:ℂ) ∈ b.trace q := mem_insert _ _
  set ζ : ℝ → ℂ := fun r => Complex.exp (-(b.U q : ℂ)*I-(u+(r:ℂ))) with hζ
  have hζn : ∀ r, ‖ζ r‖ = Real.exp (-r) := fun r => by simp [hζ, Complex.norm_exp, hu]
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
  have hzc : Tendsto (fun r : ℝ => diskLogPt b q (u + r)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h1 := Filter.tendsto_inv₀_nhdsNE_zero.comp hRt
    refine h1.congr' ?_
    filter_upwards [hP] with r hr
    simp only [Function.comp_apply]
    rw [recipChart_eq hf hr, inv_inv]
    rfl
  have hQs : DifferentiableOn ℂ (qLog b q) (b.exterior q) ∧
      Tendsto (qLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q, Complex.exp (qLog b q z) = z * b.jCoord q z / Real.exp q :=
    extLog_Q_spec hf
  have hLs : DifferentiableOn ℂ (lLog b q) (b.exterior q) ∧
      Tendsto (lLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q,
        Complex.exp (lLog b q z) = -z ^ 2 * deriv (b.jCoord q) z / Real.exp q :=
    extLog_L_spec hf
  have hqlim : Tendsto (fun r : ℝ => qLog b q (diskLogPt b q (u + r))) atTop (𝓝 0) :=
    hQs.2.1.comp hzc
  have hllim : Tendsto (fun r : ℝ => lLog b q (diskLogPt b q (u + r))) atTop (𝓝 0) :=
    hLs.2.1.comp hzc
  have hdlim : Tendsto (fun r : ℝ => qLog b q (diskLogPt b q (u + r)) -
      lLog b q (diskLogPt b q (u + r))) atTop (𝓝 0) := by simpa using hqlim.sub hllim
  have hrp : ∀ r : ℝ, 0 < r → u + (r:ℂ) ∈ rightHP := fun r hr => by
    show (0:ℝ) < (u + (r:ℂ)).re
    rw [add_re, hu, ofReal_re, zero_add]
    exact hr
  refine ⟨?_, ?_, ?_⟩
  · have := (Complex.continuous_im.tendsto 0).comp hdlim
    simpa [alpha, Function.comp_def] using this
  · have h1 := (Complex.continuous_exp.tendsto 0).comp hdlim
    rw [Complex.exp_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact ((hin _ (hrp r hr)).2.2).symm
  · have h1 := (Complex.continuous_re.tendsto 0).comp hqlim
    have h2 : ∀ᶠ r : ℝ in atTop, (q - 1) + r ≤ (ψ (u + r)).re := by
      filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds
        (by norm_num : (-1:ℝ) < (0:ℂ).re))] with r hr h3
      rw [hform _ (hrp r hr)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, hu, zero_add]
      simp only [Function.comp_apply] at h3
      linarith
    exact tendsto_atTop_mono' _ h2 (tendsto_atTop_add_const_left _ _ tendsto_id)

/-- IG 27.1 piece 7.11: the logarithmic coordinate of the exterior, up to the boundary. -/
theorem exteriorLog (h : ExitReg U b T) (hq : q ≤ T) :
    ∃ ψ : ℂ → ℂ, LogExterior b q ψ :=
  exteriorLog_of_disk (h.1.1.2.2.2 q hq).2.1.1

end Items
end IGBlueprint.Lib.N27_1.Q025
