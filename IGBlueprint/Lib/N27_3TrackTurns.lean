import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_1_NormPairs
import IGBlueprint.Lib.N27_1_ExteriorLog
import IGBlueprint.Lib.N27_1_ExteriorCarry
import IGBlueprint.Lib.N27_1_ExpTurn
import IGBlueprint.Lib.N27_1LiveSecants
import IGBlueprint.Lib.N27_1RayLog
import IGBlueprint.Lib.N27_1Half12
import IGBlueprint.Lib.N27_1Half13
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_4_TipPairs

/-!
27.3, part D: the turn identity along an arm track. The exterior logarithm of the past of the
single ray at the launch time identifies the integer number of turns between the secant arguments
of the passage and those read in the chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N25_6 (exteriorPhase)
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N21_3

namespace TrackTurns

/-! ### Arguments -/

theorem argOf_of_pos {x r : ℝ} {z : ℂ} (hr : 0 < r) (h : z = (r : ℂ) * cis x) : ArgOf x z := by
  have hc : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn : ‖z‖ = r := by rw [h, norm_mul, hc, mul_one, Complex.norm_of_nonneg hr.le]
  refine ⟨?_, by rw [hn]; exact h⟩
  intro h0
  rw [h0, norm_zero] at hn
  exact hr.ne hn

theorem argOf_pos_rep {x : ℝ} {z : ℂ} (h : ArgOf x z) :
    ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * cis x :=
  ⟨‖z‖, norm_pos_iff.2 h.1, h.2⟩

theorem argOf_turns {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ n : ℤ, x - y = n * (2 * π) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have h3 : cis x = cis y := mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  have h4 : Complex.exp (((x - y : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    show cis x / cis y = 1
    rw [h3, div_self (show cis y ≠ 0 from Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
  refine ⟨n, ?_⟩
  have h5 := congrArg Complex.im hn
  simpa using h5

theorem im_of_argOf {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.im = ‖z‖ * Real.sin x := by
  conv_lhs => rw [h.2]
  rw [Complex.im_ofReal_mul]
  congr 1
  exact Complex.exp_ofReal_mul_I_im x

/-! ### The half plane with its corner -/

theorem convex_insert_H : Convex ℝ (insert (0 : ℂ) H) := by
  intro x hx y hy a b ha hb hab
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have hH : ∀ w : ℂ, w ∈ H ↔ 0 < w.im := fun _ => Iff.rfl
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left
    simp
  · rcases hb.eq_or_lt with h | h
    · left
      simp [← h]
    · right
      rw [hH, him]
      simpa using mul_pos h ((hH y).1 hy)
  · rcases ha.eq_or_lt with h | h
    · left
      simp [← h]
    · right
      rw [hH, him]
      simpa using mul_pos h ((hH x).1 hx)
  · right
    exact (convex_halfSpace_im_gt 0) hx hy ha hb hab

theorem convex_H : Convex ℝ H := convex_halfSpace_im_gt 0

theorem isOpen_H' : IsOpen H := QuantumZipper.isOpen_H

theorem I_mem_H : I ∈ H := show (0 : ℝ) < I.im by simp

theorem mul_mem_H {s : ℝ} (hs : 0 < s) {ζ : ℂ} (hζ : ζ ∈ H) : (s : ℂ) * ζ ∈ H := by
  show 0 < ((s : ℂ) * ζ).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hs hζ

theorem mul_mem_insert {s : ℝ} (hs : 0 ≤ s) {ζ : ℂ} (hζ : ζ ∈ H) :
    (s : ℂ) * ζ ∈ insert (0 : ℂ) H := by
  rcases hs.eq_or_lt with h | h
  · left
    simp [← h]
  · exact Or.inr (mul_mem_H h hζ)

/-! ### The exterior logarithm with all its angles -/

theorem exterior_lift {b : PlaneRay} {u : ℝ} (hf : reciprocalDisk (b.trace u) u (b.inv u))
    (htip : b.inv u (cpt (b.w u)) = pt (b.η u)) (hexp : Complex.exp (b.tipLog u) = b.η u)
    (M : ℝ) :
    ∃ ψ : ℂ → ℂ, LogExterior b u ψ ∧ diskLogPt b u 0 = b.η u ∧
      ContinuousOn ψ (insert (0 : ℂ) rightHP) ∧ InjOn ψ (insert (0 : ℂ) rightHP) ∧
      (∀ w ∈ rightHP, deriv ψ w ≠ 0) ∧ ∃ R : ℝ, 0 < R ∧ M < (ψ R).re ∧
      ∃ A : ℂ × ℂ → ℝ, ContinuousOn A ((insert (0 : ℂ) rightHP) ×ˢ rightHP) ∧
        (∀ z ∈ insert (0 : ℂ) rightHP, ∀ w ∈ rightHP, ArgOf (A (z, w)) (N4_2.dd ψ z w)) ∧
        A (0, R) = (ψ R - ψ 0).arg ∧ ∀ w ∈ rightHP, A (w, w) = alpha b u w := by
  obtain ⟨ψ, hl⟩ := Q025.Items.exteriorLog_of_disk (b := b) (q := u) hf
  have hfar := Q025.Items.exteriorLog_far_of_disk (b := b) (q := u) (ψ := ψ) hf hl
    (u := 0) (by simp)
  have hl' := hl
  obtain ⟨hd, hinj, hform, hin, hbd, h0⟩ := hl
  simp only [zero_add] at hfar
  obtain ⟨hα, hder, hInf⟩ := hfar
  have hη0 : b.η u ≠ 0 := by
    rw [← hexp]
    exact Complex.exp_ne_zero _
  have hz0 : diskLogPt b u 0 = b.η u := by
    have harg : cis (cis (b.U u)).arg = cis (b.U u) := by
      have h3 := Complex.norm_mul_exp_arg_mul_I (cis (b.U u))
      rw [show ‖cis (b.U u)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, Complex.ofReal_one,
        one_mul] at h3
      exact h3
    have key : ∀ t : ℝ, cis (-t) = (cis t)⁻¹ := fun t => by simp [cis, ← Complex.exp_neg]
    have h2 : cpt (b.w u) = pt (Complex.exp (-(b.U u : ℂ) * I - 0)) := by
      show pt (cis (-(cis (b.U u)).arg)) = _
      rw [key, harg, ← key]
      congr 1
      simp [cis]
    show value (b.inv u (pt (Complex.exp (-(b.U u : ℂ) * I - 0)))) = b.η u
    rw [← h2, htip]
    rfl
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have hbd0 := hbd 0 (by rw [hz0]; exact hη0) (by simp)
  have hc : ContinuousOn ψ (insert (0 : ℂ) rightHP) := by
    rintro w (rfl | hw)
    · exact hbd0.1
    · exact ((hd w hw).differentiableAt (hopen.mem_nhds hw)).continuousAt.continuousWithinAt
  have hηt : b.η u ∈ b.trace u := mem_insert_of_mem _ ⟨u, le_refl u, rfl⟩
  have hne0 : ∀ w ∈ rightHP, ψ w ≠ ψ 0 := by
    intro w hw hww
    have h1 := congrArg Complex.exp hww
    rw [(hin w hw).1, hbd0.2, hz0] at h1
    have h2 : pt (diskLogPt b u w) ∈ unboundedComp (b.trace u) := (hin w hw).2.1
    rw [h1] at h2
    exact unboundedComp_subset _ h2 ⟨_, hηt, rfl⟩
  have h00 : (0 : ℂ) ∉ rightHP := by simp [rightHP]
  have hi : InjOn ψ (insert (0 : ℂ) rightHP) := by
    refine (injOn_insert h00).2 ⟨hinj, ?_⟩
    rintro ⟨w, hw, hww⟩
    exact hne0 w hw hww
  have hd0 : ∀ w ∈ rightHP, deriv ψ w ≠ 0 := by
    intro w hw
    rw [(hin w hw).2.2]
    exact Complex.exp_ne_zero _
  have hrp : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ rightHP := fun r hr => by
    show (0 : ℝ) < (r : ℂ).re
    simpa using hr
  have hdpos : ∀ᶠ r : ℝ in atTop, 0 < (deriv ψ r).re := by
    have h1 := (Complex.continuous_re.tendsto 1).comp hder
    exact h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  have hreD : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => (ψ r).re) (deriv ψ r).re r := by
    intro r hr
    exact ((hd _ (hrp r hr)).differentiableAt
      (hopen.mem_nhds (hrp r hr))).hasDerivAt.real_of_complex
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
    ((hα.abs).eventually (gt_mem_nhds (by simpa using Real.pi_pos : |(0 : ℝ)| < π)))
  have hcR : ContinuousOn (fun r : ℝ => (ψ r).re) (Icc 0 R0) := by
    refine Complex.continuous_re.comp_continuousOn
      (hc.comp Complex.continuous_ofReal.continuousOn fun r hr => ?_)
    rcases hr.1.lt_or_eq with h1 | h1
    · exact mem_insert_of_mem _ (hrp r h1)
    · rw [← h1]
      exact mem_insert _ _
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn hcR).bddAbove
  obtain ⟨R, hR, hMR, hpos⟩ := ExteriorFar hc hInf hdpos hm (max M M0)
  have hRR0 : R0 < R := by
    by_contra hle
    rw [not_lt] at hle
    exact absurd (hM0 ⟨R, ⟨hR.le, hle⟩, rfl⟩) (not_le.2 ((le_max_right _ _).trans_lt hMR))
  obtain ⟨A, ⟨hAc, hArg⟩, hA0, hAR⟩ := ExteriorPairs hc hd hi hd0 hR hpos
  refine ⟨ψ, hl', hz0, hc, hi, hd0, R, hR, (le_max_left _ _).trans_lt hMR, A, hAc, hArg, hA0, ?_⟩
  have hsub : rightHP ⊆ insert (0 : ℂ) rightHP := subset_insert _ _
  have hQs : DifferentiableOn ℂ (qLog b u) (b.exterior u) ∧
      Tendsto (qLog b u) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior u, Complex.exp (qLog b u z) = z * b.jCoord u z / Real.exp u :=
    extLog_Q_spec hf
  have hLs : DifferentiableOn ℂ (lLog b u) (b.exterior u) ∧
      Tendsto (lLog b u) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior u,
        Complex.exp (lLog b u z) = -z ^ 2 * deriv (b.jCoord u) z / Real.exp u :=
    extLog_L_spec hf
  have hArgR : ∀ z ∈ rightHP, ArgOf (alpha b u z) (deriv ψ z) := by
    intro z hz
    refine ⟨hd0 z hz, ?_⟩
    rw [(hin z hz).2.2, Complex.norm_exp]
    show _ = (Real.exp _ : ℂ) * Complex.exp ((alpha b u z : ℂ) * I)
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im _).symm
  have hdiag : ContinuousOn (fun z => A (z, z)) rightHP :=
    hAc.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hsub hz, hz⟩
  have hzcont : ContinuousOn (diskLogPt b u) rightHP := by
    have h1 : ContinuousOn (fun w => Complex.exp (ψ w)) rightHP :=
      Complex.continuous_exp.comp_continuousOn hd.continuousOn
    exact h1.congr fun w hw => ((hin w hw).1).symm
  have hmaps : MapsTo (diskLogPt b u) rightHP (b.exterior u) := fun w hw => (hin w hw).2.1
  have hαc : ContinuousOn (alpha b u) rightHP :=
    Complex.continuous_im.comp_continuousOn
      ((hQs.1.continuousOn.comp hzcont hmaps).sub (hLs.1.continuousOn.comp hzcont hmaps))
  have hgn : ∀ z ∈ rightHP, ∃ n : ℤ, A (z, z) - alpha b u z = n * (2 * π) := by
    intro z hz
    have h1 : ArgOf (A (z, z)) (deriv ψ z) := by
      have := hArg z (hsub hz) z hz
      rwa [N4_2.dd, if_pos rfl] at this
    exact argOf_turns h1 (hArgR z hz)
  have hRm : (R : ℂ) ∈ rightHP := hrp R hR
  have hgR : A (R, R) - alpha b u R = 0 := by
    have h1 := hArgR R hRm
    have h2 : |alpha b u R| < π := hR0 R hRR0.le
    have h3 : (deriv ψ R).arg = alpha b u R := by
      conv_lhs => rw [h1.2]
      rw [show cis (alpha b u R) = Complex.cos (alpha b u R) + Complex.sin (alpha b u R) * I from
        Complex.exp_mul_I _]
      exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h1.1)
        ⟨(abs_lt.1 h2).1, (abs_lt.1 h2).2.le⟩
    rw [hAR, h3, sub_self]
  have hpre : IsPreconnected rightHP := (convex_halfSpace_re_gt 0).isPreconnected
  intro w hw
  have h1 : A (w, w) - alpha b u w = A (R, R) - alpha b u R :=
    Q025.Items.const_of_turns (g := fun z => A (z, z) - alpha b u z) hpre (hdiag.sub hαc) hgn hw hRm
  rw [hgR] at h1
  exact sub_eq_zero.1 h1

/-! ### The exterior chart read in the logarithmic coordinate -/

theorem disk_lift {b : PlaneRay} {u a0 : ℝ} (hf : reciprocalDisk (b.trace u) u (b.inv u))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H (b.exterior u))
    {δ : ℂ → ℝ} (hδc : ContinuousOn δ H) (hδa : ∀ w ∈ H, ArgOf (δ w) (b.jCoord u (f w)))
    (hδl : Tendsto δ (𝓝[H] (0 : ℂ)) (𝓝 (-(b.U u))))
    (hJl : Tendsto (b.jCoord u ∘ f) (𝓝[H] (0 : ℂ)) (𝓝 (cis a0))) :
    ∃ q : ℂ → ℂ, q 0 = 0 ∧ ContinuousOn q (insert (0 : ℂ) H) ∧ DifferentiableOn ℂ q H ∧
      MapsTo q H rightHP ∧ InjOn q H ∧ (∀ w ∈ H, diskLogPt b u (q w) = f w) ∧
      (∀ w ∈ H, (q w).im = -(b.U u + δ w)) ∧
      ∀ w ∈ H, HasDerivAt q
        (-(deriv (b.jCoord u) (f w) * deriv f w) / b.jCoord u (f w)) w := by
  set q : ℂ → ℂ := fun w => if w = 0 then 0 else
    -(Real.log ‖b.jCoord u (f w)‖ : ℂ) - I * ((b.U u + δ w : ℝ) : ℂ) with hq
  have h0H : (0 : ℂ) ∉ H := fun h => by
    have : (0 : ℝ) < (0 : ℂ).im := h
    simp at this
  have hne : ∀ w ∈ H, w ≠ 0 := fun w hw h => h0H (h ▸ hw)
  have hqH : ∀ w ∈ H, q w = -(Real.log ‖b.jCoord u (f w)‖ : ℂ) - I * ((b.U u + δ w : ℝ) : ℂ) :=
    fun w hw => if_neg (hne w hw)
  have hJ : ∀ w ∈ H, b.jCoord u (f w) ∈ (puncDisc : Set ℂ) := fun w hw => jCoord_mem hf (hfm hw)
  have hJ0 : ∀ w ∈ H, b.jCoord u (f w) ≠ 0 := fun w hw => (hJ w hw).2
  have hJ1 : ∀ w ∈ H, ‖b.jCoord u (f w)‖ < 1 := fun w hw => mem_ball_zero_iff.1 (hJ w hw).1
  have hJd : ∀ w ∈ H, HasDerivAt (fun w => b.jCoord u (f w))
      (deriv (b.jCoord u) (f w) * deriv f w) w := by
    intro w hw
    have h1 : HasDerivAt f (deriv f w) w :=
      (hfd.differentiableAt (isOpen_H'.mem_nhds hw)).hasDerivAt
    have h2 := hasDerivAt_jCoord hf (hfm hw)
    exact h2.differentiableAt.hasDerivAt.comp w h1
  have hexpq : ∀ w ∈ H, Complex.exp (-(b.U u : ℂ) * I - q w) = b.jCoord u (f w) := by
    intro w hw
    have hn : (0 : ℝ) < ‖b.jCoord u (f w)‖ := norm_pos_iff.2 (hJ0 w hw)
    have e1 : -(b.U u : ℂ) * I - q w
        = (Real.log ‖b.jCoord u (f w)‖ : ℂ) + (δ w : ℂ) * I := by
      rw [hqH w hw]
      push_cast
      ring
    rw [e1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn]
    exact ((hδa w hw).2).symm
  have hqcH : ContinuousOn q H := by
    have h1 : ContinuousOn (fun w => b.jCoord u (f w)) H :=
      fun w hw => (hJd w hw).continuousAt.continuousWithinAt
    have h2 : ContinuousOn
        (fun w => -(Real.log ‖b.jCoord u (f w)‖ : ℂ) - I * ((b.U u + δ w : ℝ) : ℂ)) H := by
      refine ContinuousOn.sub ?_ ?_
      · exact (Complex.continuous_ofReal.comp_continuousOn
          (h1.norm.log fun w hw => (norm_pos_iff.2 (hJ0 w hw)).ne')).neg
      · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.add hδc))
    exact h2.congr hqH
  have hqd : ∀ w ∈ H, HasDerivAt q
      (-(deriv (b.jCoord u) (f w) * deriv f w) / b.jCoord u (f w)) w := by
    intro w0 hw0
    have hH := isOpen_H'.mem_nhds hw0
    have hqc : ContinuousAt q w0 := hqcH.continuousAt hH
    have hev : ∀ᶠ w in 𝓝 w0, q w = q w0 - Complex.log (b.jCoord u (f w) / b.jCoord u (f w0)) := by
      have h1 : ∀ᶠ w in 𝓝 w0, |(q w0 - q w).im| < π := by
        have h2 : ContinuousAt (fun w => |(q w0 - q w).im|) w0 :=
          (Complex.continuous_im.continuousAt.comp (continuousAt_const.sub hqc)).abs
        refine h2.eventually_lt_const ?_
        simpa using Real.pi_pos
      filter_upwards [h1, hH] with w hw hwH
      have h3 : Complex.exp (q w0 - q w) = b.jCoord u (f w) / b.jCoord u (f w0) := by
        rw [← hexpq w hwH, ← hexpq w0 hw0, ← Complex.exp_sub]
        congr 1
        ring
      rw [← h3, Complex.log_exp (abs_lt.1 hw).1 (abs_lt.1 hw).2.le]
      ring
    have h4 : HasDerivAt (fun w => b.jCoord u (f w) / b.jCoord u (f w0))
        (deriv (b.jCoord u) (f w0) * deriv f w0 / b.jCoord u (f w0)) w0 :=
      (hJd w0 hw0).div_const _
    have h5 : b.jCoord u (f w0) / b.jCoord u (f w0) = 1 := div_self (hJ0 w0 hw0)
    have h6 := (h4.clog (by rw [h5]; exact Complex.one_mem_slitPlane)).const_sub (q w0)
    rw [h5, div_one] at h6
    rw [neg_div]
    exact h6.congr_of_eventuallyEq hev
  refine ⟨q, if_pos rfl, ?_, fun w hw => (hqd w hw).differentiableAt.differentiableWithinAt, ?_, ?_,
    ?_, ?_, hqd⟩
  · have hq00 : q 0 = 0 := if_pos rfl
    rintro w (rfl | hw)
    · rw [continuousWithinAt_insert_self]
      show Tendsto q (𝓝[H] 0) (𝓝 (q 0))
      rw [hq00]
      have h1 : Tendsto (fun w => Real.log ‖b.jCoord u (f w)‖) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
        have h2 := hJl.norm
        rw [show ‖cis a0‖ = 1 from Complex.norm_exp_ofReal_mul_I _] at h2
        have h3 := h2.log one_ne_zero
        rwa [Real.log_one] at h3
      have h4 : Tendsto (fun w => b.U u + δ w) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
        simpa using hδl.const_add (b.U u)
      have h5 := ((Complex.continuous_ofReal.tendsto 0).comp h1).neg.sub
        (((Complex.continuous_ofReal.tendsto 0).comp h4).const_mul I)
      simp only [Complex.ofReal_zero, neg_zero, mul_zero, sub_zero] at h5
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hqH w hw).symm
    · exact (hqcH.continuousAt (isOpen_H'.mem_nhds hw)).continuousWithinAt
  · intro w hw
    show 0 < (q w).re
    have hn : (0 : ℝ) < ‖b.jCoord u (f w)‖ := norm_pos_iff.2 (hJ0 w hw)
    have h1 := Real.log_neg hn (hJ1 w hw)
    have h2 : (q w).re = -Real.log ‖b.jCoord u (f w)‖ := by
      rw [hqH w hw]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    rw [h2]
    exact neg_pos.2 h1
  · intro w1 h1 w2 h2 h
    have h3 : b.jCoord u (f w1) = b.jCoord u (f w2) := by
      rw [← hexpq w1 h1, ← hexpq w2 h2, h]
    have h4 := congrArg (chart (b.inv u)) h3
    rw [chart_jCoord hf (hfm h1), chart_jCoord hf (hfm h2)] at h4
    exact hfi h1 h2 h4
  · intro w hw
    show chart (b.inv u) (Complex.exp (-(b.U u : ℂ) * I - q w)) = f w
    rw [hexpq w hw, chart_jCoord hf (hfm hw)]
  · intro w hw
    rw [hqH w hw]
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
    ring

/-! ### The turn count -/

/-- Along a chart of the exterior with flank data at the tip, the secant arguments from the launch
differ from those of the chart by exactly `j` turns. -/
theorem launch_turns {b : PlaneRay} {u a0 : ℝ} {v : ℝ → ℂ} {J : Set ℝ} {aL : ℝ → ℝ → ℝ}
    (hf : reciprocalDisk (b.trace u) u (b.inv u))
    (htip : b.inv u (cpt (b.w u)) = pt (b.η u)) (hvu : v u = b.tipLog u)
    (hexp : ∀ s ≤ u, Complex.exp (v s) = b.η s)
    (huJ : u ∈ J) (hJd : ∀ t ∈ J, Iic t ⊆ J) (hvc : ContinuousOn v J)
    (hvlim : Tendsto (Complex.re ∘ v) atBot atBot) (haL : liftedSecants J v aL)
    (haLn : ∀ t ∈ J, ∀ᶠ s in atBot, aL s t = (v t - v s).arg)
    {f : ℂ → ℂ} {g : ℂ → ℝ} {j : ℤ}
    (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H (b.exterior u))
    {δ θ : ℂ → ℝ} (hδc : ContinuousOn δ H) (hδa : ∀ w ∈ H, ArgOf (δ w) (b.jCoord u (f w)))
    (hδl : Tendsto δ (𝓝[H] (0 : ℂ)) (𝓝 (-(b.U u))))
    (hθl : Tendsto θ (𝓝[H] (0 : ℂ)) (𝓝 (-(b.U u) + π / 2)))
    (hJl : Tendsto (b.jCoord u ∘ f) (𝓝[H] (0 : ℂ)) (𝓝 (cis a0)))
    (hflift : Lift H f (fun w => exteriorPhase b u (f w) - 2 * δ w + θ w))
    (hg : ∀ w ∈ H, g w = exteriorPhase b u (f w) - 2 * δ w + θ w - fullTurn * j)
    {p : ℝ → ℂ} {r : ℝ} (hur : u < r) (hpc : ContinuousOn p (Icc u r))
    (hpu : Tendsto (fun t => p t - p u) (𝓝[>] u) (𝓝 0))
    (hpH : ∀ t ∈ Ioc u r, p t - p u ∈ H) (hrJ : r ∈ J)
    (hpv : ∀ t ∈ Ioc u r, f (p t - p u) = Complex.exp (v t)) :
    ∃ T : ℂ × ℂ → ℝ, ContinuousOn T ((insert (0 : ℂ) H) ×ˢ H) ∧
      (∀ z ∈ H, ∀ w ∈ H, z ≠ w → ArgOf (T (z, w)) ((f w - f z) / (w - z))) ∧
      (∀ z ∈ H, T (z, z) = g z) ∧
      ∀ᶠ t in 𝓝[>] u, aL u t + expTurn (v u) (v t) - (p t - p u).arg - T (0, p t - p u)
        = fullTurn * j := by
  have hvexpu : Complex.exp (b.tipLog u) = b.η u := by rw [← hvu]; exact hexp u le_rfl
  have hIicJ : Iic u ⊆ J := hJd u huJ
  have hbdd : ∃ M : ℝ, ∀ s ≤ u, (v s).re < M := by
    have h1 := hvlim.eventually (eventually_lt_atBot (0 : ℝ))
    obtain ⟨N, hN⟩ := eventually_atBot.1 h1
    have h2 : ContinuousOn (fun s => (v s).re) (Icc (min N u) u) :=
      Complex.continuous_re.comp_continuousOn (hvc.mono fun s hs => hIicJ hs.2)
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn h2).bddAbove
    refine ⟨max M 0 + 1, fun s hs => ?_⟩
    rcases le_total s (min N u) with h | h
    · have h3 : (v s).re < 0 := hN s (h.trans (min_le_left _ _))
      have h4 := le_max_right M 0
      linarith
    · have h3 : (v s).re ≤ M := hM ⟨s, ⟨h, hs⟩, rfl⟩
      have h4 := le_max_left M 0
      linarith
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨ψ, hl, hz0, hψc, hψi, hψd0, R, hR, hMR, A, hAc, hAa, hA0, hAd⟩ :=
    exterior_lift (b := b) (u := u) hf htip hvexpu M
  obtain ⟨q, hq0, hqc, hqd, hqm, hqi, hqf, hqim, hqD⟩ :=
    disk_lift (b := b) (u := u) (a0 := a0) hf hfd hfi hfm hδc hδa hδl hJl
  have hl' := hl
  obtain ⟨hψd, -, hform, hin, -, hψ0⟩ := hl
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  set F : ℂ → ℂ := fun z => Complex.exp (ψ (q z)) with hF
  have hqm' : MapsTo q (insert (0 : ℂ) H) (insert (0 : ℂ) rightHP) := by
    rintro z (rfl | hz)
    · exact Or.inl hq0
    · exact Or.inr (hqm hz)
  have hψqc : ContinuousOn (fun z => ψ (q z)) (insert (0 : ℂ) H) := hψc.comp hqc hqm'
  have hFc : ContinuousOn F (insert (0 : ℂ) H) := Complex.continuous_exp.comp_continuousOn hψqc
  have hFf : ∀ z ∈ H, F z = f z := fun z hz => ((hin _ (hqm hz)).1).trans (hqf z hz)
  have hF0 : F 0 = b.η u := by
    show Complex.exp (ψ (q 0)) = _
    rw [hq0, hψ0, hvexpu]
  have hFd : DifferentiableOn ℂ F H := hfd.congr hFf
  have hFderiv : ∀ z ∈ H, deriv F z = deriv f z := by
    intro z hz
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_H'.mem_nhds hz] with w hw
    exact hFf w hw
  have hfd0 : ∀ z ∈ H, deriv f z ≠ 0 := fun z hz => (hflift.2 z hz).1
  have hFne0 : ∀ w ∈ H, F w ≠ F 0 := by
    intro w hw h
    rw [hFf w hw, hF0] at h
    have h2 : pt (f w) ∈ unboundedComp (b.trace u) := hfm hw
    rw [h] at h2
    exact unboundedComp_subset _ h2 ⟨_, mem_insert_of_mem _ ⟨u, le_refl u, rfl⟩, rfl⟩
  have hFi : ∀ z ∈ insert (0 : ℂ) H, ∀ w ∈ H, z ≠ w → F z ≠ F w := by
    rintro z (rfl | hz) w hw hzw h
    · exact hFne0 w hw h.symm
    · rw [hFf z hz, hFf w hw] at h
      exact hzw (hfi hz hw h)
  have hsubd : ((insert (0 : ℂ) H) ×ˢ H) ⊆
      {p : ℂ × ℂ | p.1 ∈ insert (0 : ℂ) H ∧ p.2 ∈ insert (0 : ℂ) H ∧ (p.1 = p.2 → p.1 ∈ H)} :=
    fun p hp => ⟨hp.1, Or.inr hp.2, fun h => h ▸ hp.2⟩
  have hDc : Convex ℝ ((insert (0 : ℂ) H) ×ˢ H) := convex_insert_H.prod convex_H
  have hII : ((I, I) : ℂ × ℂ) ∈ (insert (0 : ℂ) H) ×ˢ H := ⟨Or.inr I_mem_H, I_mem_H⟩
  -- the lift for the chart
  have hFdd : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd F p.1 p.2) ((insert (0 : ℂ) H) ×ˢ H) :=
    (N27_4.continuousOn_dd_tips hFc hFd).mono hsubd
  have hFdd0 : ∀ p ∈ (insert (0 : ℂ) H) ×ˢ H, N4_2.dd F p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · subst h
      rw [N4_2.dd, if_pos rfl, hFderiv _ hw]
      exact hfd0 _ hw
    · rw [N4_2.dd, if_neg h]
      exact div_ne_zero (sub_ne_zero.2 (hFi z hz w hw h)) (sub_ne_zero.2 h)
  have hT0 : ArgOf (g I) (N4_2.dd F I I) := by
    rw [N4_2.dd, if_pos rfl, hFderiv _ I_mem_H]
    have h1 := hflift.2 I I_mem_H
    obtain ⟨ρ1, hρ1, e1⟩ := argOf_pos_rep h1
    refine argOf_of_pos hρ1 (e1.trans ?_)
    congr 1
    rw [hg I I_mem_H]
    have h2 : cis (exteriorPhase b u (f I) - 2 * δ I + θ I - fullTurn * j)
        = cis (exteriorPhase b u (f I) - 2 * δ I + θ I) := by
      have h3 := Complex.exp_int_mul_two_pi_mul_I j
      unfold cis fullTurn
      rw [show (((exteriorPhase b u (f I) - 2 * δ I + θ I - 2 * π * (j : ℝ) : ℝ)) : ℂ) * I
          = ((exteriorPhase b u (f I) - 2 * δ I + θ I : ℝ) : ℂ) * I
            - (j : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
        Complex.exp_sub, h3, div_one]
    exact h2.symm
  obtain ⟨T, hTc, hTI, hTa⟩ := N5_3LiftBase.exists_arg_lift_convex hDc hFdd hFdd0 hII hT0
  have hgc : ContinuousOn g H := by
    have h1 : ContinuousOn (fun w => exteriorPhase b u (f w) - 2 * δ w + θ w - fullTurn * j) H :=
      hflift.1.sub continuousOn_const
    exact h1.congr hg
  have hdiagm : MapsTo (fun z : ℂ => (z, z)) H ((insert (0 : ℂ) H) ×ˢ H) :=
    fun z hz => ⟨Or.inr hz, hz⟩
  have hTd : ∀ z ∈ H, T (z, z) = g z := by
    have h1 : ∀ z ∈ H, ArgOf (g z) (deriv f z) := by
      intro z hz
      obtain ⟨ρ1, hρ1, e1⟩ := argOf_pos_rep (hflift.2 z hz)
      refine argOf_of_pos hρ1 (e1.trans ?_)
      congr 1
      rw [hg z hz]
      unfold cis fullTurn
      rw [show (((exteriorPhase b u (f z) - 2 * δ z + θ z - 2 * π * (j : ℝ) : ℝ)) : ℂ) * I
          = ((exteriorPhase b u (f z) - 2 * δ z + θ z : ℝ) : ℂ) * I
            - (j : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I j, div_one]
    have h2 : ∀ z ∈ H, ArgOf (T (z, z)) (deriv f z) := by
      intro z hz
      have h3 := hTa (z, z) (hdiagm hz)
      rwa [N4_2.dd, if_pos rfl, hFderiv _ hz] at h3
    exact N5_3LiftBase.arg_lifts_eqOn convex_H.isPreconnected
      (hTc.comp (continuous_id.prodMk continuous_id).continuousOn hdiagm) hgc h2 h1 I_mem_H hTI
  -- the lift for the logarithmic coordinate
  set β : ℂ → ℝ := fun w => -π - δ w + θ w with hβ
  have hqdd : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd q p.1 p.2) ((insert (0 : ℂ) H) ×ˢ H) :=
    (N27_4.continuousOn_dd_tips hqc hqd).mono hsubd
  have hq'0 : ∀ w ∈ H, deriv q w ≠ 0 := by
    intro w hw
    rw [(hqD w hw).deriv]
    have h1 := hasDerivAt_jCoord hf (hfm hw)
    have h2 : deriv (b.jCoord u) (f w) ≠ 0 := by
      intro h
      have h3 := (N25_6.exteriorPhase_arg hf (hfm hw)).1
      rw [h, div_zero] at h3
      exact h3 rfl
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero h2 (hfd0 w hw))) (jCoord_mem hf (hfm hw)).2
  have hqdd0 : ∀ p ∈ (insert (0 : ℂ) H) ×ˢ H, N4_2.dd q p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · subst h
      rw [N4_2.dd, if_pos rfl]
      exact hq'0 _ hw
    · rw [N4_2.dd, if_neg h]
      refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 h)
      rcases hz with rfl | hz
      · intro h1
        have h2 : (0 : ℝ) < (q w).re := hqm hw
        rw [← h1, hq0] at h2
        simp at h2
      · exact fun h1 => h (hqi hz hw h1)
  have hβa : ∀ w ∈ H, ArgOf (β w) (deriv q w) := by
    intro w hw
    obtain ⟨r1, hr1, e1⟩ := argOf_pos_rep (hflift.2 w hw)
    obtain ⟨r2, hr2, e2⟩ := argOf_pos_rep (hδa w hw)
    obtain ⟨r3, hr3, e3⟩ := argOf_pos_rep (N25_6.exteriorPhase_arg hf (hfm hw))
    refine argOf_of_pos (r := r1 * r2 / r3) (by positivity) ?_
    have hJ0 : b.jCoord u (f w) ≠ 0 := (jCoord_mem hf (hfm hw)).2
    have hJ' : deriv (b.jCoord u) (f w) ≠ 0 := by
      intro h
      have h3 := (N25_6.exteriorPhase_arg hf (hfm hw)).1
      rw [h, div_zero] at h3
      exact h3 rfl
    have hc3 : (r3 : ℂ) * cis (exteriorPhase b u (f w)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr3.ne') (Complex.exp_ne_zero _)
    have e4 : deriv (b.jCoord u) (f w) = (b.jCoord u (f w)) ^ 2
        / ((r3 : ℂ) * cis (exteriorPhase b u (f w))) := by
      rw [← e3, div_div_cancel₀ (pow_ne_zero 2 hJ0)]
    have e5 : -(deriv (b.jCoord u) (f w) * deriv f w) / b.jCoord u (f w)
        = -(b.jCoord u (f w) * deriv f w) / ((r3 : ℂ) * cis (exteriorPhase b u (f w))) := by
      rw [e4]
      field_simp
    rw [(hqD w hw).deriv, e5]
    have e6 : cis (β w) = -(cis (δ w) * cis (exteriorPhase b u (f w) - 2 * δ w + θ w)
        / cis (exteriorPhase b u (f w))) := by
      unfold cis
      rw [← Complex.exp_add, ← Complex.exp_sub,
        show ((β w : ℝ) : ℂ) * I = ((δ w : ℂ) * I
          + ((exteriorPhase b u (f w) - 2 * δ w + θ w : ℝ) : ℂ) * I
          - (exteriorPhase b u (f w) : ℂ) * I) - (π : ℂ) * I by
          simp only [hβ]; push_cast; ring,
        Complex.exp_sub _ ((π : ℂ) * I), Complex.exp_pi_mul_I, div_neg, div_one]
    rw [e6, e1, e2]
    push_cast
    field_simp
  have hB0 : ArgOf (β I) (N4_2.dd q I I) := by
    rw [N4_2.dd, if_pos rfl]
    exact hβa I I_mem_H
  obtain ⟨B, hBc, hBI, hBa⟩ := N5_3LiftBase.exists_arg_lift_convex hDc hqdd hqdd0 hII hB0
  have hβc : ContinuousOn β H := by
    have h1 : ContinuousOn (fun w => exteriorPhase b u (f w)) H :=
      (N25_6.continuousOn_exteriorPhase hf).comp hfd.continuousOn hfm
    have h2 : ContinuousOn (fun w => (exteriorPhase b u (f w) - 2 * δ w + θ w)
        - exteriorPhase b u (f w) + δ w - π) H :=
      ((hflift.1.sub h1).add hδc).sub continuousOn_const
    refine h2.congr fun w _ => ?_
    simp only [hβ]
    ring
  have hBd : ∀ z ∈ H, B (z, z) = β z := by
    have h2 : ∀ z ∈ H, ArgOf (B (z, z)) (deriv q z) := by
      intro z hz
      have h3 := hBa (z, z) (hdiagm hz)
      rwa [N4_2.dd, if_pos rfl] at h3
    exact N5_3LiftBase.arg_lifts_eqOn convex_H.isPreconnected
      (hBc.comp (continuous_id.prodMk continuous_id).continuousOn hdiagm) hβc h2 hβa I_mem_H hBI
  have hβl : Tendsto β (𝓝[H] (0 : ℂ)) (𝓝 (-(π / 2))) := by
    have h1 := (hδl.const_sub (-π)).add hθl
    rw [show -π - -(b.U u) + (-(b.U u) + π / 2) = -(π / 2) + (2 * b.U u - 2 * b.U u) by ring,
      sub_self, add_zero] at h1
    exact h1
  have hnear : ∀ᶠ z in 𝓝[H] (0 : ℂ), β z ∈ Ioo (-π) 0 := by
    refine hβl (Ioo_mem_nhds ?_ ?_)
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  obtain ⟨ρ1, hρ1, hρ1'⟩ : ∃ ρ > 0, ∀ z ∈ H, ‖z‖ < ρ → β z ∈ Ioo (-π) 0 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    exact ⟨ρ, hρ, fun z hz hzn => h ⟨mem_ball_zero_iff.2 hzn, hz⟩⟩
  have hBsmall : ∀ ζ ∈ H, ‖ζ‖ < ρ1 → B (0, ζ) = (q ζ).arg - ζ.arg := by
    intro ζ hζ hζn
    set S : Set ℂ := H ∩ ball 0 ρ1 with hS
    have hSc : Convex ℝ S := convex_H.inter (convex_ball _ _)
    have hSo : IsOpen S := isOpen_H'.inter isOpen_ball
    have hζS : ζ ∈ S := ⟨hζ, mem_ball_zero_iff.2 hζn⟩
    have hqimz : ∀ z ∈ S, (deriv q z).im < 0 := by
      intro z hz
      have h1 := im_of_argOf (hβa z hz.1)
      have h2 := hρ1' z hz.1 (mem_ball_zero_iff.1 hz.2)
      rw [h1]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.2 (hq'0 z hz.1))
        (Real.sin_neg_of_neg_of_neg_pi_lt h2.2 h2.1)
    have hddim : ∀ z ∈ S, ∀ w ∈ S, (N4_2.dd q z w).im < 0 := by
      intro z hz w hw
      by_cases h : z = w
      · subst h
        rw [N4_2.dd, if_pos rfl]
        exact hqimz z hz
      have hwz : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      set γ : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z) with hγ
      have hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
        intro t ht
        have := hSc.add_smul_sub_mem hz hw ht
        simpa [hγ, Complex.real_smul] using this
      have hD : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (q (γ t) / (w - z)).im) (deriv q (γ t)).im t := by
        intro t ht
        have h1 : HasDerivAt γ (w - z) t := by
          show HasDerivAt (fun t : ℝ => z + (t : ℂ) * (w - z)) (w - z) t
          have h2 := ((hasDerivAt_id t).ofReal_comp.mul_const (w - z)).const_add z
          simpa using h2
        have h3 : HasDerivAt q (deriv q (γ t)) (γ t) :=
          (hqd.differentiableAt (isOpen_H'.mem_nhds (hγS t ht).1)).hasDerivAt
        have h4 := (h3.comp t h1).div_const (w - z)
        rw [mul_div_cancel_right₀ _ hwz] at h4
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h4
      obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
        (fun t : ℝ => (q (γ t) / (w - z)).im) (fun t => (deriv q (γ t)).im) one_pos
        (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
        (fun t ht => hD t (Ioo_subset_Icc_self ht))
      have h6 := hqimz _ (hγS c (Ioo_subset_Icc_self hc))
      rw [hc'] at h6
      have h7 : (N4_2.dd q z w).im
          = (q (γ 1) / (w - z)).im - (q (γ 0) / (w - z)).im := by
        have e1 : γ 1 = w := by simp [hγ]
        have e0 : γ 0 = z := by simp [hγ]
        rw [e0, e1, N4_2.dd, if_neg h, ← Complex.sub_im, ← sub_div, ← neg_div_neg_eq,
          neg_sub, neg_sub]
      rw [h7]
      simpa using h6
    have hsubS : S ×ˢ S ⊆ (insert (0 : ℂ) H) ×ˢ H := prod_mono
      (fun z hz => Or.inr hz.1) (fun z hz => hz.1)
    have hsin : ∀ p ∈ S ×ˢ S, Real.sin (B p) < 0 := by
      intro p hp
      have h1 := im_of_argOf (hBa p (hsubS hp))
      have h2 := hddim p.1 hp.1 p.2 hp.2
      rw [h1] at h2
      by_contra h3
      exact absurd h2 (not_lt.2 (mul_nonneg (norm_nonneg _) (not_lt.1 h3)))
    have hrange : ∀ p ∈ S ×ˢ S, B p ∈ Ioo (-π) 0 := by
      intro p hp
      have hpre : IsPreconnected (B '' (S ×ˢ S)) :=
        (hSc.prod hSc).isPreconnected.image B (hBc.mono hsubS)
      have hbase : B (ζ, ζ) ∈ Ioo (-π) 0 := by
        rw [hBd ζ hζ]
        exact hρ1' ζ hζ hζn
      have hb : B (ζ, ζ) ∈ B '' (S ×ˢ S) := ⟨(ζ, ζ), ⟨hζS, hζS⟩, rfl⟩
      have hpm : B p ∈ B '' (S ×ˢ S) := ⟨p, hp, rfl⟩
      have h0 : (0 : ℝ) ∉ B '' (S ×ˢ S) := by
        rintro ⟨p', hp', h⟩
        have := hsin p' hp'
        rw [h, Real.sin_zero] at this
        exact lt_irrefl _ this
      have hm : (-π : ℝ) ∉ B '' (S ×ˢ S) := by
        rintro ⟨p', hp', h⟩
        have := hsin p' hp'
        rw [h, Real.sin_neg, Real.sin_pi, neg_zero] at this
        exact lt_irrefl _ this
      constructor
      · by_contra h
        exact hm (hpre.Icc_subset hpm hb ⟨not_lt.1 h, hbase.1.le⟩)
      · by_contra h
        exact h0 (hpre.Icc_subset hb hpm ⟨hbase.2.le, not_lt.1 h⟩)
    have hcl : B (0, ζ) ∈ Icc (-π) 0 := by
      have hsm : ∀ s ∈ Ioc (0 : ℝ) 1, (s : ℂ) * ζ ∈ S := by
        intro s hs
        refine ⟨mul_mem_H hs.1 hζ, mem_ball_zero_iff.2 ?_⟩
        rw [norm_mul, Complex.norm_of_nonneg hs.1.le]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hζn
      have hpath : ContinuousOn (fun s : ℝ => B ((s : ℂ) * ζ, ζ)) (Icc 0 1) :=
        hBc.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk
          continuous_const).continuousOn fun s hs => ⟨mul_mem_insert hs.1 hζ, hζ⟩
      have h0I : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
        rw [closure_Ioc zero_ne_one]
        exact ⟨le_rfl, zero_le_one⟩
      have h1 : MapsTo (fun s : ℝ => B ((s : ℂ) * ζ, ζ)) (Ioc 0 1) (Icc (-π) 0) :=
        fun s hs => Ioo_subset_Icc_self (hrange _ ⟨hsm s hs, hζS⟩)
      have h2 := ((hpath 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self).mem_closure h0I h1
      rw [isClosed_Icc.closure_eq] at h2
      simpa using h2
    have h1 : ArgOf (B (0, ζ)) (q ζ / ζ) := by
      have h2 := hBa (0, ζ) ⟨mem_insert _ _, hζ⟩
      have h3 : (0 : ℂ) ≠ ζ := by
        intro h
        have h4 : (0 : ℝ) < ζ.im := hζ
        rw [← h] at h4
        simp at h4
      rwa [N4_2.dd, if_neg h3, hq0, zero_sub, zero_sub, neg_div_neg_eq] at h2
    have hζ0 : ζ ≠ 0 := by
      intro h
      have h4 : (0 : ℝ) < ζ.im := hζ
      rw [h] at h4
      simp at h4
    have hqre : 0 < (q ζ).re := hqm hζ
    have hq0' : q ζ ≠ 0 := fun h => by
      rw [h] at hqre
      simp at hqre
    have h5 : ArgOf ((q ζ).arg - ζ.arg) (q ζ / ζ) := by
      refine argOf_of_pos (r := ‖q ζ‖ / ‖ζ‖)
        (div_pos (norm_pos_iff.2 hq0') (norm_pos_iff.2 hζ0)) ?_
      have h6 : q ζ / ζ = (‖q ζ‖ * cis (q ζ).arg) / (‖ζ‖ * cis ζ.arg) := by
        congr 1
        · exact (Complex.norm_mul_exp_arg_mul_I _).symm
        · exact (Complex.norm_mul_exp_arg_mul_I _).symm
      rw [h6]
      unfold cis
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      push_cast
      field_simp
    obtain ⟨n, hn⟩ := argOf_turns h1 h5
    have ha1 : |(q ζ).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hqre)
    have ha2 : 0 ≤ ζ.arg := Complex.arg_nonneg_iff.2 (le_of_lt hζ)
    have ha3 : ζ.arg ≤ π := Complex.arg_le_pi _
    have hπ := Real.pi_pos
    have hn0 : n = 0 := by
      have h6 := abs_lt.1 ha1
      have h7 : -(2 * π) < (n : ℝ) * (2 * π) := by
        rw [← hn]; linarith [hcl.1, h6.2]
      have h8 : (n : ℝ) * (2 * π) < 2 * π := by
        rw [← hn]; linarith [hcl.2, h6.1]
      have h9 : (-1 : ℝ) < n := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
      have h10 : (n : ℝ) < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
      have h11 : (-1 : ℤ) < n := by exact_mod_cast h9
      have h12 : n < 1 := by exact_mod_cast h10
      omega
    rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  -- smallness at the tip
  have hψq0 : ψ (q 0) = v u := by rw [hq0, hψ0, hvu]
  obtain ⟨ρ2, hρ2, hρ2'⟩ : ∃ ρ > 0, ∀ z ∈ insert (0 : ℂ) H, ‖z‖ < ρ → ‖ψ (q z) - v u‖ < 1 := by
    have h1 := hψqc 0 (mem_insert _ _)
    obtain ⟨ρ, hρ, h⟩ := Metric.continuousWithinAt_iff.1 h1 1 one_pos
    refine ⟨ρ, hρ, fun z hz hzn => ?_⟩
    have h2 := h hz (by rwa [dist_zero_right])
    rwa [dist_eq_norm, hψq0] at h2
  -- the chart path is the logarithm of the ray
  have hIocJ : Ioc u r ⊆ J := fun t ht => hJd r hrJ ht.2
  have hζ : ∀ t ∈ Ioc u r, p t - p u ∈ H := hpH
  have hqζc : ContinuousOn (fun t => ψ (q (p t - p u))) (Ioc u r) :=
    hψqc.comp ((hpc.mono Ioc_subset_Icc_self).sub continuousOn_const)
      fun t ht => Or.inr (hζ t ht)
  have hvψ : ∀ t ∈ Ioc u r, v t = ψ (q (p t - p u)) := by
    set Δ : ℝ → ℂ := fun t => v t - ψ (q (p t - p u)) with hΔ
    have hΔc : ContinuousOn Δ (Ioc u r) := (hvc.mono hIocJ).sub hqζc
    have hΔn : ∀ t ∈ Ioc u r, ∃ n : ℤ, Δ t = n * (2 * π * I) := by
      intro t ht
      have h1 : Complex.exp (v t) = Complex.exp (ψ (q (p t - p u))) := by
        rw [← hpv t ht]
        exact (hFf _ (hζ t ht)).symm
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, by rw [hΔ]; simp only; rw [hn]; ring⟩
    have hΔim : ∀ t ∈ Ioc u r, ∃ n : ℤ, (Δ t).im = n * (2 * π) := by
      intro t ht
      obtain ⟨n, hn⟩ := hΔn t ht
      exact ⟨n, by rw [hn]; simp⟩
    have hΔre : ∀ t ∈ Ioc u r, (Δ t).re = 0 := by
      intro t ht
      obtain ⟨n, hn⟩ := hΔn t ht
      rw [hn]
      simp
    have hlim : Tendsto Δ (𝓝[>] u) (𝓝 0) := by
      have h1 : Tendsto v (𝓝[>] u) (𝓝 (v u)) := by
        have h2 : ContinuousAt v u := by
          refine hvc.continuousAt ?_
          have h3 : Iio r ⊆ J := Iio_subset_Iic_self.trans (hJd r hrJ)
          exact mem_of_superset (Iio_mem_nhds hur) h3
        exact h2.tendsto.mono_left nhdsWithin_le_nhds
      have h4 : Tendsto (fun t => ψ (q (p t - p u))) (𝓝[>] u) (𝓝 (v u)) := by
        have h5 : Tendsto (fun t => p t - p u) (𝓝[>] u) (𝓝[insert (0 : ℂ) H] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hpu, ?_⟩
          filter_upwards [Ioc_mem_nhdsGT hur] with t ht
          exact Or.inr (hζ t ht)
        have h6 := hψqc 0 (mem_insert _ _)
        have h7 := h6.tendsto.comp h5
        rw [hψq0] at h7
        exact h7
      simpa [hΔ] using h1.sub h4
    intro t ht
    obtain ⟨n, hn⟩ := hΔim t ht
    have hconst : ∀ s ∈ Ioc u r, (Δ s).im = (Δ t).im := fun s hs =>
      Q025.Items.const_of_turns (g := fun s => (Δ s).im) (convex_Ioc u r).isPreconnected
        (Complex.continuous_im.comp_continuousOn hΔc) hΔim hs ht
    have h1 : Tendsto (fun s => (Δ s).im) (𝓝[>] u) (𝓝 0) := by
      have h2 := (Complex.continuous_im.tendsto 0).comp hlim
      simpa [Function.comp_def] using h2
    have h2 : Tendsto (fun s => (Δ s).im) (𝓝[>] u) (𝓝 (Δ t).im) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT hur] with s hs
      exact (hconst s hs).symm
    have h3 : (Δ t).im = 0 := tendsto_nhds_unique h2 h1
    have h4 : Δ t = 0 := Complex.ext (by rw [hΔre t ht, Complex.zero_re]) (by rw [h3, Complex.zero_im])
    exact sub_eq_zero.1 h4
  refine ⟨T, hTc, ?_, hTd, ?_⟩
  · intro z hz w hw hzw
    have h1 := hTa (z, w) ⟨Or.inr hz, hw⟩
    rwa [N4_2.dd, if_neg hzw, hFf z hz, hFf w hw, ← neg_div_neg_eq, neg_sub, neg_sub] at h1
  have hsmall : ∀ᶠ t in 𝓝[>] u, ‖p t - p u‖ < min ρ1 ρ2 := by
    have h1 := hpu.norm
    rw [norm_zero] at h1
    exact h1.eventually (gt_mem_nhds (lt_min hρ1 hρ2))
  filter_upwards [hsmall, Ioc_mem_nhdsGT hur] with t htn ht
  set ζ : ℂ := p t - p u with hζdef
  have hζH : ζ ∈ H := hζ t ht
  have htJ : t ∈ J := hIocJ ht
  have hvt : v t = ψ (q ζ) := hvψ t ht
  have hqζ : (0 : ℝ) < (q ζ).re := hqm hζH
  have hqζm : q ζ ∈ rightHP := hqm hζH
  -- the ray angle from the launch, carried to the exterior angle
  have hcarry : aL u t = (q ζ).arg + A (0, q ζ) := by
    have hlt : ∀ s ≤ u, ((s, t) : ℝ × ℝ) ∈ secantDomain J := fun s hs =>
      ⟨hIicJ hs, htJ, lt_of_le_of_lt hs ht.1⟩
    refine ExteriorCarry (v := v) (s := u) (ψ := ψ) (R := R) (hvc.mono hIicJ) hvlim hψc
      ?_ (by rw [hψ0, hvu]) hR (fun s hs => (hM s hs).trans hMR) (A := A) ⟨hAc, hAa⟩ hA0
      (w := q ζ) hqζ (a := fun s => aL s t)
      (haL.1.comp (continuous_id.prodMk continuous_const).continuousOn hlt) ?_ ?_
    · intro s hs w hw h
      have h1 : Complex.exp (ψ w) = b.η s := by rw [h, hexp s hs]
      rw [(hin w hw).1] at h1
      have h2 : pt (diskLogPt b u w) ∈ unboundedComp (b.trace u) := (hin w hw).2.1
      rw [h1] at h2
      exact unboundedComp_subset _ h2 ⟨_, mem_insert_of_mem _ ⟨s, hs, rfl⟩, rfl⟩
    · intro s hs
      rw [← hvt]
      exact haL.2 (s, t) (hlt s hs)
    · filter_upwards [haLn t htJ] with s hs
      rw [← hvt]
      exact hs
  -- the sum of the angles is a multiple of a turn along the segment to the tip
  set G : ℝ → ℝ := fun s => A (q ((s : ℂ) * ζ), q ζ) + B ((s : ℂ) * ζ, ζ)
    + expTurn (ψ (q ((s : ℂ) * ζ))) (ψ (q ζ)) - T ((s : ℂ) * ζ, ζ) with hG
  have hsm : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * ζ ∈ insert (0 : ℂ) H ∧ ‖(s : ℂ) * ζ‖ < min ρ1 ρ2 := by
    intro s hs
    refine ⟨mul_mem_insert hs.1 hζH, ?_⟩
    rw [norm_mul, Complex.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) htn
  have hsmul : Continuous fun s : ℝ => (s : ℂ) * ζ := Complex.continuous_ofReal.mul continuous_const
  have hqs : MapsTo (fun s : ℝ => q ((s : ℂ) * ζ)) (Icc 0 1) (insert (0 : ℂ) rightHP) :=
    fun s hs => hqm' (hsm s hs).1
  have hqsc : ContinuousOn (fun s : ℝ => q ((s : ℂ) * ζ)) (Icc 0 1) :=
    hqc.comp hsmul.continuousOn fun s hs => (hsm s hs).1
  have hψsc : ContinuousOn (fun s : ℝ => ψ (q ((s : ℂ) * ζ))) (Icc 0 1) :=
    hψqc.comp hsmul.continuousOn fun s hs => (hsm s hs).1
  have hΔsmall : ∀ s ∈ Icc (0 : ℝ) 1, |(ψ (q ζ) - ψ (q ((s : ℂ) * ζ))).im| < π := by
    intro s hs
    have h1 := hρ2' _ (hsm s hs).1 ((hsm s hs).2.trans_le (min_le_right _ _))
    have h2 := hρ2' ζ (Or.inr hζH) (htn.trans_le (min_le_right _ _))
    have h3 : ‖ψ (q ζ) - ψ (q ((s : ℂ) * ζ))‖ < 2 := by
      have h4 := norm_sub_le (ψ (q ζ) - v u) (ψ (q ((s : ℂ) * ζ)) - v u)
      rw [sub_sub_sub_cancel_right] at h4
      linarith
    exact lt_of_le_of_lt (Complex.abs_im_le_norm _) (h3.trans (by linarith [Real.pi_gt_three]))
  have hGc : ContinuousOn G (Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => A (q ((s : ℂ) * ζ), q ζ)) (Icc 0 1) :=
      hAc.comp (hqsc.prodMk continuousOn_const) fun s hs => ⟨hqs hs, hqζm⟩
    have h2 : ContinuousOn (fun s : ℝ => B ((s : ℂ) * ζ, ζ)) (Icc 0 1) :=
      hBc.comp (hsmul.prodMk continuous_const).continuousOn fun s hs => ⟨(hsm s hs).1, hζH⟩
    have h3 : ContinuousOn (fun s : ℝ => expTurn (ψ (q ((s : ℂ) * ζ))) (ψ (q ζ))) (Icc 0 1) := by
      intro s hs
      exact Q025.tendsto_expTurn (hψsc s hs) tendsto_const_nhds (hΔsmall s hs)
    have h4 : ContinuousOn (fun s : ℝ => T ((s : ℂ) * ζ, ζ)) (Icc 0 1) :=
      hTc.comp (hsmul.prodMk continuous_const).continuousOn fun s hs => ⟨(hsm s hs).1, hζH⟩
    exact ((h1.add h2).add h3).sub h4
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * ζ ≠ ζ → q ((s : ℂ) * ζ) ≠ q ζ := by
    intro s hs h h1
    rcases (hsm s hs).1 with h2 | h2
    · rw [h2, hq0] at h1
      rw [← h1] at hqζ
      simp at hqζ
    · exact h (hqi h2 hζH h1)
  have hGn : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, G s = n * (2 * π) := by
    intro s hs
    set z : ℂ := (s : ℂ) * ζ with hz
    have hzm : z ∈ insert (0 : ℂ) H := (hsm s hs).1
    have hA := hAa (q z) (hqm' hzm) (q ζ) hqζm
    have hB := hBa (z, ζ) ⟨hzm, hζH⟩
    have hTa' := hTa (z, ζ) ⟨hzm, hζH⟩
    have hE : ArgOf (expTurn (ψ (q z)) (ψ (q ζ)))
        (Complex.exp (ψ (q z)) * Q025.expQuot (ψ (q ζ) - ψ (q z))) := by
      have h1 : Q025.expQuot (ψ (q ζ) - ψ (q z)) ≠ 0 :=
        Complex.slitPlane_ne_zero (Q025.expQuot_mem_slitPlane (hΔsmall s hs))
      have h2 : ArgOf (Q025.expQuot (ψ (q ζ) - ψ (q z))).arg
          (Q025.expQuot (ψ (q ζ) - ψ (q z))) :=
        argOf_of_pos (norm_pos_iff.2 h1) (Complex.norm_mul_exp_arg_mul_I _).symm
      have h3 := N4_5X.argOf_mul (N4_5X.argOf_exp (ψ (q z))) h2
      rwa [← Q025.expTurn_eq] at h3
    have hall := N4_5X.argOf_mul (N4_5X.argOf_mul hA hB) hE
    have heq : N4_2.dd ψ (q z) (q ζ) * N4_2.dd q z ζ
        * (Complex.exp (ψ (q z)) * Q025.expQuot (ψ (q ζ) - ψ (q z))) = N4_2.dd F z ζ := by
      by_cases h : z = ζ
      · rw [h, sub_self, Q025.expQuot_zero, mul_one]
        simp only [N4_2.dd, if_true]
        have h1 : HasDerivAt ψ (deriv ψ (q ζ)) (q ζ) :=
          (hψd.differentiableAt (hopen.mem_nhds hqζm)).hasDerivAt
        have h2 : HasDerivAt q (deriv q ζ) ζ :=
          (hqd.differentiableAt (isOpen_H'.mem_nhds hζH)).hasDerivAt
        have h3 : HasDerivAt F
            (Complex.exp (ψ (q ζ)) * (deriv ψ (q ζ) * deriv q ζ)) ζ := (h1.comp ζ h2).cexp
        rw [h3.deriv]
        ring
      · have hq : q z ≠ q ζ := hne s hs h
        have e1 := Q025.expQuot_mul (ψ (q ζ) - ψ (q z))
        rw [Complex.exp_sub] at e1
        have e2 : Complex.exp (ψ (q z)) * ((ψ (q ζ) - ψ (q z))
            * Q025.expQuot (ψ (q ζ) - ψ (q z))) = F ζ - F z := by
          rw [e1]
          show _ = Complex.exp (ψ (q ζ)) - Complex.exp (ψ (q z))
          rw [mul_sub, mul_one, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
        have hq' : q ζ - q z ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
        have hz' : ζ - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
        have r1 : N4_2.dd ψ (q z) (q ζ) = (ψ (q ζ) - ψ (q z)) / (q ζ - q z) := by
          rw [N4_2.dd, if_neg hq, ← neg_div_neg_eq, neg_sub, neg_sub]
        have r2 : N4_2.dd q z ζ = (q ζ - q z) / (ζ - z) := by
          rw [N4_2.dd, if_neg h, ← neg_div_neg_eq, neg_sub, neg_sub]
        have r3 : N4_2.dd F z ζ = (F ζ - F z) / (ζ - z) := by
          rw [N4_2.dd, if_neg h, ← neg_div_neg_eq, neg_sub, neg_sub]
        rw [r1, r2, r3, ← e2]
        field_simp
    rw [heq] at hall
    exact argOf_turns hall hTa'
  have h01 : G 0 = G 1 :=
    Q025.Items.const_of_turns (g := G) (convex_Icc (0 : ℝ) 1).isPreconnected hGc hGn
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hG0 : G 0 = A (0, q ζ) + B (0, ζ) + expTurn (v u) (v t) - T (0, ζ) := by
    simp only [hG, Complex.ofReal_zero, zero_mul]
    rw [hψq0, hq0, ← hvt]
  have hG1 : G 1 = fullTurn * j := by
    simp only [hG, Complex.ofReal_one, one_mul]
    rw [hAd _ hqζm, hBd _ hζH, hTd _ hζH, hg _ hζH]
    have h1 : expTurn (ψ (q ζ)) (ψ (q ζ)) = (ψ (q ζ)).im := by
      simp [expTurn]
    have h2 : (ψ (q ζ)).im = -(δ ζ) + (qLog b u (f ζ)).im := by
      rw [hform (q ζ) hqζm, hqf ζ hζH]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        hqim ζ hζH]
      ring
    have h3 : alpha b u (q ζ) = (qLog b u (f ζ)).im - (lLog b u (f ζ)).im := by
      unfold alpha
      rw [hqf ζ hζH, Complex.sub_im]
    have h4 : exteriorPhase b u (f ζ) = 2 * (qLog b u (f ζ)).im - (lLog b u (f ζ)).im - π := rfl
    rw [h1, h2, h3, hβ, h4]
    simp only
    ring
  have h5 : G 0 = fullTurn * j := h01.trans hG1
  rw [hG0, hBsmall ζ hζH (htn.trans_le (min_le_left _ _))] at h5
  rw [hcarry]
  linarith

end TrackTurns

open TrackTurns N27_1.StopAgree

variable {k : ℝ}

set_option maxHeartbeats 600000 in
/-- Along an arm track read in a chart with flank data at the launch, the chart turns and the turns
of the passage agree up to the fixed number `j` of full turns. -/
theorem trackTurns (hk : flowing k) (U : Window) (z : ℂ) (y : Ray)
    (hreg : Transfer.regular U z y) (θ : ℝ) (n : ℕ) {u r : ℝ}
    (hu : u ≤ Ray.endTime (around U z) y n) (W : Window) (hW : W ≤ hWin)
    (m : ℂ → ℂ) (arg : ℂ → ℝ) (turn : ℂ → ℂ → ℝ)
    (hm : DifferentiableOn ℂ m H) (hi : InjOn m H) (ha : Lift H m arg) (ht : PairLift H m turn)
    (hd : ∀ w ∈ H, Tendsto (turn w) (𝓝[≠] w) (𝓝 (arg w)))
    {x : ℝ} {p : ℝ → ℂ} (hp : PreTrack H m x (Passage.ray U z y k θ) u r p)
    (hpW : MapsTo p (Ioc u r) (points W)) {j : ℤ} {ρ : ℝ}
    (hfl : LaunchFlank (y n) u k (fun w => m ((x : ℂ) + w) - z) (fun w => arg ((x : ℂ) + w))
      j ρ) :
    Track k x (θ - fullTurn * j) ⟨W, m, turn, arg⟩ (Passage.ray U z y k θ) u r p := by
  obtain ⟨hur, hpc, hpi, hpu, hpI, hpH, hpf, L, hL, hLu⟩ := hp
  obtain ⟨-, -, hfd, hfi, hfm, -, o, -, -, -, hf, hJlim, δ, θ', hδc, hδa, hδlim, hθlim, hflift,
    hg, -⟩ := hfl
  set A := around U z with hAdef
  set v := Ray.logPath A y with hvdef
  set J : Set ℝ := {t | Ray.live A y t} with hJdef
  obtain ⟨hex, hcons, -, hatip, hlog⟩ := hreg
  obtain ⟨hJo, hJne, hJd, hvc, hvi, hvlim, hvexp⟩ := hlog
  set V := exhauster A with hVdef
  have hV : ∀ i, points (V i) ⊆ points (V (i + 1)) := fun i =>
    subset_closure.trans (hex.1 i).2.2
  have hmono : Monotone (Ray.endTime A y) :=
    monotone_nat_of_le_succ (fun i => N27_1.exitTime_mono_of_consistent hcons hV i)
  have huJ : u ∈ J := ⟨n, hu⟩
  have hvtip : ∀ t ≤ u, v t = (y n).tipLog t := by
    intro t htu
    exact N27_1.RayLog.logPath_eq hmono
      (fun i r' hr' => N27_1.RayLog.stepU_of_consistent hcons i hr')
      (fun i r' hr' => N27_1.Q025.Half.eta_of_consistent hcons hV (Nat.le_succ i) hr')
      (htu.trans hu)
  have hclock : ∀ t ≤ u, Ray.atClock A y t = (y n).absolute t := by
    intro t htu
    have hne : {i | t ≤ Ray.endTime A y i}.Nonempty := ⟨n, htu.trans hu⟩
    have h1 : sInf {i | t ≤ Ray.endTime A y i} ≤ n := Nat.sInf_le (htu.trans hu)
    have h2 : t ≤ Ray.endTime A y (sInf {i | t ≤ Ray.endTime A y i}) := Nat.sInf_mem hne
    exact (N27_1.Q025.Half.absolute_of_consistent hcons hV h1 h2).symm
  have hexp : ∀ t ≤ u, Complex.exp (v t) = (y n).η t := by
    intro t htu
    rw [hvexp t (hJd u huJ htu), hclock t htu]
    show (y n).η (min t t) = (y n).η t
    rw [min_self]
  have htip : (y n).inv u (cpt ((y n).w u)) = pt ((y n).η u) := by
    have h := hatip u huJ
    rw [hclock u le_rfl] at h
    have h2 := h.2
    rw [inv_absolute (e := y n) le_rfl, w_absolute (e := y n) le_rfl] at h2
    rw [h2]
    show pt ((y n).η (min u u)) = pt ((y n).η u)
    rw [min_self]
  have hrec : reciprocalDisk ((y n).trace u) u ((y n).inv u) := hf
  have hIcc : Icc u r ⊆ J := hpI
  have hrJ : r ∈ J := hIcc (right_mem_Icc.2 hur.le)
  clear_value v
  rw [← hvdef] at hvc hvi hvlim
  have hapos : ∀ t, (Passage.ray U z y k θ).pos t = Complex.exp (v t) + z := by
    intro t
    rw [hvdef]
    show Complex.exp (deck 0 (Ray.logPath A y t)) + z = _
    simp [deck]
  have haarg : ∀ s t, (Passage.ray U z y k θ).arg s t
      = logSecants J v s t + expTurn (v s) (v t) := by
    intro s t
    have h0 : deck (0 : ℤ) = id := by
      funext w
      simp [deck]
    rw [hvdef]
    show logSecants J (deck 0 ∘ Ray.logPath A y) s t
      + expTurn (deck 0 (Ray.logPath A y s)) (deck 0 (Ray.logPath A y t)) = _
    rw [h0]
    rfl
  have haoff : (Passage.ray U z y k θ).offset = -θ * chi k := by
    show -θ * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = -θ * chi k
    simp [Seed.σ, Seed.flow]
  obtain ⟨haL, haLn⟩ :=
    N27_1.LiveSecants.logSecants_spec_of hJo hJne hJd hvc hvi hvlim
  have hpxH : ∀ t ∈ Ioc u r, p t - p u ∈ H := by
    intro t htm
    show 0 < (p t - p u).im
    have h1 : 0 < (p t).im := hpH htm
    simpa [hpu] using h1
  have hpxlim : Tendsto (fun t => p t - p u) (𝓝[>] u) (𝓝 0) := by
    have h1 : Tendsto p (𝓝[>] u) (𝓝 (p u)) :=
      (hpc u ⟨le_rfl, hur.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hur))
    simpa using h1.sub_const (p u)
  have hpv : ∀ t ∈ Ioc u r, m ((x : ℂ) + (p t - p u)) - z = Complex.exp (v t) := by
    intro t htm
    rw [hpu, add_sub_cancel, hpf t htm, hapos, add_sub_cancel_right]
  obtain ⟨T, hTc, hTa, hTd, hev⟩ := launch_turns (b := y n) (u := u) (a0 := o.a.w) (v := v)
    (J := J) (aL := logSecants J v) (f := fun w => m ((x : ℂ) + w) - z)
    (g := fun w => arg ((x : ℂ) + w)) (j := j) (δ := δ) (θ := θ') (p := p) (r := r)
    hrec htip (hvtip u le_rfl) hexp huJ hJd hvc hvlim haL haLn hfd hfi hfm hδc hδa hδlim hθlim
    hJlim hflift hg hur hpc hpxlim hpxH hrJ hpv
  -- uniform continuity of the logarithm along the track
  obtain ⟨η, hη, hηv⟩ : ∃ η > 0, ∀ s ∈ Icc u r, ∀ t ∈ Icc u r, dist s t < η →
      dist (v s) (v t) < 1 :=
    Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (hvc.mono hIcc)) 1 one_pos
  have hsmall : ∀ s ∈ Icc u r, ∀ t ∈ Icc u r, s ≤ t → t - s < η → |(v t - v s).im| < π := by
    intro s hs t htm hst hlt
    have h1 := hηv t htm s hs (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)])
    rw [dist_eq_norm] at h1
    exact lt_of_le_of_lt (Complex.abs_im_le_norm _) (h1.trans (by linarith [Real.pi_gt_three]))
  set D : ℝ × ℝ → ℝ := fun q => (logSecants J v q.1 q.2 + expTurn (v q.1) (v q.2))
    - L q.1 q.2 - turn (p q.1) (p q.2) with hD
  set S : Set (ℝ × ℝ) := {q | u < q.1 ∧ q.1 < q.2 ∧ q.2 ≤ r ∧ q.2 - q.1 < η} with hS
  have hmemI : ∀ q ∈ S, q.1 ∈ Ioc u r ∧ q.2 ∈ Ioc u r := by
    rintro q ⟨h1, h2, h3, -⟩
    exact ⟨⟨h1, h2.le.trans h3⟩, h1.trans h2, h3⟩
  have hpne : ∀ q ∈ S, p q.1 ≠ p q.2 := by
    intro q hq h
    have h1 := hpi (Ioc_subset_Icc_self (hmemI q hq).1) (Ioc_subset_Icc_self (hmemI q hq).2) h
    exact hq.2.1.ne h1
  have hSsec : S ⊆ secantDomain J := fun q hq =>
    ⟨hIcc (Ioc_subset_Icc_self (hmemI q hq).1), hIcc (Ioc_subset_Icc_self (hmemI q hq).2), hq.2.1⟩
  have hSsecI : S ⊆ secantDomain (Icc u r) := fun q hq =>
    ⟨Ioc_subset_Icc_self (hmemI q hq).1, Ioc_subset_Icc_self (hmemI q hq).2, hq.2.1⟩
  have hexpc : ∀ q : ℝ × ℝ, q.1 ∈ J → q.2 ∈ J → |(v q.2 - v q.1).im| < π → ∀ E : Set (ℝ × ℝ),
      E ⊆ J ×ˢ J → q ∈ E →
      ContinuousWithinAt (fun q : ℝ × ℝ => expTurn (v q.1) (v q.2)) E q := by
    intro q h1 h2 h3 E hE hq
    have c1 : ContinuousWithinAt (fun q : ℝ × ℝ => v q.1) E q :=
      ((hvc.continuousAt (hJo.mem_nhds h1)).comp (f := Prod.fst) (x := q)
        continuous_fst.continuousAt).continuousWithinAt
    have c2 : ContinuousWithinAt (fun q : ℝ × ℝ => v q.2) E q :=
      ((hvc.continuousAt (hJo.mem_nhds h2)).comp (f := Prod.snd) (x := q)
        continuous_snd.continuousAt).continuousWithinAt
    exact Q025.tendsto_expTurn c1 c2 h3
  have hturnc : ContinuousOn (fun q : ℝ × ℝ => turn (p q.1) (p q.2)) S := by
    refine ht.1.comp (f := fun q : ℝ × ℝ => (p q.1, p q.2)) ?_ ?_
    · exact (hpc.comp continuous_fst.continuousOn fun q hq =>
        Ioc_subset_Icc_self (hmemI q hq).1).prodMk (hpc.comp continuous_snd.continuousOn
        fun q hq => Ioc_subset_Icc_self (hmemI q hq).2)
    · intro q hq
      exact ⟨hpH (hmemI q hq).1, hpH (hmemI q hq).2, hpne q hq⟩
  have hDc : ContinuousOn D S := by
    have c1 : ContinuousOn (fun q : ℝ × ℝ => logSecants J v q.1 q.2) S := haL.1.mono hSsec
    have c2 : ContinuousOn (fun q : ℝ × ℝ => expTurn (v q.1) (v q.2)) S := by
      intro q hq
      refine hexpc q (hSsec hq).1 (hSsec hq).2.1 ?_ S (fun q' hq' => ⟨(hSsec hq').1,
        (hSsec hq').2.1⟩) hq
      exact hsmall _ (Ioc_subset_Icc_self (hmemI q hq).1) _ (Ioc_subset_Icc_self (hmemI q hq).2)
        hq.2.1.le hq.2.2.2
    have c3 : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) S := hL.1.mono hSsecI
    exact ((c1.add c2).sub c3).sub hturnc
  have hDn : ∀ q ∈ S, ∃ i : ℤ, D q = i * (2 * π) := by
    intro q hq
    have hm1 := (hmemI q hq).1
    have hm2 := (hmemI q hq).2
    have h1 : ArgOf (logSecants J v q.1 q.2 + expTurn (v q.1) (v q.2))
        (m (p q.2) - m (p q.1)) := by
      have e1 : m (p q.2) - m (p q.1) = Complex.exp (v q.2) - Complex.exp (v q.1) := by
        rw [hpf _ hm2, hpf _ hm1, hapos, hapos]
        ring
      have hvne : v q.2 - v q.1 ≠ 0 := by
        refine sub_ne_zero.2 fun h => ?_
        exact hq.2.1.ne' (hvi (hSsec hq).2.1 (hSsec hq).1 h)
      have h2 := haL.2 q (hSsec hq)
      have h3 : expTurn (v q.1) (v q.2)
          = (v q.1).im + (Q025.expQuot (v q.2 - v q.1)).arg := Q025.expTurn_eq _ _
      have h4 : Q025.expQuot (v q.2 - v q.1) ≠ 0 :=
        Complex.slitPlane_ne_zero (Q025.expQuot_mem_slitPlane
          (hsmall _ (Ioc_subset_Icc_self hm1) _ (Ioc_subset_Icc_self hm2) hq.2.1.le hq.2.2.2))
      have h5 : ArgOf (expTurn (v q.1) (v q.2))
          (Complex.exp (v q.1) * Q025.expQuot (v q.2 - v q.1)) := by
        rw [h3]
        exact N4_5X.argOf_mul (N4_5X.argOf_exp (v q.1))
          (argOf_of_pos (norm_pos_iff.2 h4) (Complex.norm_mul_exp_arg_mul_I _).symm)
      have h6 := N4_5X.argOf_mul h2 h5
      have e2 : (v q.2 - v q.1) * (Complex.exp (v q.1) * Q025.expQuot (v q.2 - v q.1))
          = Complex.exp (v q.2) - Complex.exp (v q.1) := by
        rw [mul_left_comm, Q025.expQuot_mul, mul_sub, mul_one, ← Complex.exp_add,
          add_sub_cancel]
      rw [e1, ← e2]
      exact h6
    have h2 : ArgOf (L q.1 q.2) (p q.2 - p q.1) := hL.2 q (hSsecI hq)
    have h3 := (ht.2 (p q.1) (hpH hm1) (p q.2) (hpH hm2) (hpne q hq)).1
    have h4 := N4_5X.argOf_mul h2 h3
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hpne q hq).symm)] at h4
    obtain ⟨i, hi'⟩ := argOf_turns h1 h4
    exact ⟨i, by simp only [hD]; rw [← hi']; ring⟩
  have hSc : Convex ℝ S := by
    intro a ha' b hb' s t hs ht' hst
    have e1 : (s • a + t • b).1 = s * a.1 + t * b.1 := by simp
    have e2 : (s • a + t • b).2 = s * a.2 + t * b.2 := by simp
    have key : ∀ X Y : ℝ, 0 < X → 0 < Y → 0 < s * X + t * Y := by
      intro X Y hX hY
      rcases hs.eq_or_lt with h | h
      · rw [← h] at hst ⊢
        rw [zero_add] at hst
        simpa [hst] using hY
      · exact add_pos_of_pos_of_nonneg (mul_pos h hX) (mul_nonneg ht' hY.le)
    have hcomb : ∀ c : ℝ, s * c + t * c = c := fun c => by rw [← add_mul, hst, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := key (a.1 - u) (b.1 - u) (sub_pos.2 ha'.1) (sub_pos.2 hb'.1)
      rw [mul_sub, mul_sub] at h
      rw [e1]
      linarith [hcomb u]
    · have h := key (a.2 - a.1) (b.2 - b.1) (sub_pos.2 ha'.2.1) (sub_pos.2 hb'.2.1)
      rw [mul_sub, mul_sub] at h
      rw [e1, e2]
      linarith
    · have h := add_le_add (mul_le_mul_of_nonneg_left ha'.2.2.1 hs)
        (mul_le_mul_of_nonneg_left hb'.2.2.1 ht')
      rw [e2]
      linarith [hcomb r]
    · have h := key (η - (a.2 - a.1)) (η - (b.2 - b.1)) (sub_pos.2 ha'.2.2.2)
        (sub_pos.2 hb'.2.2.2)
      rw [mul_sub, mul_sub, mul_sub, mul_sub] at h
      rw [e1, e2]
      linarith [hcomb η]
  have hconst : ∀ q ∈ S, ∀ q' ∈ S, D q = D q' := fun q hq q' hq' =>
    Q025.Items.const_of_turns (g := D) hSc.isPreconnected hDc hDn hq hq'
  -- the value of the constant
  obtain ⟨w0, hw0ev, hw0⟩ := (hev.and (Ioo_mem_nhdsGT
    (lt_min (lt_add_of_pos_right u hη) hur))).exists
  have hw0r : w0 ∈ Ioc u r := ⟨hw0.1, (hw0.2.trans_le (min_le_right _ _)).le⟩
  have hw0η : w0 < u + η := hw0.2.trans_le (min_le_left _ _)
  have hmem : ∀ s ∈ Ioo u w0, (s, w0) ∈ S := fun s hs =>
    ⟨hs.1, hs.2, hw0r.2, by linarith [hs.1]⟩
  have hsr : ∀ s ∈ Ioo u w0, s ∈ Ioc u r := fun s hs => ⟨hs.1, hs.2.le.trans hw0r.2⟩
  set ζ0 : ℂ := p w0 - p u with hζ0
  have hζ0H : ζ0 ∈ H := hpxH w0 hw0r
  set E : ℝ → ℝ := fun s => T (p s - p u, ζ0) - turn (p s) (p w0) with hE
  have hTs : ContinuousOn (fun s => T (p s - p u, ζ0)) (Ico u w0) := by
    refine hTc.comp (f := fun s => (p s - p u, ζ0)) ?_ ?_
    · exact ((hpc.mono fun s hs => ⟨hs.1, hs.2.le.trans hw0r.2⟩).sub
        continuousOn_const).prodMk continuousOn_const
    · intro s hs
      refine ⟨?_, hζ0H⟩
      rcases hs.1.lt_or_eq with h | h
      · exact Or.inr (hpxH s ⟨h, hs.2.le.trans hw0r.2⟩)
      · left
        show p s - p u = 0
        rw [← h, sub_self]
  have hEc : ContinuousOn E (Ioo u w0) := by
    refine (hTs.mono Ioo_subset_Ico_self).sub ?_
    refine hturnc.comp (f := fun s => (s, w0)) (s := Ioo u w0)
      (continuous_id.prodMk continuous_const).continuousOn hmem
  have hturnsym : ∀ s ∈ Ioo u w0, turn (p s) (p w0) = turn (p w0) (p s) := fun s hs =>
    (ht.2 (p s) (hpH (hsr s hs)) (p w0) (hpH hw0r) (hpne _ (hmem s hs))).2
  have hEn : ∀ s ∈ Ioo u w0, ∃ i : ℤ, E s = i * (2 * π) := by
    intro s hs
    have hne : p s - p u ≠ ζ0 := fun h => hpne _ (hmem s hs) (sub_left_injective h)
    have h1 := hTa _ (hpxH s (hsr s hs)) ζ0 hζ0H hne
    have h2 := (ht.2 (p s) (hpH (hsr s hs)) (p w0) (hpH hw0r) (hpne _ (hmem s hs))).1
    have e1 : ((fun w => m ((x : ℂ) + w) - z) ζ0 - (fun w => m ((x : ℂ) + w) - z) (p s - p u))
        / (ζ0 - (p s - p u)) = (m (p w0) - m (p s)) / (p w0 - p s) := by
      simp only [hζ0, hpu, add_sub_cancel, sub_sub_sub_cancel_right]
    rw [e1] at h1
    exact argOf_turns h1 h2
  have hE0 : ∀ s ∈ Ioo u w0, E s = 0 := by
    intro s hs
    have hbw : w0 ∈ Ioo u (u + η) := ⟨hw0.1, hw0η⟩
    have hlim : Tendsto E (𝓝[<] w0) (𝓝 0) := by
      have c1 : Tendsto (fun s => T (p s - p u, ζ0)) (𝓝[<] w0) (𝓝 (T (ζ0, ζ0))) := by
        have h1 : ContinuousAt p w0 := hpc.continuousAt
          (Icc_mem_nhds hw0.1 (by
            rcases hw0r.2.lt_or_eq with h | h
            · exact h
            · exfalso
              have := hw0.2.trans_le (min_le_right _ _)
              rw [h] at this
              exact lt_irrefl _ this))
        have h2 : Tendsto (fun s => (p s - p u, ζ0)) (𝓝[<] w0)
            (𝓝[(insert (0 : ℂ) H) ×ˢ H] (ζ0, ζ0)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((h1.tendsto.mono_left nhdsWithin_le_nhds).sub_const (p u)).prodMk_nhds
              tendsto_const_nhds
          · filter_upwards [Ioo_mem_nhdsLT hw0.1] with s hs
            exact ⟨Or.inr (hpxH s (hsr s hs)), hζ0H⟩
        exact (hTc (ζ0, ζ0) ⟨Or.inr hζ0H, hζ0H⟩).tendsto.comp h2
      have c2 : Tendsto (fun s => turn (p s) (p w0)) (𝓝[<] w0) (𝓝 (arg (p w0))) := by
        have h1 : ContinuousWithinAt p (Iio w0) w0 :=
          ((hpc w0 (Ioc_subset_Icc_self hw0r)).mono_of_mem_nhdsWithin
            (mem_of_superset (Ioo_mem_nhdsLT hw0.1) fun s hs =>
              Ioc_subset_Icc_self (hsr s hs)))
        have h2 : Tendsto p (𝓝[<] w0) (𝓝[≠] (p w0)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT hw0.1] with s hs
          exact hpne _ (hmem s hs)
        refine ((hd (p w0) (hpH hw0r)).comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hw0.1] with s hs
        exact (hturnsym s hs).symm
      have e1 : T (ζ0, ζ0) = arg (p w0) := by
        rw [hTd ζ0 hζ0H, hζ0, hpu, add_sub_cancel]
      have h := c1.sub c2
      rwa [e1, sub_self] at h
    have hconstE : ∀ s' ∈ Ioo u w0, E s' = E s := fun s' hs' =>
      Q025.Items.const_of_turns (g := E) (convex_Ioo u w0).isPreconnected hEc hEn hs' hs
    have h2 : Tendsto E (𝓝[<] w0) (𝓝 (E s)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hw0.1] with s' hs'
      exact (hconstE s' hs').symm
    exact tendsto_nhds_unique h2 hlim
  have hval : ∀ s ∈ Ioo u w0, D (s, w0) = fullTurn * j := by
    intro s0 hs0
    have huw : ((u, w0) : ℝ × ℝ) ∈ secantDomain J := ⟨huJ, hIcc (Ioc_subset_Icc_self hw0r), hw0.1⟩
    have huwI : ((u, w0) : ℝ × ℝ) ∈ secantDomain (Icc u r) :=
      ⟨⟨le_rfl, hur.le⟩, Ioc_subset_Icc_self hw0r, hw0.1⟩
    have hpair : ∀ E' : Set (ℝ × ℝ), (∀ᶠ s in 𝓝[>] u, (s, w0) ∈ E') →
        Tendsto (fun s : ℝ => ((s, w0) : ℝ × ℝ)) (𝓝[>] u) (𝓝[E'] (u, w0)) := by
      intro E' hE'
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hE'⟩
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have hev1 : ∀ᶠ s in 𝓝[>] u, s ∈ Ioo u w0 := Ioo_mem_nhdsGT hw0.1
    have c1 : Tendsto (fun s => logSecants J v s w0) (𝓝[>] u) (𝓝 (logSecants J v u w0)) :=
      (haL.1 (u, w0) huw).tendsto.comp (hpair _ (hev1.mono fun s hs => hSsec (hmem s hs)))
    have c2 : Tendsto (fun s => expTurn (v s) (v w0)) (𝓝[>] u) (𝓝 (expTurn (v u) (v w0))) := by
      have h1 := hexpc (u, w0) huJ (hIcc (Ioc_subset_Icc_self hw0r))
        (hsmall u ⟨le_rfl, hur.le⟩ w0 (Ioc_subset_Icc_self hw0r) hw0.1.le
          (show w0 - u < η by linarith)) (J ×ˢ J) subset_rfl ⟨huJ, hIcc (Ioc_subset_Icc_self hw0r)⟩
      have h2 : Tendsto (fun q : ℝ × ℝ => expTurn (v q.1) (v q.2)) (𝓝[J ×ˢ J] (u, w0))
          (𝓝 (expTurn (v u) (v w0))) := h1
      exact h2.comp (hpair _ (hev1.mono fun s hs =>
        ⟨(hSsec (hmem s hs)).1, (hSsec (hmem s hs)).2.1⟩))
    have c3 : Tendsto (fun s => L s w0) (𝓝[>] u) (𝓝 (L u w0)) :=
      (hL.1 (u, w0) huwI).tendsto.comp (hpair _ (hev1.mono fun s hs => hSsecI (hmem s hs)))
    have c4 : Tendsto (fun s => T (p s - p u, ζ0)) (𝓝[>] u) (𝓝 (T (0, ζ0))) := by
      have h1 := (hTs u ⟨le_rfl, hw0.1⟩).tendsto
      rw [sub_self] at h1
      exact h1.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hw0.1)
        Ioo_subset_Ico_self))
    have hlim : Tendsto (fun s => D (s, w0)) (𝓝[>] u)
        (𝓝 (logSecants J v u w0 + expTurn (v u) (v w0) - L u w0 - T (0, ζ0))) := by
      refine (((c1.add c2).sub c3).sub c4).congr' ?_
      filter_upwards [hev1] with s hs
      have h1 := hE0 s hs
      simp only [hE] at h1
      simp only [hD]
      linarith
    have hval' : logSecants J v u w0 + expTurn (v u) (v w0) - L u w0 - T (0, ζ0)
        = fullTurn * j := by
      rw [hLu w0 hw0r]
      exact hw0ev
    rw [hval'] at hlim
    have h2 : Tendsto (fun s => D (s, w0)) (𝓝[>] u) (𝓝 (D (s0, w0))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1] with s hs
      exact hconst _ (hmem s0 hs0) _ (hmem s hs)
    exact tendsto_nhds_unique h2 hlim
  have hall : ∀ q ∈ S, D q = fullTurn * j := by
    intro q hq
    obtain ⟨s, hs⟩ := exists_between hw0.1
    rw [hconst q hq _ (hmem s hs), hval s hs]
  refine ⟨hur, hpc, hpi, hpu, hpI, hpW, hpf, L, hL, hLu, ?_⟩
  intro i hi'
  refine ⟨Ioo u r ∩ ball i (η / 2),
    inter_mem (Ioo_mem_nhds hi'.1 hi'.2) (ball_mem_nhds i (half_pos hη)), ?_⟩
  intro a ha' b hb' hab
  have hdist : b - a < η := by
    have h1 := mem_ball.1 ha'.2
    have h2 := mem_ball.1 hb'.2
    rw [Real.dist_eq] at h1 h2
    have h3 := (abs_lt.1 h1).1
    have h4 := (abs_lt.1 h2).2
    linarith
  have hq : (a, b) ∈ S := ⟨ha'.1.1, hab, hb'.1.2.le, hdist⟩
  have h := hall _ hq
  simp only [hD] at h
  rw [haoff, haarg]
  have e : logSecants J v a b + expTurn (v a) (v b) = fullTurn * j + L a b + turn (p a) (p b) := by
    linarith
  rw [e]
  show _ = -(θ - fullTurn * j) * chi k + chi k * (L a b + turn (p a) (p b))
  ring

end IGBlueprint.Lib.N27_3
