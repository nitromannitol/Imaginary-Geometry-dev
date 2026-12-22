import IGBlueprint.Fields
import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N34_2_Rechart
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Complex.RiemannMap

/-! Disk charts of a measurably varying window, with measurable values, derivatives and
normalized logarithms. These are tools for cards 15 and 16 of node 34.2. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N34_2

open IGBlueprint SupercriticalConformalCovariance

/-- A normalized logarithm of a measurably varying nonvanishing function is measurable. -/
theorem measurable_normalized_log {Ω : Type*} [MeasurableSpace Ω] (q L : Ω → ℂ → ℂ)
    (v : Ω → ℂ) (hv : Measurable v) (hq : ∀ z ∈ D, Measurable fun x => q x z)
    (hL : ∀ x, ContinuousOn (L x) D) (h0 : ∀ x, L x 0 = v x)
    (he : ∀ x, ∀ z ∈ D, Complex.exp (L x z) = q x z) {z : ℂ} (hz : z ∈ D) :
    Measurable fun x => L x z := by
  have hmem : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → (a : ℂ) * z ∈ D := by
    intro a ha0 ha1
    have h1 : ‖(a : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
      exact mul_le_of_le_one_left (norm_nonneg z) ha1
    exact mem_ball_zero_iff.2 (h1.trans_lt (mem_ball_zero_iff.1 hz))
  let t : ℕ → ℕ → ℝ := fun N k => (k : ℝ) / ((N : ℝ) + 1)
  have ht : ∀ N k, k ≤ N + 1 → (t N k : ℂ) * z ∈ D := by
    intro N k hk
    refine hmem _ (by positivity) ((div_le_one (by positivity)).2 ?_)
    exact_mod_cast hk
  refine measurable_of_tendsto_metrizable
    (f := fun N x => v x + ∑ k ∈ Finset.range (N + 1),
      Complex.log (q x ((t N (k + 1) : ℂ) * z) / q x ((t N k : ℂ) * z)))
    (fun N => hv.add (Finset.measurable_sum _ fun k hk => ?_)) (tendsto_pi_nhds.2 fun x => ?_)
  · have hk' := Finset.mem_range.1 hk
    exact Complex.measurable_log.comp
      ((hq _ (ht N (k + 1) (by omega))).div (hq _ (ht N k (by omega))))
  have hc : ContinuousOn (fun a : ℝ => L x ((a : ℂ) * z)) (Icc 0 1) :=
    (hL x).comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun a ha => hmem a ha.1 ha.2
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) 1 one_pos
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)]
    with N hN
  have hstep : ∀ k ∈ Finset.range (N + 1),
      Complex.log (q x ((t N (k + 1) : ℂ) * z) / q x ((t N k : ℂ) * z)) =
        L x ((t N (k + 1) : ℂ) * z) - L x ((t N k : ℂ) * z) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have m1 : t N (k + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk')⟩
    have m0 : t N k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk'.le)⟩
    have hd : dist (t N (k + 1)) (t N k) < δ := by
      have e : t N (k + 1) - t N k = 1 / ((N : ℝ) + 1) := by
        simp only [t]; push_cast; ring
      rw [Real.dist_eq, e, abs_of_nonneg (by positivity)]
      exact hN
    have h1 := hu _ m1 _ m0 hd
    rw [dist_eq_norm] at h1
    have h2 := (Complex.abs_im_le_norm _).trans_lt h1
    have h3 := abs_lt.1 h2
    have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
    rw [← he x _ (ht N (k + 1) (by omega)), ← he x _ (ht N k (by omega)), ← Complex.exp_sub,
      Complex.log_exp (by linarith [h3.1]) (by linarith [h3.2])]
  have e0 : (t N 0 : ℂ) * z = 0 := by simp [t]
  have e1 : (t N (N + 1) : ℂ) * z = z := by
    have : t N (N + 1) = 1 := by
      simp only [t]; push_cast
      exact div_self (by positivity)
    rw [this]; simp
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_range_sub (fun k => L x ((t N k : ℂ) * z)), e0, e1, h0]
  ring

open Classical in
/-- Derivatives of a measurably varying holomorphic function at a measurably varying point of
an open set are measurable, extended by zero. -/
theorem measurable_deriv_at {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℂ → ℂ)
    (U : Ω → Set ℂ) (hU : ∀ x, IsOpen (U x)) (hd : ∀ x, DifferentiableOn ℂ (f x) (U x))
    (y : ℂ) (hy : MeasurableSet {x | y ∈ U x})
    (hf : ∀ n : ℕ, Measurable fun x => f x (y + 1 / ((n : ℂ) + 1)))
    (hf0 : Measurable fun x => f x y) :
    Measurable fun x => if y ∈ U x then deriv (f x) y else 0 := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) x => if y ∈ U x then
      (f x (y + 1 / ((n : ℂ) + 1)) - f x y) * ((n : ℂ) + 1) else 0)
    (fun n => Measurable.ite hy (((hf n).sub hf0).mul_const _) measurable_const)
    (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : y ∈ U x
  · simp only [if_pos hx]
    have hder := ((hd x).differentiableAt ((hU x).mem_nhds hx)).hasDerivAt
    have h1 : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => ?_⟩
      exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)
    refine (hder.tendsto_slope_zero.comp h1).congr fun n => ?_
    simp only [Function.comp_apply, one_div, inv_inv, smul_eq_mul]
    ring
  · simp only [if_neg hx]
    exact tendsto_const_nhds

/-- A window which is a normalized disk image: it holds zero, is connected, simply connected
and proper. -/
structure GoodWindow (U : Window) : Prop where
  zero : (0 : ℂ) ∈ points U
  conn : IsConnected (points U)
  simply : IsSimplyConnected (points U)
  proper : points U ≠ univ

/-- A conformal image of the disk through zero is a good window. -/
theorem goodWindow_of_chart {U : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f D (points U)) (h0 : f 0 = 0) : GoodWindow U := by
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have himg : f '' ball (0 : ℂ) 1 = points U := hf.2.image_eq
  have hc : ContinuousOn f D := hf.1.continuousOn
  refine ⟨h0 ▸ hf.2.mapsTo h0D, ?_, ?_, ?_⟩
  · rw [← himg]
    exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, h0D⟩).image f hc
  · have hinv : DifferentiableOn ℂ (Function.invFunOn f D) (points U) := by
      have h := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hf.1 hf.2.injOn
        (fun _ hx => hf.2.injOn.leftInvOn_invFunOn hx)
      rwa [himg] at h
    have hm : MapsTo (Function.invFunOn f D) (points U) D := hf.2.surjOn.mapsTo_invFunOn
    let e : points U ≃ₜ D :=
      { toFun := fun y => ⟨Function.invFunOn f D y, hm y.2⟩
        invFun := fun z => ⟨f z, hf.2.mapsTo z.2⟩
        left_inv := fun y => Subtype.ext (hf.2.invOn_invFunOn.2 y.2)
        right_inv := fun z => Subtype.ext (hf.2.injOn.leftInvOn_invFunOn z.2)
        continuous_toFun := Continuous.subtype_mk (hinv.continuousOn.restrict) _
        continuous_invFun := Continuous.subtype_mk (hc.restrict) _ }
    have hD : IsSimplyConnected D := IGBlueprint.Lib.isSimplyConnected_D
    have : SimplyConnectedSpace D := hD
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · intro huniv
    have hinv : Differentiable ℂ (Function.invFunOn f D) := by
      have h := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hf.1 hf.2.injOn
        (fun _ hx => hf.2.injOn.leftInvOn_invFunOn hx)
      rw [himg, huniv, differentiableOn_univ] at h
      exact h
    have hm : ∀ y, Function.invFunOn f D y ∈ D := fun y =>
      hf.2.surjOn.mapsTo_invFunOn (huniv ▸ mem_univ y)
    have hb : Bornology.IsBounded (range (Function.invFunOn f D)) :=
      isBounded_ball.subset (range_subset_iff.2 hm)
    have hcon := hinv.apply_eq_apply_of_bounded hb
    have h2 : (1 / 2 : ℂ) ∈ D := by
      show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]; norm_num
    have e := hcon (f 0) (f (1 / 2))
    rw [hf.2.injOn.leftInvOn_invFunOn h0D, hf.2.injOn.leftInvOn_invFunOn h2] at e
    norm_num at e

/-- Measurably chosen normalized disk charts of good windows. -/
theorem measurable_disk_chart {Ω : Type*} [MeasurableSpace Ω] (U : Ω → Window)
    (hU : Measurable U) (hg : ∀ x, GoodWindow (U x)) :
    ∃ (F : Ω → ℂ → ℂ) (v : Ω → ℝ), Measurable v ∧
      (∀ x, IsConformalBijection (F x) D (points (U x))) ∧ (∀ x, F x 0 = 0) ∧
      (∀ x, deriv (F x) 0 = (Real.exp (v x) : ℂ)) ∧
      (∀ z ∈ D, Measurable fun x => F x z) ∧
      (∀ z ∈ D, Measurable fun x => logRatio D (F x) (v x) z) ∧
      (∀ z ∈ D, Measurable fun x => logDeriv D (F x) (v x) z) ∧
      ∀ x (G : ℂ → ℂ) (t : ℝ), IsConformalBijection G D (points (U x)) → G 0 = 0 →
        deriv G 0 = (Real.exp t : ℂ) → t = v x ∧ EqOn G (F x) D := by
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  obtain ⟨F, hF, hFm, -⟩ := InteractingSLE.exists_measurable_normalizedRiemannMap
    (U := fun x => points (U x)) (a := 0) (fun x => (U x).isOpen) (fun x => (hg x).conn)
    (fun x => (hg x).simply) (fun x => (hg x).proper) (fun x => (hg x).zero) (fun c r => by
      have h : MeasurableSet {W : Window | closedBall c r ⊆ points W} := by
        have h1 := (N27_4.measurableSet_window_compact_diff (isCompact_closedBall c r)).compl
        have e : {W : Window | closedBall c r ⊆ points W} =
            {W : Window | (closedBall c r \ points W).Nonempty}ᶜ := by
          ext W
          simp [sdiff_nonempty]
        rw [e]; exact h1
      exact hU h)
  have hpos : ∀ x, 0 < (deriv (F x) 0).re ∧ (deriv (F x) 0).im = 0 := fun x => by
    have h := Complex.pos_iff.1 (hF x).2.2
    exact ⟨h.1, h.2.symm⟩
  have hreal : ∀ x, deriv (F x) 0 = ((deriv (F x) 0).re : ℂ) := fun x =>
    Complex.ext rfl (by simp [(hpos x).2])
  let v : Ω → ℝ := fun x => Real.log (deriv (F x) 0).re
  have hv : ∀ x, deriv (F x) 0 = (Real.exp (v x) : ℂ) := fun x => by
    simp only [v]
    rw [Real.exp_log (hpos x).1, ← hreal x]
  have hconf : ∀ x, IsConformalBijection (F x) D (points (U x)) := fun x => (hF x).1
  have hF0 : ∀ x, F x 0 = 0 := fun x => (hF x).2.1
  have hn : ∀ n : ℕ, ∀ z ∈ D, ∀ᶠ m in atTop, z + 1 / (((m + n : ℕ) : ℂ) + 1) ∈ D := by
    intro n z hz
    have h1 : Tendsto (fun m : ℕ => z + 1 / (((m + n : ℕ) : ℂ) + 1)) atTop (𝓝 (z + 0)) :=
      tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat n))
    rw [add_zero] at h1
    exact h1.eventually (isOpen_ball.mem_nhds hz)
  have hderiv : ∀ z ∈ D, Measurable fun x => deriv (F x) z := by
    intro z hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hn 0 z hz)
    refine measurable_of_tendsto_metrizable
      (f := fun (m : ℕ) x => (F x (z + 1 / (((m + N : ℕ) : ℂ) + 1)) - F x z) *
        (((m + N : ℕ) : ℂ) + 1))
      (fun m => ((hFm _ ?_).sub (hFm z hz)).mul_const _) (tendsto_pi_nhds.2 fun x => ?_)
    · exact hN (m + N) (Nat.le_add_left _ _)
    have hder := ((hconf x).1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h1 : Tendsto (fun m : ℕ => (1 : ℂ) / (((m + N : ℕ) : ℂ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat N), Eventually.of_forall fun m => ?_⟩
      exact one_div_ne_zero (Nat.cast_add_one_ne_zero _)
    refine (hder.tendsto_slope_zero.comp h1).congr fun m => ?_
    simp only [Function.comp_apply, one_div, inv_inv, smul_eq_mul]
    ring
  have hvm : Measurable v := by
    have h1 : Measurable fun x => (deriv (F x) 0).re := Complex.measurable_re.comp (hderiv 0 h0D)
    exact Real.measurable_log.comp h1
  have hlogs : ∀ x, DiskLogs (F x) (v x) := fun x =>
    diskLogs (hconf x).1 (hconf x).2.injOn (hF0 x) (hv x)
  refine ⟨F, v, hvm, hconf, hF0, hv, hFm, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · refine measurable_normalized_log
      (fun x z => if z = 0 then deriv (F x) 0 else F x z / z)
      (fun x => logRatio D (F x) (v x)) (fun x => (v x : ℂ))
      (Complex.measurable_ofReal.comp hvm) (fun w hw => ?_)
      (fun x => (hlogs x).ratio_diff.continuousOn) (fun x => (hlogs x).ratio_zero)
      (fun x => (hlogs x).ratio_exp) hz
    by_cases h : w = 0
    · simpa only [if_pos h] using hderiv 0 h0D
    · simpa only [if_neg h] using (hFm w hw).div_const w
  · exact measurable_normalized_log (fun x z => deriv (F x) z)
      (fun x => logDeriv D (F x) (v x)) (fun x => (v x : ℂ))
      (Complex.measurable_ofReal.comp hvm) hderiv
      (fun x => (hlogs x).deriv_diff.continuousOn) (fun x => (hlogs x).deriv_zero)
      (fun x => (hlogs x).deriv_exp) hz
  · intro x G t hG hG0 hGd
    have hinv : ∀ H : ℂ → ℂ, IsConformalBijection H D (points (U x)) → H 0 = 0 →
        ∀ a : ℝ, deriv H 0 = (Real.exp a : ℂ) →
        IsConformalBijection (Function.invFunOn H D) (points (U x)) D ∧
          Function.invFunOn H D 0 = 0 ∧
          deriv (Function.invFunOn H D) 0 = (Real.exp (-a) : ℂ) := by
      intro H hH hH0 a ha
      have hl : ∀ z ∈ D, Function.invFunOn H D (H z) = z := fun z hz =>
        hH.2.injOn.leftInvOn_invFunOn hz
      have hd : DifferentiableOn ℂ (Function.invFunOn H D) (points (U x)) := by
        have h := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hH.1 hH.2.injOn hl
        have himg : H '' ball (0 : ℂ) 1 = points (U x) := hH.2.image_eq
        rwa [himg] at h
      have hb : BijOn (Function.invFunOn H D) (points (U x)) D :=
        hH.2.invOn_invFunOn.symm.bijOn hH.2.surjOn.mapsTo_invFunOn hH.2.mapsTo
      have h00 : Function.invFunOn H D 0 = 0 := by
        have := hl 0 h0D
        rwa [hH0] at this
      refine ⟨⟨hd, hb⟩, h00, ?_⟩
      have h1 : HasDerivAt H (Real.exp a : ℂ) (Function.invFunOn H D 0) := by
        rw [h00, ← ha]
        exact (hH.1.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
      have h2 := (hd.differentiableAt ((U x).isOpen.mem_nhds (hg x).zero)).hasDerivAt
      have h3 := h1.comp 0 h2
      have h4 : HasDerivAt (H ∘ Function.invFunOn H D) 1 0 :=
        (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
          (eventually_of_mem ((U x).isOpen.mem_nhds (hg x).zero) fun y hy =>
            hH.2.invOn_invFunOn.2 hy)
      have h5 := h3.unique h4
      rw [Real.exp_neg, Complex.ofReal_inv]
      exact eq_inv_of_mul_eq_one_right h5
    obtain ⟨a1, a2, a3⟩ := hinv G hG hG0 t hGd
    obtain ⟨b1, b2, b3⟩ := hinv (F x) (hconf x) (hF0 x) (v x) (hv x)
    have heq := InteractingSLE.isConformalBijection_unique_of_deriv_pos (U x).isOpen
      (hg x).zero a1 b1 a2 b2
      (by rw [a3, Complex.ofReal_re]; exact Real.exp_pos _)
      (by rw [a3, Complex.ofReal_im])
      (by rw [b3, Complex.ofReal_re]; exact Real.exp_pos _)
      (by rw [b3, Complex.ofReal_im])
    have hE : EqOn G (F x) D := by
      intro z hz
      have h1 : Function.invFunOn G D (G z) = z := hG.2.injOn.leftInvOn_invFunOn hz
      have h2 := heq (hG.2.mapsTo hz)
      rw [h1] at h2
      have h3 := (hconf x).2.invOn_invFunOn.2 (hG.2.mapsTo hz)
      rw [← h2] at h3
      exact h3.symm
    refine ⟨?_, hE⟩
    have h1 : G =ᶠ[𝓝 0] F x := eventually_of_mem (isOpen_ball.mem_nhds h0D) hE
    have h2 := h1.deriv_eq
    rw [hGd, hv x] at h2
    exact Real.exp_injective (Complex.ofReal_injective h2)

end IGBlueprint.Lib.N34_2
