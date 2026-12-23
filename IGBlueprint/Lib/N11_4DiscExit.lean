import IGBlueprint.Geometry
import IGBlueprint.Lib.N18_1FinMax
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# Node 11.4: harmonic measure from the centre of a disc, and one Harnack step
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex

namespace IGBlueprint.Lib.N11_4DiscExit

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation

/-- The part of `Ω` in the disc that is connected to the centre. -/
def cell (Ω : Set Sph) (c : ℂ) (r : ℝ) : Set Sph :=
  connectedComponentIn (Ω ∩ pt '' ball c r) (pt c)

/-! ### An arc of the unit circle seen from inside the disc -/

/-- A Möbius map sending the unit disc to the upper half plane and the arc of half angle `δ` around
`1` to the negative real axis. -/
def arcMap (δ : ℝ) (ζ : ℂ) : ℂ :=
  (1 - ζ * exp (-(δ : ℂ) * I)) / (exp (-(δ : ℂ) * I) - ζ)

theorem norm_exp_neg (δ : ℝ) : ‖exp (-(δ : ℂ) * I)‖ = 1 := by
  rw [← ofReal_neg, norm_exp_ofReal_mul_I]

theorem arcMap_re_im (δ : ℝ) (ζ : ℂ) :
    (arcMap δ ζ).re = ((1 + ‖ζ‖ ^ 2) * Real.cos δ - 2 * ζ.re)
        / normSq (exp (-(δ : ℂ) * I) - ζ) ∧
    (arcMap δ ζ).im = (1 - ‖ζ‖ ^ 2) * Real.sin δ / normSq (exp (-(δ : ℂ) * I) - ζ) := by
  have hre : (exp (-(δ : ℂ) * I)).re = Real.cos δ := by
    rw [← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (exp (-(δ : ℂ) * I)).im = -Real.sin δ := by
    rw [← ofReal_neg, exp_ofReal_mul_I_im, Real.sin_neg]
  have h1 := Real.sin_sq_add_cos_sq δ
  have h2 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  constructor
  · rw [arcMap, div_re, ← add_div, h2]
    congr 1
    simp only [sub_re, sub_im, mul_re, mul_im, one_re, one_im, hre, him]
    linear_combination (-ζ.re) * h1
  · rw [arcMap, div_im, ← sub_div, h2]
    congr 1
    simp only [sub_re, sub_im, mul_re, mul_im, one_re, one_im, hre, him]
    linear_combination (-ζ.im) * h1

theorem arcMap_den {δ : ℝ} {ζ : ℂ} (h : ‖ζ‖ < 1) : exp (-(δ : ℂ) * I) - ζ ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  rw [← h0, norm_exp_neg] at h
  exact lt_irrefl _ h

theorem arcMap_im_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) {ζ : ℂ} (h : ‖ζ‖ < 1) :
    0 < (arcMap δ ζ).im := by
  rw [(arcMap_re_im δ ζ).2]
  have h2 : ‖ζ‖ ^ 2 < 1 := by
    have := norm_nonneg ζ
    nlinarith
  exact div_pos (mul_pos (sub_pos.2 h2) (Real.sin_pos_of_pos_of_lt_pi h0 h1))
    (normSq_pos.2 (arcMap_den h))

theorem arcMap_zero (δ : ℝ) : arcMap δ 0 = exp ((δ : ℂ) * I) := by
  unfold arcMap
  rw [zero_mul, sub_zero, sub_zero, one_div, ← exp_neg, neg_mul, neg_neg]

/-- Off the arc, the boundary value of the argument is zero. -/
theorem arg_arcMap_tendsto {δ : ℝ} {ζ : ℂ} (h : ‖ζ‖ = 1) (h1 : ζ.re < Real.cos δ) :
    Tendsto (fun z => arg (arcMap δ z)) (𝓝 ζ) (𝓝 0) := by
  have hden : exp (-(δ : ℂ) * I) - ζ ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [← h0, ← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg] at h1
    exact lt_irrefl _ h1
  have hre : 0 < (arcMap δ ζ).re := by
    rw [(arcMap_re_im δ ζ).1, h]
    exact div_pos (by linarith) (normSq_pos.2 hden)
  have him : (arcMap δ ζ).im = 0 := by
    rw [(arcMap_re_im δ ζ).2, h]; simp
  have hc : ContinuousAt (arcMap δ) ζ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have ha : arg (arcMap δ ζ) = 0 := arg_eq_zero_iff.2 ⟨hre.le, him⟩
  have h2 := (continuousAt_arg (x := arcMap δ ζ) (Or.inl hre)).tendsto.comp hc.tendsto
  rwa [ha] at h2

theorem closure_upper : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} :=
  Complex.closure_setOf_lt_im 0

/-! ### Disc exit -/

/-- **Disc exit.** If an arc of angle `β - α` of the circle stays off the closure of the cell at the
centre, then the boundary of `Ω` met by the cell has at least the measure `(β - α) / 2π`. -/
theorem exit_lower {g : SphereMap} {Ω : Set Sph} (hg : Extended g half Ω) (hsub : Ω ⊆ half)
    {c : ℂ} {r α β : ℝ} (hr : 0 < r) (hαβ : α < β) (hβ : β - α ≤ 2 * Real.pi)
    {w : ℂ} (hw : 0 < w.im) (hwc : g (pt w) = pt c)
    (hE : ∀ θ ∈ Ioo α β, pt (c + r * Complex.exp (θ * I)) ∉ closure (cell Ω c r))
    {A : Set Sph} (hA : frontier (cell Ω c r) ∩ frontier Ω ⊆ A)
    (hAm : MeasurableSet {x : ℝ | g (realPt x) ∈ A}) :
    (β - α) / (2 * Real.pi) ≤ (harmonicMeasureH w {x : ℝ | g (realPt x) ∈ A}).toReal := by
  have hπ := Real.pi_pos
  set X : Set ℝ := {x : ℝ | g (realPt x) ∈ A} with hX
  have hbij := hg.1.2.2.1
  have hcont := hg.1.2.2.2.1
  have hdiff := hg.1.2.2.2.2
  have hcl : ContinuousOn g (closure half) := hg.2
  have hΩo : IsOpen Ω := hg.1.2.1.1
  have hHo : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hmemH : ∀ z : ℂ, 0 < z.im → pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hmemcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := by
    intro z hz
    have h1 : z ∈ closure QuantumZipper.H := by
      rw [closure_upper]; exact hz
    exact map_mem_closure OnePoint.continuous_coe h1 fun y hy => ⟨y, hy, rfl⟩
  set G : ℂ → ℂ := fun z => value (g (pt z)) with hG
  have hne : ∀ z : ℂ, 0 < z.im → g (pt z) ≠ OnePoint.infty := by
    intro z hz h0
    obtain ⟨u, _, hu⟩ := hsub (hbij.mapsTo (hmemH z hz))
    exact OnePoint.coe_ne_infty u (hu.trans h0)
  have hgG : ∀ z : ℂ, 0 < z.im → g (pt z) = pt (G z) := by
    intro z hz
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
    show g (pt z) = pt (value (g (pt z)))
    rw [← hu]; rfl
  have hGd : DifferentiableOn ℂ G QuantumZipper.H := fun z hz =>
    (hdiff z (hmemH z hz) (hne z hz)).differentiableWithinAt
  have hGinj : InjOn G QuantumZipper.H := by
    intro a ha b hb hab
    have h1 : g (pt a) = g (pt b) := by rw [hgG a ha, hgG b hb, hab]
    exact OnePoint.coe_injective (hbij.injOn (hmemH a ha) (hmemH b hb) h1)
  set D₀ : Set ℂ := QuantumZipper.H ∩ G ⁻¹' ball c r with hD₀
  set D : Set ℂ := connectedComponentIn D₀ w with hD
  have hD₀o : IsOpen D₀ := hGd.continuousOn.isOpen_inter_preimage hHo isOpen_ball
  have hDo : IsOpen D := hD₀o.connectedComponentIn
  have hDD₀ : D ⊆ D₀ := connectedComponentIn_subset _ _
  have hDH : D ⊆ QuantumZipper.H := hDD₀.trans inter_subset_left
  have hGw : G w = c := by
    show value (g (pt w)) = c
    rw [hwc]; rfl
  have hwD₀ : w ∈ D₀ := ⟨hw, by rw [mem_preimage, hGw]; exact mem_ball_self hr⟩
  have hwD : w ∈ D := mem_connectedComponentIn hwD₀
  have himg : (fun z => g (pt z)) '' D ⊆ cell Ω c r := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨w, hwD, hwc⟩ ?_
    · refine isPreconnected_connectedComponentIn.image _ ?_
      exact (hcont.comp OnePoint.continuous_coe.continuousOn fun z hz => hmemH z hz).mono hDH
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hbij.mapsTo (hmemH z (hDH hz)), ⟨G z, (hDD₀ hz).2, (hgG z (hDH hz)).symm⟩⟩
  have hcellΩ : cell Ω c r ⊆ Ω := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hcellB : cell Ω c r ⊆ pt '' ball c r :=
    (connectedComponentIn_subset _ _).trans inter_subset_right
  have hqim : ∀ q ∈ closure D, 0 ≤ q.im := by
    intro q hq
    have h1 := closure_mono hDH hq
    rwa [closure_upper] at h1
  have htend : ∀ q ∈ closure D, Tendsto (fun z => g (pt z)) (𝓝[D] q) (𝓝 (g (pt q))) := by
    intro q hq
    have h1 : ContinuousWithinAt g (closure half) (pt q) := hcl _ (hmemcl q (hqim q hq))
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto q).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact subset_closure (hmemH z (hDH hz))
  have hclcell : ∀ q ∈ closure D, g (pt q) ∈ closure (cell Ω c r) := by
    intro q hq
    have : (𝓝[D] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
    refine mem_closure_of_tendsto (htend q hq) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact himg (mem_image_of_mem _ hz)
  -- the real points at which the cell ends inside the disc
  set Y : Set ℝ := {x : ℝ | g (realPt x) ∈ pt '' ball c r ∧ (x : ℂ) ∈ closure D} with hY
  have hYo : IsOpen Y := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxB, hxD⟩
    have hx0 : (0 : ℝ) ≤ (x : ℂ).im := by simp
    have h1 : ContinuousWithinAt (fun z : ℂ => g (pt z)) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
      refine (hcl _ (hmemcl _ hx0)).comp OnePoint.continuous_coe.continuousWithinAt
        fun z hz => hmemcl z hz
    have hBo : IsOpen (pt '' ball c r) := OnePoint.isOpenMap_coe _ isOpen_ball
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 (h1.preimage_mem_nhdsWithin
      (hBo.mem_nhds hxB))
    set N : Set ℂ := QuantumZipper.H ∩ ball (x : ℂ) ρ with hN
    have hND₀ : N ⊆ D₀ := by
      intro z hz
      have h2 : g (pt z) ∈ pt '' ball c r := hρs ⟨hz.2, le_of_lt (show 0 < z.im from hz.1)⟩
      obtain ⟨u, hu, hue⟩ := h2
      rw [hgG z hz.1] at hue
      exact ⟨hz.1, by rw [mem_preimage, ← OnePoint.coe_injective hue]; exact hu⟩
    have hNc : IsPreconnected N :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have hND : N ⊆ D := by
      obtain ⟨y, hyρ, hyD⟩ := mem_closure_iff_nhds.1 hxD _ (ball_mem_nhds _ hρ) |>.imp
        fun _ h => h
      have h2 := hNc.subset_connectedComponentIn (x := y) ⟨hDH hyD, hyρ⟩ hND₀
      rwa [← connectedComponentIn_eq hyD] at h2
    refine ⟨ρ, hρ, fun x' hx' => ?_⟩
    have hx'ρ : (x' : ℂ) ∈ ball (x : ℂ) ρ := by
      rw [mem_ball, Complex.dist_of_im_eq (by simp)]
      simpa [Real.dist_eq] using hx'
    refine ⟨hρs ⟨hx'ρ, by simp⟩, closure_mono hND ?_⟩
    refine isOpen_ball.inter_closure ⟨hx'ρ, ?_⟩ |> closure_mono (by rw [inter_comm])
    rw [closure_upper]
    show 0 ≤ (x' : ℂ).im
    simp
  have hYX : Y ⊆ X := by
    rintro x ⟨_, hxD⟩
    have h1 : g (pt (x : ℂ)) ∈ closure (cell Ω c r) := hclcell _ hxD
    have h2 : g (pt (x : ℂ)) ∉ Ω := by
      intro h3
      obtain ⟨u, ⟨z₀, hz₀, rfl⟩, hu⟩ := hbij.surjOn h3
      have hz₀' : 0 < z₀.im := hz₀
      set ρ := z₀.im / 2 with hρ
      have hρ0 : 0 < ρ := by positivity
      have hballH : ball z₀ ρ ⊆ QuantumZipper.H := by
        intro z hz
        have h4 := (Complex.abs_im_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.1 hz)
        rw [sub_im] at h4
        have := (abs_lt.1 h4).1
        show 0 < z.im
        linarith
      have hVo : IsOpen (G '' ball z₀ ρ) :=
        QuantumZipper.CA.Koebe.isOpen_image_of_injOn hHo hGd hGinj hballH isOpen_ball
      have h5 : pt '' (G '' ball z₀ ρ) ∈ 𝓝 (g (pt (x : ℂ))) := by
        refine (OnePoint.isOpenMap_coe _ hVo).mem_nhds ⟨G z₀, ⟨z₀, mem_ball_self hρ0, rfl⟩, ?_⟩
        rw [← hu, hgG z₀ hz₀']
        rfl
      have hxH : (x : ℂ) ∈ closure QuantumZipper.H := by
        rw [closure_upper]
        show 0 ≤ (x : ℂ).im
        simp
      have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxH
      have h6 : Tendsto (fun z => g (pt z)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (g (pt (x : ℂ)))) := by
        have h7 : ContinuousWithinAt g (closure half) (pt (x : ℂ)) := hcl _ (hmemcl _ (by simp))
        refine h7.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact subset_closure (hmemH z hz)
      have h8 : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), z ∈ ball (x : ℂ) ρ :=
        nhdsWithin_le_nhds (ball_mem_nhds _ hρ0)
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((h6.eventually h5).and h8 |>.and
        self_mem_nhdsWithin).exists
      obtain ⟨v, ⟨z', hz', rfl⟩, hv⟩ := hz1
      have h9 : z' = z := hGinj (hballH hz') hz3 (OnePoint.coe_injective (hv.trans (hgG z hz3)))
      rw [h9] at hz'
      have h10 : dist z₀ (x : ℂ) < ρ + ρ :=
        (dist_triangle z₀ z (x : ℂ)).trans_lt
          (add_lt_add (by rw [dist_comm]; exact hz') hz2)
      have h11 := Complex.abs_im_le_norm (z₀ - x)
      rw [sub_im, ofReal_im, sub_zero, abs_of_pos hz₀', ← dist_eq_norm] at h11
      linarith
    refine hA ⟨⟨h1, fun h => h2 (hcellΩ (interior_subset h))⟩, ?_⟩
    rw [hΩo.frontier_eq]
    exact ⟨closure_mono hcellΩ h1, h2⟩
  have key : ∀ ε ∈ Ioo 0 ((β - α) / 2),
      ((β - α) / 2 - ε) / Real.pi ≤ (harmonicMeasureH w X).toReal := by
    intro ε hε
    set m : ℝ := (α + β) / 2 with hm
    set δ : ℝ := (β - α) / 2 - ε with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith [hε.2]
    have hδπ : δ < Real.pi := by rw [hδ]; linarith [hε.1]
    set T : ℂ → ℂ := fun u => (u - c) / r * exp (-(m : ℂ) * I) with hT
    have hTn : ∀ u, ‖T u‖ = ‖u - c‖ / r := by
      intro u
      simp only [hT]
      rw [norm_mul, norm_exp_neg, mul_one, norm_div, norm_real, Real.norm_of_nonneg hr.le]
    have hTlt : ∀ u ∈ ball c r, ‖T u‖ < 1 := by
      intro u hu
      rw [hTn, div_lt_one hr]
      exact mem_ball_iff_norm.1 hu
    set U : ℂ → ℝ := fun z => arg (arcMap δ (T (G z))) / Real.pi with hU
    have hUh : InnerProductSpace.HarmonicOnNhd U D := by
      intro z hz
      have h1 : ‖T (G z)‖ < 1 := hTlt _ (hDD₀ hz).2
      have h2 : AnalyticAt ℂ (fun z => log (arcMap δ (T (G z)))) z := by
        refine DifferentiableOn.analyticAt (s := D) ?_ (hDo.mem_nhds hz)
        intro y hy
        have h3 : ‖T (G y)‖ < 1 := hTlt _ (hDD₀ hy).2
        have h4 : DifferentiableAt ℂ G y := hGd.differentiableAt (hHo.mem_nhds (hDH hy))
        have h5 : DifferentiableAt ℂ (fun y => T (G y)) y := by
          simp only [hT]
          exact ((h4.sub_const c).div_const _).mul_const _
        have h6 : DifferentiableAt ℂ (fun y => arcMap δ (T (G y))) y := by
          unfold arcMap
          exact DifferentiableAt.div ((differentiableAt_const _).sub (h5.mul_const _))
            ((differentiableAt_const _).sub h5) (arcMap_den h3)
        exact (h6.clog (Or.inr (arcMap_im_pos hδ0 hδπ h3).ne')).differentiableWithinAt
      have h7 := h2.harmonicAt_im.const_smul (c := Real.pi⁻¹)
      have h8 : U = Real.pi⁻¹ • fun z => (log (arcMap δ (T (G z)))).im := by
        funext y
        simp [hU, log_im, div_eq_inv_mul]
      rw [h8]; exact h7
    have hU1 : ∀ z, U z ≤ 1 := by
      intro z
      simp only [hU]
      rw [div_le_one hπ]
      exact arg_le_pi _
    set P : ℂ → ℝ := N18_1Fin.hmSet Y with hP
    have hfh : InnerProductSpace.HarmonicOnNhd (fun z => U z - P z) D := fun z hz =>
      (hUh z hz).sub (N18_1Fin.hmSet_harmonic hYo z (hDH hz))
    have hmax := le_zero_of_harmonicOnNhd_of_subset_H hDo hDH hfh ⟨1, by
      rintro _ ⟨z, _, rfl⟩
      have h1 := hU1 z
      have h2 : 0 ≤ P z := N18_1Fin.hmSet_nonneg _ _
      simp only
      linarith⟩ (fun q hq hqD ε' hε' => ?_) w hwD
    · have hUw : U w = δ / Real.pi := by
        have h1 : T (G w) = 0 := by simp [hT, hGw]
        simp only [hU, h1, arcMap_zero]
        rw [arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
          ⟨by linarith, by linarith⟩]
      have h2 : P w ≤ (harmonicMeasureH w X).toReal := by
        have := isProbabilityMeasure_harmonicMeasureH (show w ∈ QuantumZipper.H from hw)
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hYX)
      rw [hUw] at hmax
      linarith
    · have hq0 := hqim q hq
      have h1 := hclcell q hq
      have h2 : g (pt q) ∈ pt '' closedBall c r := by
        have h3 : IsClosed (pt '' closedBall c r) :=
          ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed
        exact closure_minimal (hcellB.trans (image_mono ball_subset_closedBall)) h3 h1
      obtain ⟨z₀, hz₀, hz₀g⟩ := h2
      rcases (mem_closedBall_iff_norm.1 hz₀).lt_or_eq with hin | hon
      · have hzB : g (pt q) ∈ pt '' ball c r := ⟨z₀, mem_ball_iff_norm.2 hin, hz₀g⟩
        rcases hq0.lt_or_eq with hpos | hzero
        · refine (hqD ?_).elim
          have h3 : q ∈ D₀ := by
            refine ⟨hpos, ?_⟩
            have h4 : z₀ = G q := OnePoint.coe_injective (hz₀g.trans (hgG q hpos))
            rw [mem_preimage, ← h4]
            exact mem_ball_iff_norm.2 hin
          obtain ⟨y, hyq, hyD⟩ := mem_closure_iff.1 hq _ (hD₀o.connectedComponentIn (x := q))
            (mem_connectedComponentIn h3)
          have h5 : D = connectedComponentIn D₀ q :=
            (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hyq).symm
          rw [h5]; exact mem_connectedComponentIn h3
        · have hqr : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simpa using hzero)
          have hxY : q.re ∈ Y := by
            refine ⟨?_, by rw [hqr]; exact hq⟩
            show g (pt (q.re : ℂ)) ∈ pt '' ball c r
            rw [hqr]; exact hzB
          have h3 := N18_1Fin.hmSet_near hYo hxY hε'
          rw [hqr] at h3
          filter_upwards [h3.filter_mono (nhdsWithin_mono _ hDH)] with z hz
          have := hU1 z
          simp only [hP]
          linarith
      · have h3 : Tendsto G (𝓝[D] q) (𝓝 z₀) := by
          have h4 : ContinuousAt value (g (pt q)) := by
            rw [← hz₀g]
            exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id
          have h5 := h4.tendsto.comp (htend q hq)
          rwa [← hz₀g] at h5
        have h6 : ‖T z₀‖ = 1 := by rw [hTn, hon, div_self hr.ne']
        have h7 : (T z₀).re < Real.cos δ := by
          by_contra h8
          rw [not_lt] at h8
          set φ := arg (T z₀) with hφ
          have h9 : exp (φ * I) = T z₀ := by
            have := norm_mul_exp_arg_mul_I (T z₀)
            rwa [h6, ofReal_one, one_mul] at this
          have h10 : Real.cos φ = (T z₀).re := by rw [← h9, exp_ofReal_mul_I_re]
          have h11 : |φ| ≤ δ := by
            by_contra h12
            rw [not_le] at h12
            have h13 := Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le (abs_arg_le_pi (T z₀)) h12
            rw [Real.cos_abs] at h13
            rw [← hφ] at h13
            linarith
          have h14 := abs_le.1 h11
          have h15 : m + φ ∈ Ioo α β := by
            constructor
            · rw [hm]; rw [hδ] at h14; linarith [h14.1, hε.1]
            · rw [hm]; rw [hδ] at h14; linarith [h14.2, hε.1]
          refine hE _ h15 ?_
          have h16 : c + r * exp (((m + φ : ℝ) : ℂ) * I) = z₀ := by
            have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
            have h17 : exp (((m + φ : ℝ) : ℂ) * I) = (z₀ - c) / r := by
              rw [ofReal_add, add_mul, exp_add, h9]
              simp only [hT]
              rw [mul_left_comm, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]
            rw [h17, mul_div_cancel₀ _ hr', add_sub_cancel]
          rw [h16, hz₀g]; exact h1
        have h18 : Tendsto U (𝓝[D] q) (𝓝 (0 / Real.pi)) := by
          have h19 : Tendsto (fun z => T (G z)) (𝓝[D] q) (𝓝 (T z₀)) := by
            have h20 : Continuous T := by simp only [hT]; fun_prop
            exact (h20.tendsto _).comp h3
          exact ((arg_arcMap_tendsto h6 h7).comp h19).div_const _
        rw [zero_div] at h18
        filter_upwards [h18.eventually (gt_mem_nhds hε')] with z hz
        have : 0 ≤ P z := N18_1Fin.hmSet_nonneg _ _
        linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := min (η * Real.pi) ((β - α) / 4) with hε
  have hε0 : 0 < ε := lt_min (mul_pos hη hπ) (by linarith)
  have h1 := key ε ⟨hε0, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have h2 : ε / Real.pi ≤ η := by
    rw [div_le_iff₀ hπ]; exact min_le_left _ _
  have h3 : (β - α) / (2 * Real.pi) = ((β - α) / 2 - ε) / Real.pi + ε / Real.pi := by
    rw [← add_div, sub_add_cancel, div_div]
  linarith

/-! ### One Harnack step -/

/-- Two points of the half plane at pseudo-hyperbolic distance at most one half have comparable
Poisson kernels. -/
theorem kernel_third {w w' : ℂ} (hw : 0 < w.im) (hw' : 0 < w'.im)
    (h : ‖(w' - w) / (w' - (starRingEnd ℂ) w)‖ ≤ 1 / 2) (x : ℝ) :
    poissonKernelH w x / 3 ≤ poissonKernelH w' x := by
  have hπ := Real.pi_pos
  set v := (starRingEnd ℂ) w with hv
  set ρ := ‖(w' - w) / (w' - v)‖ with hρ
  have hv1 : w' - v ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp [hv] at this
    linarith
  have hv2 : (x : ℂ) - v ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp [hv] at this
    linarith
  have hxv : ‖(x : ℂ) - v‖ = ‖w - (x : ℂ)‖ := by
    rw [norm_sub_rev w, ← Complex.norm_conj ((x : ℂ) - w), map_sub, conj_ofReal]
  have hwx : 0 < ‖w - (x : ℂ)‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hw'x : 0 < ‖w' - (x : ℂ)‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hid : ((x : ℂ) - w) / ((x : ℂ) - v) - (w' - w) / (w' - v)
      = (w - v) * ((x : ℂ) - w') / (((x : ℂ) - v) * (w' - v)) := by
    rw [div_sub_div _ _ hv2 hv1]; ring
  have hwv : ‖w - v‖ = 2 * w.im := by
    rw [hv, sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  have hd : ‖w' - v‖ ^ 2 = ‖w' - w‖ ^ 2 + 4 * w.im * w'.im := by
    simp only [Complex.sq_norm, normSq_apply, hv, sub_re, sub_im, conj_re, conj_im]
    ring
  have hD : 0 < ‖w' - v‖ := norm_pos_iff.2 hv1
  have h1 : ‖((x : ℂ) - w) / ((x : ℂ) - v) - (w' - w) / (w' - v)‖ ≤ 1 + ρ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_div, hxv, norm_sub_rev, div_self hwx.ne']
  rw [hid, norm_div, norm_mul, norm_mul, hwv, hxv, norm_sub_rev (x : ℂ) w',
    div_le_iff₀ (mul_pos hwx hD)] at h1
  have h2 : 1 - ρ ^ 2 = 4 * w.im * w'.im / ‖w' - v‖ ^ 2 := by
    rw [hρ, norm_div, div_pow, eq_div_iff (pow_ne_zero 2 hD.ne'), sub_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne'), hd]
    ring
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  -- the square of the distance bound
  have h3 : (2 * w.im * ‖w' - (x : ℂ)‖) ^ 2 ≤ ((1 + ρ) * (‖w - (x : ℂ)‖ * ‖w' - v‖)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (1 - ρ ^ 2) * ‖w' - v‖ ^ 2 = 4 * w.im * w'.im := by
    rw [h2, div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]
  have h5 : w.im * ‖w' - (x : ℂ)‖ ^ 2 * (1 - ρ) ≤ w'.im * ‖w - (x : ℂ)‖ ^ 2 * (1 + ρ) := by
    have h6 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 - ρ by linarith)
    have h7 : ((1 + ρ) * (‖w - (x : ℂ)‖ * ‖w' - v‖)) ^ 2 * (1 - ρ)
        = 4 * w.im * (w'.im * ‖w - (x : ℂ)‖ ^ 2 * (1 + ρ)) := by
      linear_combination (‖w - (x : ℂ)‖ ^ 2 * (1 + ρ)) * h4
    have h8 : (2 * w.im * ‖w' - (x : ℂ)‖) ^ 2 * (1 - ρ)
        = 4 * w.im * (w.im * ‖w' - (x : ℂ)‖ ^ 2 * (1 - ρ)) := by ring
    rw [h7, h8] at h6
    exact le_of_mul_le_mul_left h6 (by linarith)
  have h9 : w.im * ‖w' - (x : ℂ)‖ ^ 2 ≤ 3 * (w'.im * ‖w - (x : ℂ)‖ ^ 2) := by
    have h10 : 0 ≤ w.im * ‖w' - (x : ℂ)‖ ^ 2 := by positivity
    have h11 : 0 ≤ w'.im * ‖w - (x : ℂ)‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h h10, mul_le_mul_of_nonneg_left h h11]
  unfold poissonKernelH
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h9 hπ.le]

/-- **One Harnack step** between two centres at distance at most half the radius. -/
theorem harnack_step {g : SphereMap} {Ω : Set Sph} (hg : Extended g half Ω)
    {c c' : ℂ} {R : ℝ} (hR : 0 < R) (hball : pt '' ball c R ⊆ Ω) (hcc : ‖c' - c‖ ≤ R / 2)
    {w w' : ℂ} (hw : 0 < w.im) (hw' : 0 < w'.im) (hwc : g (pt w) = pt c)
    (hwc' : g (pt w') = pt c') {X : Set ℝ} (hX : MeasurableSet X) :
    (harmonicMeasureH w X).toReal / 3 ≤ (harmonicMeasureH w' X).toReal := by
  have hbij := hg.1.2.2.1
  have hdiff := hg.1.2.2.2.2
  have hHo : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hmemH : ∀ z : ℂ, 0 < z.im → pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  set G : ℂ → ℂ := fun z => value (g (pt z)) with hG
  -- on the part of `H` that the disc comes from, `g` avoids the point at infinity
  have hpre : ∀ u ∈ ball c R, ∃ z : ℂ, 0 < z.im ∧ g (pt z) = pt u := by
    intro u hu
    obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hbij.surjOn (hball (mem_image_of_mem _ hu))
    exact ⟨z, hz, hp⟩
  set D : Set ℂ := {z | 0 < z.im ∧ ∃ u ∈ ball c R, g (pt z) = pt u} with hD
  have hGD : ∀ z ∈ D, g (pt z) = pt (G z) ∧ G z ∈ ball c R := by
    rintro z ⟨_, u, hu, hzu⟩
    have : G z = u := by
      show value (g (pt z)) = u
      rw [hzu]; rfl
    rw [this]; exact ⟨hzu, hu⟩
  have hDo : IsOpen D := by
    have hc : ContinuousOn (fun z : ℂ => g (pt z)) QuantumZipper.H :=
      hg.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun z hz => hmemH z hz
    have : D = QuantumZipper.H ∩ (fun z : ℂ => g (pt z)) ⁻¹' (pt '' ball c R) := by
      ext z
      exact and_congr_right fun _ => ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩,
        fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
    rw [this]
    exact hc.isOpen_inter_preimage hHo (OnePoint.isOpenMap_coe _ isOpen_ball)
  have hGd : DifferentiableOn ℂ G D := by
    intro z hz
    have h1 : g (pt z) ≠ pole := by
      rw [(hGD z hz).1]; exact OnePoint.coe_ne_infty _
    exact (hdiff z (hmemH z hz.1) h1).differentiableWithinAt
  have hGinj : InjOn G D := by
    intro a ha b hb hab
    have h1 : g (pt a) = g (pt b) := by rw [(hGD a ha).1, (hGD b hb).1, hab]
    exact OnePoint.coe_injective (hbij.injOn (hmemH a ha.1) (hmemH b hb.1) h1)
  have hinv : ∀ u ∈ ball c R, Function.invFunOn G D u ∈ D ∧
      DifferentiableAt ℂ (Function.invFunOn G D) u := by
    intro u hu
    obtain ⟨z, hz, hzu⟩ := hpre u hu
    have hzD : z ∈ D := ⟨hz, u, hu, hzu⟩
    have hGz : G z = u := by
      show value (g (pt z)) = u
      rw [hzu]; rfl
    have h1 := (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hDo hGd hGinj hzD).differentiableAt
    rw [hGz] at h1
    exact ⟨Function.invFunOn_mem ⟨z, hzD, hGz⟩, h1⟩
  have hinvw : ∀ z : ℂ, 0 < z.im → ∀ u ∈ ball c R, g (pt z) = pt u →
      Function.invFunOn G D u = z := by
    intro z hz u hu hzu
    have hzD : z ∈ D := ⟨hz, u, hu, hzu⟩
    have hGz : G z = u := by
      show value (g (pt z)) = u
      rw [hzu]; rfl
    rw [← hGz]
    exact hGinj.leftInvOn_invFunOn hzD
  set v := (starRingEnd ℂ) w with hv
  set T : ℂ → ℂ := fun x => (x - w) / (x - v) with hT
  have hTne : ∀ x : ℂ, 0 < x.im → x - v ≠ 0 := by
    intro x hx h0
    have := congrArg Complex.im h0
    simp [hv] at this
    linarith
  have hTlt : ∀ x : ℂ, 0 < x.im → ‖T x‖ < 1 := by
    intro x hx
    simp only [hT]
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hTne x hx)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, hv, sub_re, sub_im, conj_re, conj_im]
    nlinarith [mul_pos hx hw]
  set φ : ℂ → ℂ := fun s => T (Function.invFunOn G D (c + R * s)) with hφ
  have hmap : ∀ s ∈ ball (0 : ℂ) 1, c + R * s ∈ ball c R := by
    intro s hs
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    calc R * ‖s‖ < R * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hs) hR
      _ = R := mul_one R
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro s hs
    have h1 := hinv _ (hmap s hs)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Function.invFunOn G D (c + R * s)) s :=
      h1.2.comp s ((differentiableAt_const _).add ((differentiableAt_const _).mul
        differentiableAt_id))
    have h3 : DifferentiableAt ℂ φ s := by
      simp only [hφ, hT]
      exact (h2.sub_const _).div (h2.sub_const _) (hTne _ h1.1.1)
    exact h3.differentiableWithinAt
  have hφm : MapsTo φ (ball 0 1) (closedBall 0 1) := fun s hs =>
    mem_closedBall_zero_iff.2 (hTlt _ (hinv _ (hmap s hs)).1.1).le
  have hc0 : c ∈ ball c R := mem_ball_self hR
  have hc' : c' ∈ ball c R := mem_ball_iff_norm.2 (lt_of_le_of_lt hcc (by linarith))
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, mul_zero, add_zero]
    rw [hinvw w hw c hc0 hwc]
    simp [hT]
  set s' : ℂ := (c' - c) / R with hs'
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hs'n : ‖s'‖ ≤ 1 / 2 := by
    rw [hs', norm_div, norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
    linarith
  have hφs : φ s' = T w' := by
    have h1 : c + R * s' = c' := by
      rw [hs', mul_div_cancel₀ _ hR', add_sub_cancel]
    simp only [hφ, h1]
    rw [hinvw w' hw' c' hc' hwc']
  have hTw' : ‖(w' - w) / (w' - (starRingEnd ℂ) w)‖ ≤ 1 / 2 := by
    have h1 := Complex.norm_le_norm_of_mapsTo_ball hφd hφm hφ0
      (lt_of_le_of_lt hs'n (by norm_num))
    rw [hφs] at h1
    exact h1.trans hs'n
  have hmeas : harmonicMeasureH w X ≤ 3 * harmonicMeasureH w' X := by
    unfold harmonicMeasureH
    rw [withDensity_apply _ hX, withDensity_apply _ hX, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun x => ?_
    have h1 := kernel_third hw hw' hTw' x
    rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have := isProbabilityMeasure_harmonicMeasureH (show w' ∈ QuantumZipper.H from hw')
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
  linarith

end IGBlueprint.Lib.N11_4DiscExit

#print axioms IGBlueprint.Lib.N11_4DiscExit.exit_lower
#print axioms IGBlueprint.Lib.N11_4DiscExit.harnack_step
