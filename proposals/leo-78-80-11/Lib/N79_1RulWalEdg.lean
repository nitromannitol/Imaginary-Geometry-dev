import IGBlueprint.Lib.N79_1RulWalRay
import IGBlueprint.Lib.N37_4FinLawMeaD
import IGBlueprint.Lib.N29_7FinPhase

/-!
# `WallStep` (step 1b of 79.1): the turn of the chart on a straight piece of the wall

`edge_turn`: if the chart sends an interval into a straight line, with the half-plane on one side of it, and if the secants on the interval have the
argument `θ`, then the argument of the derivative tends to `θ` at the interval. `diag_lift`: the argument of the derivative which belongs to a given
argument of the divided differences.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint IGBlueprint.Lib

/-- The turn on the diagonal, and it is an argument of the derivative. -/
theorem diag_lift {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) {T : ℂ → ℂ → ℝ} (hT : PairLift H f T) :
    ∃ α : ℂ → ℝ, Lift H f α ∧ ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (α z)) := by
  obtain ⟨Θ, h1, h2, h3⟩ := N29_7Fin.turn_diag hf hi hT
  have ho : IsOpen (H ×ˢ H) := (isOpen_lt continuous_const Complex.continuous_im).prod (isOpen_lt continuous_const Complex.continuous_im)
  refine ⟨fun z => Θ (z, z), ⟨h1.comp (by fun_prop) fun z hz => ⟨hz, hz⟩, fun z hz => ?_⟩, fun z hz => ?_⟩
  · have := h2 (z, z) ⟨hz, hz⟩; rwa [dslope_same] at this
  · have hm : H ×ˢ H ∈ 𝓝 (z, z) := ho.mem_nhds ⟨hz, hz⟩
    refine ((h1.continuousAt hm).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hm] with p hp hpH
    exact (h3 p hpH hp).symm

/-- **The turn of the chart on a straight piece.** -/
theorem edge_turn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hc : ContinuousOn f (closure H)) (hi : InjOn f H) {T : ℂ → ℂ → ℝ}
    (hT : PairLift (closure H) f T) {α : ℂ → ℝ} (hα : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (α z)))
    {θ : ℝ} {b : ℂ} {x r : ℝ} (hr : 0 < r) (hm : ∀ z ∈ H, 0 < ((f z - b) * cis (-θ)).im)
    (hl : ∀ y ∈ Ioo (x - r) (x + r), ((f (y : ℂ) - b) * cis (-θ)).im = 0)
    (hθ : ∀ u ∈ Ioo (x - r) (x + r), ∀ v ∈ Ioo (x - r) (x + r), u < v → T u v = θ) : Tendsto α (𝓝[H] (x : ℂ)) (𝓝 θ) := by
  have hcis : cis (-θ) * cis θ = 1 := by unfold cis; rw [← Complex.exp_add]; simp
  have hc0 : cis (-θ) ≠ 0 := left_ne_zero_of_mul_eq_one hcis
  let ψ : ℂ → ℂ := fun z => (f z - b) * cis (-θ)
  have hψc : ContinuousOn ψ (closure H) := (hc.sub continuousOn_const).mul continuousOn_const
  have E : N37_4Fin.Edge ψ (Ioo (x - r) (x + r)) :=
    { op := isOpen_Ioo, oc := ordConnected_Ioo, diff := (hf.sub_const b).mul_const _
      inj := fun z hz w hw e => hi hz hw (sub_left_injective (mul_right_cancel₀ hc0 e))
      maps := hm
      lim := fun y hy => by
        have h1 := (Complex.continuous_im.comp_continuousOn hψc) (y : ℂ) (real_cl y)
        have h2 : (ψ y).im = 0 := hl y hy
        have h3 : Tendsto (fun z => (ψ z).im) (𝓝[closure H] (y : ℂ)) (𝓝 (ψ y).im) := h1
        rw [h2] at h3
        exact h3.mono_left (nhdsWithin_mono _ subset_closure) }
  have hx : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  obtain ⟨F, r₁, hr₁, hJ, hF, hFe, hF0, -⟩ := E.exists_ext hx
  obtain ⟨d, hd, hdF⟩ := N4_6PositiveReal.reflected_deriv_positive hr₁ hF hF0 (fun z hz => by rw [hFe hz]; exact E.maps hz.2)
    (fun z hz w hw h => by rw [hFe hz, hFe hw] at h; exact E.inj hz.2 hw.2 h)
  have hxb := mem_ball_self (x := (x : ℂ)) hr₁
  have hds := N29_5Fin.continuousOn_dslope isOpen_ball hF
  have hds1 : ContinuousAt (fun p : ℂ × ℂ => dslope F p.1 p.2) ((x : ℂ), (x : ℂ)) :=
    hds.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hxb, hxb⟩)
  have hd0 : dslope F (x : ℂ) (x : ℂ) = d := by rw [dslope_same, hdF]
  have hre : ∀ᶠ p in 𝓝 ((x : ℂ), (x : ℂ)), 0 < (dslope F p.1 p.2).re :=
    (Complex.continuous_re.continuousAt.comp hds1).eventually (lt_mem_nhds (by
      show 0 < (dslope F (x : ℂ) (x : ℂ)).re; rw [hd0]; simpa using hd))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hre
  set δ := min δ₀ r₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hr₁
  have hsub : ball (x : ℂ) δ ⊆ ball (x : ℂ) r₁ := ball_subset_ball (min_le_right _ _)
  have hpos : ∀ z ∈ ball (x : ℂ) δ, ∀ w ∈ ball (x : ℂ) δ, 0 < (dslope F z w).re := fun z hz w hw =>
    hball (z, w) (by rw [← ball_prod_same]; exact ⟨ball_subset_ball (min_le_left _ _) hz, ball_subset_ball (min_le_left _ _) hw⟩)
  set C := ball (x : ℂ) δ ∩ closure H with hC
  have hFψ : EqOn F ψ C := by
    refine EqOn.of_subset_closure (s := ball (x : ℂ) δ ∩ H) (fun z hz => hFe ⟨hsub hz.1, hz.2⟩) (hF.continuousOn.mono fun z hz => hsub hz.1)
      (hψc.mono inter_subset_right) (inter_subset_inter_right _ subset_closure) isOpen_ball.inter_closure
  have hCc : Convex ℝ C := (convex_ball _ _).inter (convex_halfSpace_im_gt 0).closure
  set P : Set (ℂ × ℂ) := {p | p ∈ C ×ˢ C ∧ p.1.re < p.2.re} with hP
  have hPc : Convex ℝ P := by
    refine (hCc.prod hCc).inter fun p hp q hq s t hs ht hst => ?_
    have h1 : p.1.re < p.2.re := hp
    have h2 : q.1.re < q.2.re := hq
    change (s • p.1 + t • q.1).re < (s • p.2 + t • q.2).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases hs.eq_or_lt with h | h
    · subst h; rw [zero_add] at hst; subst hst; simpa using h2
    · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le ht]
  have hPne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp e => hp.2.ne (by rw [e])
  have hp0 : (((x : ℝ) : ℂ), ((x + δ/2 : ℝ) : ℂ)) ∈ P := by
    refine ⟨⟨⟨mem_ball_self hδ0, real_cl _⟩, ?_, real_cl _⟩, by simpa using hδ0⟩
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (half_pos hδ0)]
    exact half_lt_self hδ0
  have hslit : ∀ p ∈ C ×ˢ C, dslope F p.1 p.2 ∈ Complex.slitPlane := fun p hp => Or.inl (hpos _ hp.1.1 _ hp.2.1)
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := P) (f := fun p => T p.1 p.2) (g := fun p => (dslope F p.1 p.2).arg + θ)
    (B := fun p => (f p.2 - f p.1) / (p.2 - p.1)) hPc.isPreconnected ⟨_, hp0⟩
    (hT.1.mono fun p hp => ⟨hp.1.1.2, hp.1.2.2, hPne p hp⟩)
    ((arg_cont (hds.mono fun p hp => ⟨hsub hp.1.1.1, hsub hp.1.2.1⟩) fun p hp => hslit p hp.1).add continuousOn_const)
    (fun p hp => (hT.2 _ hp.1.1.2 _ hp.1.2.2 (hPne p hp)).1) fun p hp => by
      have h1 := N29_1.argOf_product (N27_3Fin.argOf_arg (Complex.slitPlane_ne_zero (hslit p hp.1)))
        (show ArgOf θ (cis θ) from ⟨right_ne_zero_of_mul_eq_one hcis, by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]; simp⟩)
      convert h1 using 1
      rw [dslope_of_ne _ (hPne p hp).symm, slope_def_field, hFψ hp.1.1, hFψ hp.1.2]
      show _ = ((f p.2 - b) * cis (-θ) - (f p.1 - b) * cis (-θ)) / (p.2 - p.1) * cis θ
      have h2 : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (hPne p hp).symm
      field_simp
      linear_combination (-(f p.2 - f p.1)) * hcis
  have hk0 : (k : ℝ) = 0 := by
    have h1 := hk _ hp0
    have hδr : (δ : ℝ) / 2 < r := by
      have h2 := (hJ (x + δ/2) (hsub hp0.1.2.1)).2
      linarith
    simp only at h1
    rw [hθ x hx (x + δ/2) ⟨by linarith, by linarith⟩ (by linarith)] at h1
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hpos _ hp0.1.1.1 _ hp0.1.2.1))
    have h3 : fullTurn * (k : ℝ) = -(dslope F (x : ℂ) ((x + δ/2 : ℝ) : ℂ)).arg := by linarith
    have h4 : |fullTurn * (k : ℝ)| < π / 2 := by rw [h3, abs_neg]; exact h2
    unfold fullTurn at h4
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h4
    have h5 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
    have h6 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [h6]; simp
  -- the values inside
  have hin : ∀ z ∈ ball (x : ℂ) δ ∩ H, α z = (dslope F z z).arg + θ := by
    intro z hz
    have hzC : z ∈ C := ⟨hz.1, subset_closure hz.2⟩
    have hw : Tendsto (fun ε : ℝ => (z, z + ε)) (𝓝[>] 0) (𝓝 (z, z)) := by
      have : Continuous fun ε : ℝ => (z, z + (ε : ℂ)) := by fun_prop
      have h1 := this.tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hoff : ∀ᶠ ε : ℝ in 𝓝[>] 0, (z, z + (ε : ℂ)) ∈ P := by
      have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, z + (ε : ℂ) ∈ ball (x : ℂ) δ := by
        have : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝[>] 0) (𝓝 z) := (continuous_snd.tendsto _).comp hw
        exact this.eventually (isOpen_ball.mem_nhds hz.1)
      filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3
      refine ⟨⟨hzC, h2, mem_cl.2 ?_⟩, ?_⟩
      · have : 0 < z.im := hz.2
        simpa using this.le
      · simpa using h3
    have l1 := (hα z hz.2).comp (tendsto_nhdsWithin_iff.2 ⟨hw, hoff.mono fun ε h => hPne _ h⟩)
    have l2 : Tendsto (fun ε : ℝ => (dslope F z (z + ε)).arg + θ) (𝓝[>] 0) (𝓝 ((dslope F z z).arg + θ)) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => dslope F p.1 p.2) (z, z) :=
        hds.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hsub hz.1, hsub hz.1⟩)
      exact (((Complex.continuousAt_arg (hslit (z, z) ⟨hzC, hzC⟩)).tendsto.comp (h1.tendsto.comp hw))).add_const θ
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [hoff] with ε h1
    have := hk _ h1
    rw [hk0, mul_zero, add_zero] at this
    exact this.symm
  have hlim : Tendsto (fun z => (dslope F z z).arg + θ) (𝓝[H] (x : ℂ)) (𝓝 θ) := by
    have h1 : ContinuousAt (fun z : ℂ => dslope F z z) (x : ℂ) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => dslope F p.1 p.2) (f := fun z : ℂ => (z, z)) hds1 (by fun_prop)
    have h2 := ((Complex.continuousAt_arg (x := dslope F (x:ℂ) (x:ℂ)) (by rw [hd0]; exact Or.inl (by simpa using hd))).tendsto.comp h1.tendsto).add_const θ
    rw [hd0, Complex.arg_ofReal_of_nonneg hd.le, zero_add] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hδ0)] with z h1 h2
  exact (hin z ⟨h2, h1⟩).symm

end IGBlueprint.Lib.N79_1RulWal
