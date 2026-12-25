import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N21_3CenterChart

/-!
# Complete lines, bounded components: the boundary values of the mean on a bank

Let `G = j (f - z)`, where `f` is a chart of the complement near a point of an arc of the line and
`j` the exterior map of the line at a time `s`.  `G` maps a half disc into the unit disc and tends
to the circle on the diameter, so it extends by reflection (`reflect_unit`).  With this extension
the mean minus `σ` times the argument of `f'` has a constant boundary value on the diameter
(`bank_value`), and two such points never have the same value of `G` (`reflect_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace IGBlueprint.Lib.G19

open IGBlueprint IGBlueprint.Lib.N21_3

theorem isOpen_halfDisk (r : ℝ) : IsOpen (halfDisk r) :=
  (isOpen_lt continuous_const continuous_im).inter isOpen_ball

theorem convex_halfDisk (r : ℝ) : Convex ℝ (halfDisk r) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball 0 r)

/-- A map into the disc which tends to the circle on the diameter extends by reflection. -/
theorem reflect_unit {G : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ G (halfDisk R))
    (h0 : ∀ w ∈ halfDisk R, G w ≠ 0) (h1 : ∀ w ∈ halfDisk R, ‖G w‖ < 1)
    (hi : InjOn G (halfDisk R))
    (hb : ∀ y ∈ Ioo (-R) R, Tendsto (fun w => ‖G w‖) (𝓝[halfDisk R] (y : ℂ)) (𝓝 1)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ Φ : ℂ → ℂ, ∃ l : ℂ, ‖l‖ = 1 ∧ DifferentiableOn ℂ Φ (ball 0 r) ∧
      (∀ w ∈ halfDisk r, G w = l * Complex.exp (Φ w)) ∧
      (∀ t : ℝ, |t| < r → (Φ t).re = 0) ∧
      (∀ t : ℝ, |t| < r → 0 < (deriv Φ t).im) := by
  set v : ℂ → ℝ := fun w => Real.log ‖G w‖ with hv
  have hvh : Harmonic (halfDisk R) v := fun w hw =>
    (hd.analyticAt ((isOpen_halfDisk R).mem_nhds hw)).harmonicAt_log_norm (h0 w hw)
  have hv0 : ∀ y ∈ Ioo (-R) R, Tendsto v (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
    intro y hy
    have hy' : (y : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hy.1, hy.2⟩
    have hf : 𝓝[IGBlueprint.H] (y : ℂ) = 𝓝[halfDisk R] (y : ℂ) :=
      (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy'))).symm
    rw [hf]
    have := (hb y hy).log one_ne_zero
    rwa [Real.log_one] at this
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  obtain ⟨U, hU, hUv, hodd⟩ := Lib.N30_4Fin.odd_of_tendsto hvh hv0 hR2
  obtain ⟨Φ, hΦa, hΦU⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hU
  have hΦd : DifferentiableOn ℂ Φ (ball 0 (R / 2)) := fun w hw =>
    (hΦa w hw).differentiableAt.differentiableWithinAt
  have hsub : halfDisk (R / 2) ⊆ halfDisk R := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hsubb : halfDisk (R / 2) ⊆ ball 0 (R / 2) := inter_subset_right
  have hre : ∀ w ∈ halfDisk (R / 2), (Φ w).re = Real.log ‖G w‖ := fun w hw =>
    (hΦU (hsubb hw)).trans (hUv hw)
  -- the constant of modulus one
  set k : ℂ → ℂ := fun w => G w * Complex.exp (-Φ w) with hk
  have hk1 : ∀ w ∈ halfDisk (R / 2), ‖k w‖ = 1 := by
    intro w hw
    have hpos : 0 < ‖G w‖ := norm_pos_iff.2 (h0 w (hsub hw))
    rw [hk]
    simp only [norm_mul, Complex.norm_exp, neg_re]
    rw [hre w hw, Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
  have hkd : DifferentiableOn ℂ k (halfDisk (R / 2)) :=
    (hd.mono hsub).mul (hΦd.mono hsubb).neg.cexp
  have hw0 : (R / 4 : ℝ) * I ∈ halfDisk (R / 2) := by
    refine ⟨?_, ?_⟩
    · show 0 < (((R / 4 : ℝ) : ℂ) * I).im
      simp; linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
  have hkc : EqOn k (Function.const ℂ (k ((R / 4 : ℝ) * I))) (halfDisk (R / 2)) := by
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_halfDisk _).isPreconnected
      (isOpen_halfDisk _) hkd hw0 (fun w hw => ?_)
    show ‖k w‖ ≤ ‖k ((R / 4 : ℝ) * I)‖
    rw [hk1 w hw, hk1 _ hw0]
  set l : ℂ := k ((R / 4 : ℝ) * I) with hl
  have hl1 : ‖l‖ = 1 := hk1 _ hw0
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl1]; exact one_ne_zero)
  have hG : ∀ w ∈ halfDisk (R / 2), G w = l * Complex.exp (Φ w) := by
    intro w hw
    have : G w * Complex.exp (-Φ w) = l := hkc hw
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  -- odd reflection of `Φ`
  have hstar : ∀ w ∈ ball (0 : ℂ) (R / 2), (starRingEnd ℂ) w ∈ ball (0 : ℂ) (R / 2) := by
    intro w hw; rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  have hreal : ∀ t : ℝ, |t| < R / 2 → (t : ℂ) ∈ ball (0 : ℂ) (R / 2) := fun t ht => by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hUre : ∀ t : ℝ, |t| < R / 2 → (Φ t).re = 0 := by
    intro t ht
    have h2 := hodd t (hreal t ht)
    have h3 : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [h3] at h2
    have h4 : (Φ t).re = U t := hΦU (hreal t ht)
    linarith
  set Ψ : ℂ → ℂ := fun w => -(starRingEnd ℂ) (Φ ((starRingEnd ℂ) w)) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 (R / 2)) := by
    intro w hw
    have h2 := (hΦa _ (hstar w hw)).differentiableAt.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.neg.differentiableWithinAt
  have hΨre : ∀ w ∈ ball (0 : ℂ) (R / 2), (Ψ w).re = (Φ w).re := by
    intro w hw
    have h2 : U (star w) = -U w := hodd w hw
    have h3 : (Φ w).re = U w := hΦU hw
    have h4 : (Φ (star w)).re = U (star w) := hΦU (hstar w hw)
    show -((starRingEnd ℂ) (Φ (star w))).re = (Φ w).re
    rw [Complex.conj_re, h4, h2, h3, neg_neg]
  have hΨΦ : ∀ w ∈ ball (0 : ℂ) (R / 2), Ψ w = Φ w := by
    set q : ℂ → ℂ := fun w => Complex.exp (Ψ w - Φ w) with hq
    have hqd : DifferentiableOn ℂ q (ball 0 (R / 2)) := (hΨd.sub hΦd).cexp
    have hq1 : ∀ w ∈ ball (0 : ℂ) (R / 2), ‖q w‖ = 1 := by
      intro w hw
      rw [hq]; simp only [Complex.norm_exp, sub_re, hΨre w hw, sub_self, Real.exp_zero]
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by linarith)
    have hqc : EqOn q (Function.const ℂ (q 0)) (ball 0 (R / 2)) := by
      refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
        isOpen_ball hqd h00 (fun w hw => ?_)
      show ‖q w‖ ≤ ‖q 0‖
      rw [hq1 w hw, hq1 _ h00]
    have hΨ0 : Ψ 0 = Φ 0 := by
      have h2 : (Φ 0).re = 0 := by simpa using hUre 0 (by rw [abs_zero]; linarith)
      show -(starRingEnd ℂ) (Φ ((starRingEnd ℂ) 0)) = Φ 0
      rw [map_zero]
      exact Complex.ext (by simp [h2]) (by simp)
    have hderiv : ∀ w ∈ ball (0 : ℂ) (R / 2), deriv (fun z => Ψ z - Φ z) w = 0 := by
      intro w hw
      have h2 : deriv q w = 0 := by
        have h3 : q =ᶠ[𝓝 w] fun _ => q 0 := by
          filter_upwards [isOpen_ball.mem_nhds hw] with z hz using hqc hz
        rw [h3.deriv_eq, deriv_const]
      have h4 : DifferentiableAt ℂ (fun z => Ψ z - Φ z) w :=
        (hΨd.differentiableAt (isOpen_ball.mem_nhds hw)).sub
          (hΦd.differentiableAt (isOpen_ball.mem_nhds hw))
      have h5 := (h4.hasDerivAt.cexp).deriv
      rw [show (fun z => Complex.exp (Ψ z - Φ z)) = q from rfl, h2] at h5
      exact (mul_eq_zero.1 h5.symm).resolve_left (Complex.exp_ne_zero _)
    intro w hw
    have h6 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (R / 2)).isPreconnected
      (hΨd.sub hΦd) hderiv hw h00
    simp only [Pi.sub_apply, hΨ0, sub_self] at h6
    exact sub_eq_zero.1 h6
  -- the extension is injective
  set E : ℂ → ℂ := fun w => l * Complex.exp (Φ w) with hE
  have hEd : DifferentiableOn ℂ E (ball 0 (R / 2)) := hΦd.cexp.const_mul l
  have hEn : ∀ w ∈ ball (0 : ℂ) (R / 2), ‖E w‖ = Real.exp (Φ w).re := by
    intro w _; rw [hE]; simp only [norm_mul, hl1, one_mul, Complex.norm_exp]
  have hup : ∀ w ∈ ball (0 : ℂ) (R / 2), 0 < w.im → ‖E w‖ < 1 := by
    intro w hw hwi
    have hw' : w ∈ halfDisk (R / 2) := ⟨hwi, hw⟩
    have : E w = G w := (hG w hw').symm
    rw [this]; exact h1 w (hsub hw')
  have hrefl : ∀ w ∈ ball (0 : ℂ) (R / 2), (Φ ((starRingEnd ℂ) w)).re = -(Φ w).re := by
    intro w hw
    have h2 := congrArg Complex.re (hΨΦ w hw)
    simp only [hΨ, neg_re, Complex.conj_re] at h2
    linarith
  have hlow : ∀ w ∈ ball (0 : ℂ) (R / 2), w.im < 0 → 1 < ‖E w‖ := by
    intro w hw hwi
    have h2 := hup _ (hstar w hw) (by rw [Complex.conj_im]; linarith)
    rw [hEn _ (hstar w hw), hrefl w hw, Real.exp_lt_one_iff] at h2
    rw [hEn w hw, Real.one_lt_exp_iff]
    linarith
  have hinjL : ∀ a ∈ ball (0 : ℂ) (R / 2), ∀ b ∈ ball (0 : ℂ) (R / 2), 0 < a.im → 0 < b.im →
      E a = E b → a = b := by
    intro a ha b hb' hai hbi h
    have ha' : a ∈ halfDisk (R / 2) := ⟨hai, ha⟩
    have hb'' : b ∈ halfDisk (R / 2) := ⟨hbi, hb'⟩
    refine hi (hsub ha') (hsub hb'') ?_
    rw [hG a ha', hG b hb'']; exact h
  have hΨexp : ∀ w ∈ ball (0 : ℂ) (R / 2), Complex.exp (Φ ((starRingEnd ℂ) w))
      = (starRingEnd ℂ) (Complex.exp (-Φ w)) := by
    intro w hw
    have h2 := congrArg (starRingEnd ℂ) (hΨΦ w hw)
    simp only [hΨ, map_neg, Complex.conj_conj] at h2
    rw [← Complex.exp_conj, map_neg, ← h2, neg_neg]
  have hinj : InjOn E (ball 0 (R / 2)) := by
    have hoff : ∀ a ∈ ball (0 : ℂ) (R / 2), ∀ b ∈ ball (0 : ℂ) (R / 2), ‖E a‖ ≠ 1 →
        E a = E b → a = b := by
      intro a ha b hb' hne h
      have hbne : ‖E b‖ ≠ 1 := h ▸ hne
      have him : ∀ c ∈ ball (0 : ℂ) (R / 2), ‖E c‖ ≠ 1 → 0 < c.im ∨ c.im < 0 := by
        intro c hc hcn
        rcases lt_trichotomy c.im 0 with h2 | h2 | h2
        · exact Or.inr h2
        · have h3 : c = ((c.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
          have h4 : |c.re| < R / 2 :=
            lt_of_le_of_lt (Complex.abs_re_le_norm c) (mem_ball_zero_iff.1 hc)
          exact absurd (by rw [hEn c hc, h3, hUre _ h4, Real.exp_zero]) hcn
        · exact Or.inl h2
      rcases him a ha hne with hai | hai <;> rcases him b hb' hbne with hbi | hbi
      · exact hinjL a ha b hb' hai hbi h
      · exact absurd (congrArg norm h) (((hup a ha hai).trans (hlow b hb' hbi)).ne)
      · exact absurd (congrArg norm h) (((hup b hb' hbi).trans (hlow a ha hai)).ne')
      · have h2 : E ((starRingEnd ℂ) a) = E ((starRingEnd ℂ) b) := by
          have h3 : Complex.exp (Φ a) = Complex.exp (Φ b) := mul_left_cancel₀ hl0 h
          simp only [hE]
          rw [hΨexp a ha, hΨexp b hb', Complex.exp_neg, Complex.exp_neg, h3]
        have h4 := hinjL _ (hstar a ha) _ (hstar b hb') (by rw [Complex.conj_im]; linarith)
          (by rw [Complex.conj_im]; linarith) h2
        exact (starRingEnd ℂ).injective h4
    intro a ha b hb' h
    by_contra hab
    obtain ⟨A, B, hAo, hBo, haA, hbB, hAB⟩ := t2_separation hab
    have hopen : ∀ c ∈ ball (0 : ℂ) (R / 2), ∀ C : Set ℂ, IsOpen C → c ∈ C →
        E '' (C ∩ ball 0 (R / 2)) ∈ 𝓝 (E c) := by
      intro c hc C hC hcC
      have han : AnalyticAt ℂ E c := hEd.analyticAt (isOpen_ball.mem_nhds hc)
      rcases han.eventually_constant_or_nhds_le_map_nhds with hcon | hmap
      · -- impossible: `E` is not constant
        exfalso
        have h2 : AnalyticOnNhd ℂ E (ball 0 (R / 2)) := hEd.analyticOnNhd isOpen_ball
        have h3 : EqOn E (fun _ => E c) (ball 0 (R / 2)) :=
          h2.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
            (convex_ball _ _).isPreconnected hc hcon
        have hw1 : (R / 4 : ℝ) * I ∈ ball (0 : ℂ) (R / 2) := hw0.2
        have hw2 : (R / 8 : ℝ) * I ∈ halfDisk (R / 2) := by
          refine ⟨?_, ?_⟩
          · show 0 < (((R / 8 : ℝ) : ℂ) * I).im
            simp; linarith
          · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by linarith)]
            linarith
        have h4 := hinjL _ hw1 _ hw2.2 hw0.1 hw2.1 ((h3 hw1).trans (h3 hw2.2).symm)
        have h5 := congrArg Complex.im h4
        simp at h5
        linarith
      · exact hmap (image_mem_map (inter_mem (hC.mem_nhds hcC) (isOpen_ball.mem_nhds hc)))
    have hN : E '' (A ∩ ball 0 (R / 2)) ∩ E '' (B ∩ ball 0 (R / 2)) ∈ 𝓝 (E a) :=
      inter_mem (hopen a ha A hAo haA) (h ▸ hopen b hb' B hBo hbB)
    obtain ⟨q, hq, hqn⟩ : ∃ q, q ∈ E '' (A ∩ ball 0 (R / 2)) ∩ E '' (B ∩ ball 0 (R / 2)) ∧
        ‖q‖ ≠ 1 := by
      by_contra hcon
      push Not at hcon
      have hsph : sphere (0 : ℂ) 1 ∈ 𝓝 (E a) := by
        refine mem_of_superset hN (fun q hq => ?_)
        rw [mem_sphere_zero_iff_norm]; exact hcon q hq
      have h2 : E a ∈ interior (sphere (0 : ℂ) 1) := mem_interior_iff_mem_nhds.2 hsph
      rw [interior_sphere (0 : ℂ) one_ne_zero] at h2
      exact h2
    obtain ⟨⟨a', ⟨ha'A, ha'⟩, hqa⟩, ⟨b', ⟨hb'B, hb''⟩, hqb⟩⟩ := hq
    have h3 := hoff a' ha' b' hb'' (by rw [hqa]; exact hqn) (hqa.trans hqb.symm)
    exact Set.disjoint_left.1 hAB ha'A (h3 ▸ hb'B)
  -- the derivative on the diameter
  have hdne : ∀ w ∈ ball (0 : ℂ) (R / 2), deriv Φ w ≠ 0 := by
    intro w hw h
    have h2 := Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_ball hEd hinj hw
    have h3 : HasDerivAt E (l * (Complex.exp (Φ w) * deriv Φ w)) w :=
      ((hΦd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.cexp).const_mul l
    rw [h3.deriv, h, mul_zero, mul_zero] at h2
    exact h2 rfl
  refine ⟨R / 2, by linarith, by linarith, Φ, l, hl1, hΦd, hG, hUre, fun t ht => ?_⟩
  have htb := hreal t ht
  have hD : HasDerivAt Φ (deriv Φ t) (t : ℂ) :=
    (hΦd.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt
  have hre0 : (deriv Φ t).re = 0 := by
    have h2 : HasDerivAt (fun x : ℝ => (Φ x).re) (deriv Φ t).re t := hD.real_of_complex
    have h3 : (fun x : ℝ => (Φ x).re) =ᶠ[𝓝 t] fun _ => 0 := by
      have h4 : ∀ᶠ x : ℝ in 𝓝 t, |x| < R / 2 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds ht
      filter_upwards [h4] with x hx using hUre x hx
    exact h2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h3)
  have him0 : 0 ≤ (deriv Φ t).im := by
    have h2 : HasDerivAt (fun y : ℝ => (t : ℂ) + (y : ℂ) * I) I 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).const_add (t : ℂ)
      simpa using h
    have h3 : HasDerivAt (fun y : ℝ => Φ ((t : ℂ) + (y : ℂ) * I)) (deriv Φ t * I) 0 := by
      have hD' : HasDerivAt Φ (deriv Φ t) ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using hD
      exact hD'.comp (0 : ℝ) h2
    have h4 : HasDerivAt (fun y : ℝ => (Φ ((t : ℂ) + (y : ℂ) * I)).re) (-(deriv Φ t).im) 0 := by
      have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
      simpa [Function.comp_def] using h
    have h5 : Tendsto (slope (fun y : ℝ => (Φ ((t : ℂ) + (y : ℂ) * I)).re) 0) (𝓝[>] 0)
        (𝓝 (-(deriv Φ t).im)) :=
      (hasDerivAt_iff_tendsto_slope.1 h4).mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
    have h6 : ∀ᶠ y : ℝ in 𝓝[>] 0, slope (fun y : ℝ => (Φ ((t : ℂ) + (y : ℂ) * I)).re) 0 y ≤ 0 := by
      have h7 : ∀ᶠ y : ℝ in 𝓝 0, (t : ℂ) + (y : ℂ) * I ∈ ball (0 : ℂ) (R / 2) := by
        have hc : Continuous fun y : ℝ => (t : ℂ) + (y : ℂ) * I := by fun_prop
        exact hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using htb))
      filter_upwards [nhdsWithin_le_nhds h7, self_mem_nhdsWithin] with y hy hy0
      have hyi : 0 < ((t : ℂ) + (y : ℂ) * I).im := by simpa using hy0
      have h8 := hup _ hy hyi
      rw [hEn _ hy, Real.exp_lt_one_iff] at h8
      have h9 : (Φ ((t : ℂ) + ((0 : ℝ) : ℂ) * I)).re = 0 := by simpa using hUre t ht
      rw [slope_def_field, h9, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg h8.le (le_of_lt hy0)
    have := le_of_tendsto h5 h6
    linarith
  have hne := hdne _ htb
  rcases him0.lt_or_eq with h | h
  · exact h
  · exact absurd (Complex.ext (by simp [hre0]) (by simp [← h])) hne

/-- Two reflected pieces of an injective map never take the same value on their diameters. -/
theorem reflect_unique {G : ℂ → ℂ} {W : Set ℂ} (hi : InjOn G W) {x₁ x₂ r : ℝ} (hr : 0 < r)
    {Φ₁ Φ₂ : ℂ → ℂ} {l₁ l₂ : ℂ} (hl₁ : ‖l₁‖ = 1) (hl₂ : ‖l₂‖ = 1)
    (hd₁ : DifferentiableOn ℂ Φ₁ (ball 0 r)) (hd₂ : DifferentiableOn ℂ Φ₂ (ball 0 r))
    (hW₁ : ∀ w ∈ halfDisk r, (x₁ : ℂ) + w ∈ W) (hW₂ : ∀ w ∈ halfDisk r, (x₂ : ℂ) + w ∈ W)
    (hG₁ : ∀ w ∈ halfDisk r, G (x₁ + w) = l₁ * Complex.exp (Φ₁ w))
    (hG₂ : ∀ w ∈ halfDisk r, G (x₂ + w) = l₂ * Complex.exp (Φ₂ w))
    (hre₁ : ∀ t : ℝ, |t| < r → (Φ₁ t).re = 0) (hre₂ : ∀ t : ℝ, |t| < r → (Φ₂ t).re = 0)
    (him₁ : 0 < (deriv Φ₁ 0).im) (him₂ : 0 < (deriv Φ₂ 0).im)
    (he : l₁ * Complex.exp (Φ₁ 0) = l₂ * Complex.exp (Φ₂ 0)) : x₁ = x₂ := by
  by_contra hne
  set ρ : ℝ := min r (|x₁ - x₂| / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hr (by have := abs_pos.2 (sub_ne_zero.2 hne); linarith)
  -- each piece covers a relative neighbourhood of the value in the disc
  have key : ∀ (Φ : ℂ → ℂ) (l : ℂ), ‖l‖ = 1 → DifferentiableOn ℂ Φ (ball 0 r) →
      (∀ t : ℝ, |t| < r → (Φ t).re = 0) → 0 < (deriv Φ 0).im →
      ∀ᶠ q in 𝓝 (l * Complex.exp (Φ 0)), ‖q‖ < 1 → ∃ w ∈ halfDisk ρ, l * Complex.exp (Φ w) = q := by
    intro Φ l hl hd hre him
    set E : ℂ → ℂ := fun w => l * Complex.exp (Φ w) with hE
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
    have han : AnalyticAt ℂ E 0 :=
      (hd.cexp.const_mul l).analyticAt (isOpen_ball.mem_nhds h00)
    have hD : HasDerivAt E (l * (Complex.exp (Φ 0) * deriv Φ 0)) 0 :=
      ((hd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt.cexp).const_mul l
    have hD0 : deriv E 0 ≠ 0 := by
      rw [hD.deriv]
      refine mul_ne_zero hl0 (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      intro h; rw [h] at him; simp at him
    have hmap : 𝓝 (E 0) ≤ map E (𝓝 0) := by
      rcases han.eventually_constant_or_nhds_le_map_nhds with hcon | hmap
      · exfalso
        have h2 : E =ᶠ[𝓝 0] fun _ => E 0 := hcon
        exact hD0 (by rw [h2.deriv_eq, deriv_const])
      · exact hmap
    -- points near `0` mapped into the disc lie above the diameter
    have hsign : ∀ᶠ w : ℂ in 𝓝 0, ‖E w‖ < 1 → 0 < w.im := by
      have hdc : ContinuousAt (deriv Φ) 0 :=
        ((hd.analyticOnNhd isOpen_ball).deriv _ h00).continuousAt
      have h2 : ∀ᶠ w : ℂ in 𝓝 0, 0 < (deriv Φ w).im ∧ w ∈ ball (0 : ℂ) r :=
        ((Complex.continuous_im.continuousAt.comp hdc).eventually (lt_mem_nhds him)).and
          (isOpen_ball.mem_nhds h00)
      obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
      filter_upwards [ball_mem_nhds (0 : ℂ) hε] with w hw hlt
      by_contra hwi
      push Not at hwi
      have hwn : ‖w‖ < ε := mem_ball_zero_iff.1 hw
      have hre' : |w.re| < r := by
        have h4 : (w.re : ℂ) ∈ ball (0 : ℂ) ε := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact lt_of_le_of_lt (Complex.abs_re_le_norm w) hwn
        have h5 := (h3 _ h4).2
        rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h5
      have hseg : ∀ y ∈ Icc w.im 0, (w.re : ℂ) + (y : ℂ) * I ∈ ball (0 : ℂ) ε := by
        intro y hy
        rw [mem_ball_zero_iff]
        refine lt_of_le_of_lt ?_ hwn
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp
        nlinarith [hy.1, hy.2]
      have hder : ∀ y ∈ Icc w.im 0, HasDerivAt (fun y : ℝ => (Φ ((w.re : ℂ) + (y : ℂ) * I)).re)
          (-(deriv Φ ((w.re : ℂ) + (y : ℂ) * I)).im) y := by
        intro y hy
        have h6 : HasDerivAt (fun y : ℝ => (w.re : ℂ) + (y : ℂ) * I) I y := by
          have h := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (w.re : ℂ)
          simpa using h
        have h7 := (h3 _ (hseg y hy)).2
        have h8 := ((hd.differentiableAt (isOpen_ball.mem_nhds h7)).hasDerivAt).comp y h6
        have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h8)
        simpa [Function.comp_def] using h
      have hanti : AntitoneOn (fun y : ℝ => (Φ ((w.re : ℂ) + (y : ℂ) * I)).re) (Icc w.im 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hder y (interior_subset hy)).differentiableAt.differentiableWithinAt)
          (fun y hy => ?_)
        rw [(hder y (interior_subset hy)).deriv]
        have := (h3 _ (hseg y (interior_subset hy))).1
        linarith
      have h9 := hanti (left_mem_Icc.2 hwi) (right_mem_Icc.2 hwi) hwi
      have h10 : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      have h11 : (w.re : ℂ) + ((0 : ℝ) : ℂ) * I = (w.re : ℂ) := by simp
      simp only [h10, h11, hre _ hre'] at h9
      rw [hE] at hlt
      simp only [norm_mul, hl, one_mul, Complex.norm_exp, Real.exp_lt_one_iff] at hlt
      linarith
    have h12 := hmap (image_mem_map (inter_mem (ball_mem_nhds (0 : ℂ) hρ0) hsign))
    refine mem_of_superset h12 ?_
    rintro q ⟨w, ⟨hwρ, hws⟩, rfl⟩ hq
    exact ⟨w, ⟨hws hq, hwρ⟩, rfl⟩
  have h1 := key Φ₁ l₁ hl₁ hd₁ hre₁ him₁
  have h2 := key Φ₂ l₂ hl₂ hd₂ hre₂ him₂
  rw [← he] at h2
  set e := l₁ * Complex.exp (Φ₁ 0) with he'
  have hen : ‖e‖ = 1 := by
    rw [he', norm_mul, hl₁, one_mul, Complex.norm_exp,
      show (Φ₁ 0).re = 0 by simpa using hre₁ 0 (by rwa [abs_zero]), Real.exp_zero]
  -- a point of the disc near `e`
  have hq : ∀ᶠ s : ℝ in 𝓝[<] 1, ‖(s : ℂ) * e‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs hs0
    rw [norm_mul, hen, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hs
  have ht : Tendsto (fun s : ℝ => (s : ℂ) * e) (𝓝[<] 1) (𝓝 e) := by
    have hc : Continuous fun s : ℝ => (s : ℂ) * e := by fun_prop
    have := hc.tendsto 1
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs1, hs2⟩ := (hq.and ((ht.eventually h1).and (ht.eventually h2))).exists
  obtain ⟨w₁, hw₁, e₁⟩ := hs1 hs
  obtain ⟨w₂, hw₂, e₂⟩ := hs2 hs
  have hsubρ : halfDisk ρ ⊆ halfDisk r := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have h3 := hi (hW₁ _ (hsubρ hw₁)) (hW₂ _ (hsubρ hw₂))
    (by rw [hG₁ _ (hsubρ hw₁), hG₂ _ (hsubρ hw₂), e₁, e₂])
  have h4 : ((x₁ - x₂ : ℝ) : ℂ) = w₂ - w₁ := by
    push_cast; linear_combination h3
  have h5 : |x₁ - x₂| < ρ + ρ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h4]
    exact lt_of_le_of_lt (norm_sub_le _ _)
      (add_lt_add (mem_ball_zero_iff.1 hw₂.2) (mem_ball_zero_iff.1 hw₁.2))
  have h6 : ρ ≤ |x₁ - x₂| / 2 := min_le_right _ _
  linarith

theorem re_lt_one_of_norm {z : ℂ} (hn : ‖z‖ = 1) (h1 : z ≠ 1) : z.re < 1 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
  refine lt_of_le_of_ne ((Complex.re_le_norm _).trans hn.le) (fun h3 => h1 ?_)
  have h4 : z.im = 0 := by
    have : z.im * z.im = 0 := by rw [h3] at hsq; linarith
    exact mul_self_eq_zero.1 this
  exact Complex.ext (by simpa using h3) (by simpa using h4)

/-- The derivative in the real direction of `arg (1 - ζ)` for `ζ` on the circle turning at
speed `τ`. -/
theorem hasDerivAt_arg_one_sub {ζ : ℝ → ℂ} {τ t : ℝ} (h : HasDerivAt ζ (ζ t * (τ * I)) t)
    (hn : ‖ζ t‖ = 1) (h1 : ζ t ≠ 1) : HasDerivAt (fun x => (1 - ζ x).arg) (τ / 2) t := by
  have hsq : (ζ t).re * (ζ t).re + (ζ t).im * (ζ t).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
  have hre : (ζ t).re < 1 := re_lt_one_of_norm hn h1
  have hs : 1 - ζ t ∈ slitPlane := Or.inl (by simp; linarith)
  have h2 := (h.const_sub 1).clog_real hs
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
  have e1 : (fun x => (1 - ζ x).arg) = Complex.imCLM ∘ fun x => Complex.log (1 - ζ x) := by
    funext x; simp [Complex.log_im]
  rw [e1]
  refine h3.congr_deriv ?_
  have h0 : 1 - ζ t ≠ 0 := slitPlane_ne_zero hs
  have hN : Complex.normSq (1 - ζ t) = 2 * (1 - (ζ t).re) := by
    rw [Complex.normSq_apply]; simp; nlinarith
  have hN0 : (2 * (1 - (ζ t).re)) ≠ 0 := by
    have : 0 < 1 - (ζ t).re := by linarith
    positivity
  simp only [Complex.imCLM_apply, Complex.div_im, hN, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← sub_div, div_mul_eq_mul_div, div_eq_iff hN0]
  linear_combination (2 * τ) * hsq

/-- **The boundary value of the mean minus `σ arg f'` is constant along a bank.** -/
theorem bank_value {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (p : Seed) (ha : p.a = 2 * p.σ) (hb0 : p.b = 0) (hσ : p.σ = (2 + p.ρ) / (2 * Real.sqrt p.q))
    {z : ℂ} {f : ℂ → ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hfd : DifferentiableOn ℂ f (halfDisk R)) (hfi : InjOn f (halfDisk R))
    (hm : ∀ w ∈ halfDisk R, f w - z ∈ e.exterior s)
    {a : ℂ → ℝ} (hac : ContinuousOn a (halfDisk R))
    (had : ∀ w ∈ halfDisk R, deriv f w = ‖deriv f w‖ * Complex.exp (a w * I))
    {Φ : ℂ → ℂ} {l : ℂ} (hl : ‖l‖ = 1) (hΦ : DifferentiableOn ℂ Φ (ball 0 r))
    (hG : ∀ w ∈ halfDisk r, e.jCoord s (f w - z) = l * Complex.exp (Φ w))
    (hre : ∀ t : ℝ, |t| < r → (Φ t).re = 0) (him : ∀ t : ℝ, |t| < r → 0 < (deriv Φ t).im)
    (h1 : l * Complex.exp (Φ 0) * cis (-(e.lifted p.ρ s).w) ≠ 1)
    (h2 : ∀ i, l * Complex.exp (Φ 0) * cis (-(e.lifted p.ρ s).v i) ≠ 1) :
    ∃ ε > 0, ∃ c : ℝ, ∀ t : ℝ, |t| < ε →
      Tendsto (fun w => e.mean p s (f w - z) - p.σ * a w) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 c) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hsubR : halfDisk r ⊆ halfDisk R := inter_subset_inter_right _ (ball_subset_ball hrR)
  set ζ₁ : ℂ → ℂ := fun w => l * Complex.exp (Φ w) * cis (-(e.lifted p.ρ s).w) with hζ₁
  set ζ₂ : ℂ → ℂ := fun w => l * Complex.exp (Φ w) * cis (-(-e.V s)) with hζ₂
  have h2' : ζ₂ 0 ≠ 1 := h2 ⟨0, Nat.one_pos⟩
  have h1' : ζ₁ 0 ≠ 1 := h1
  have hΦ0 : ContinuousAt Φ 0 := (hΦ.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have hc1 : ContinuousAt ζ₁ 0 := (hΦ0.cexp.const_mul l).mul_const _
  have hc2 : ContinuousAt ζ₂ 0 := (hΦ0.cexp.const_mul l).mul_const _
  have hdc : ContinuousAt (deriv Φ) 0 := ((hΦ.analyticOnNhd isOpen_ball).deriv _ h00).continuousAt
  have him0 : 0 < (deriv Φ 0).im := by simpa using him 0 (by rwa [abs_zero])
  have hn0 : ∀ u : ℝ, ‖l * Complex.exp (Φ 0) * cis u‖ = 1 := by
    intro u
    rw [norm_mul, norm_mul, hl, one_mul, Complex.norm_exp,
      show (Φ 0).re = 0 by simpa using hre 0 (by rwa [abs_zero]), Real.exp_zero, one_mul, cis,
      Complex.norm_exp_ofReal_mul_I]
  have r1 : (ζ₁ 0).re < 1 := re_lt_one_of_norm (hn0 _) h1'
  have r2 : (ζ₂ 0).re < 1 := re_lt_one_of_norm (hn0 _) h2'
  have hev : ∀ᶠ w : ℂ in 𝓝 0, (ζ₁ w).re < 1 ∧ (ζ₂ w).re < 1 ∧ 0 < (deriv Φ w).im ∧ w ∈ ball (0 : ℂ) r :=
    ((Complex.continuous_re.continuousAt.comp hc1).eventually (gt_mem_nhds r1)).and
      (((Complex.continuous_re.continuousAt.comp hc2).eventually (gt_mem_nhds r2)).and
      (((Complex.continuous_im.continuousAt.comp hdc).eventually (lt_mem_nhds him0)).and
        (isOpen_ball.mem_nhds h00)))
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set F : ℂ → ℝ := fun w =>
    p.C - ((e.lifted p.ρ s).w + (∑ i, (e.lifted p.ρ s).ρ i * (e.lifted p.ρ s).v i) / 2) /
        Real.sqrt p.q - 2 / Real.sqrt p.q * (1 - ζ₁ w).arg - p.ρ / Real.sqrt p.q * (1 - ζ₂ w).arg
      + p.σ * (Φ w).im - p.σ * (-I * deriv Φ w).arg with hF
  -- the mean is `F` plus a constant
  have hwn : ∀ w ∈ halfDisk r, ‖l * Complex.exp (Φ w)‖ = Real.exp (Φ w).re := fun w _ => by
    rw [norm_mul, hl, one_mul, Complex.norm_exp]
  have hQ := extLog_Q_spec hf
  have hL := extLog_L_spec hf
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQd
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLd
  have hsubε : halfDisk (min r ε) ⊆ halfDisk r := inter_subset_inter_right _
    (ball_subset_ball (min_le_left _ _))
  have hmem : ∀ w ∈ halfDisk (min r ε), w ∈ ball (0 : ℂ) ε := fun w hw =>
    ball_subset_ball (min_le_right _ _) hw.2
  set β : ℂ → ℂ := fun w => (Real.log ‖deriv f w‖ : ℂ) + a w * I with hβ
  have hf0 : ∀ w ∈ halfDisk R, deriv f w ≠ 0 := fun w hw =>
    Lib.N79_1Ring.deriv_ne_zero_of_injOn (isOpen_halfDisk R) hfd hfi hw
  have hβe : ∀ w ∈ halfDisk R, Complex.exp (β w) = deriv f w := by
    intro w hw
    have h3 : 0 < ‖deriv f w‖ := norm_pos_iff.2 (hf0 w hw)
    rw [hβ]
    simp only [Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log h3, ← had w hw]
  have hderivc : ContinuousOn (deriv f) (halfDisk R) :=
    (hfd.analyticOnNhd (isOpen_halfDisk R)).deriv.continuousOn
  have hβc : ContinuousOn β (halfDisk R) := by
    refine ContinuousOn.add ?_ ((continuous_ofReal.comp_continuousOn hac).mul continuousOn_const)
    exact continuous_ofReal.comp_continuousOn
      (hderivc.norm.log fun w hw => (norm_pos_iff.2 (hf0 w hw)).ne')
  set T : ℂ → ℂ := fun w =>
    2 * Q (f w - z) - L (f w - z) - Φ w + Complex.log (-I * deriv Φ w) - β w with hT
  have hzc : ContinuousOn (fun w => f w - z) (halfDisk (min r ε)) :=
    (hfd.continuousOn.mono (hsubε.trans hsubR)).sub continuousOn_const
  have hzm : MapsTo (fun w => f w - z) (halfDisk (min r ε)) (e.exterior s) := fun w hw =>
    hm w (hsubR (hsubε hw))
  have hslit : ∀ w ∈ halfDisk (min r ε), -I * deriv Φ w ∈ slitPlane := fun w hw =>
    Or.inl (by simpa using (hεp w (hmem w hw)).2.2.1)
  have hdΦc : ContinuousOn (deriv Φ) (halfDisk (min r ε)) :=
    (hΦ.analyticOnNhd isOpen_ball).deriv.continuousOn.mono (hsubε.trans inter_subset_right)
  have hTc : ContinuousOn T (halfDisk (min r ε)) := by
    refine ((((continuousOn_const.mul (hQ.1.continuousOn.comp hzc hzm)).sub
      (hL.1.continuousOn.comp hzc hzm)).sub
      (hΦ.continuousOn.mono (hsubε.trans inter_subset_right))).add
      ((continuousOn_const.mul hdΦc).clog hslit)).sub (hβc.mono (hsubε.trans hsubR))
  have hTe : ∀ w ∈ halfDisk (min r ε), Complex.exp (T w) = I * l / Real.exp s := by
    intro w hw
    have hwr := hsubε hw
    have hwR := hsubR hwr
    have hx := hm w hwR
    have hzw : f w - z ≠ 0 := by
      intro h
      have h4 : f w - z ∈ (e.trace s)ᶜ := fun h5 => unboundedComp_subset _ (hm w hwR) ⟨_, h5, rfl⟩
      exact h4 (by rw [h]; exact zero_mem_trace e s)
    have hD : HasDerivAt (fun y => e.jCoord s (f y - z))
        (deriv (e.jCoord s) (f w - z) * deriv f w) w := by
      have h3 := (hasDerivAt_jCoord hf hx).differentiableAt.hasDerivAt
      exact h3.comp w ((hfd.differentiableAt ((isOpen_halfDisk R).mem_nhds hwR)).hasDerivAt.sub_const z)
    have hD' : HasDerivAt (fun y => e.jCoord s (f y - z))
        (l * (Complex.exp (Φ w) * deriv Φ w)) w := by
      have h3 : HasDerivAt (fun y => l * Complex.exp (Φ y)) (l * (Complex.exp (Φ w) * deriv Φ w)) w :=
        ((hΦ.differentiableAt (isOpen_ball.mem_nhds hwr.2)).hasDerivAt.cexp).const_mul l
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_halfDisk r).mem_nhds hwr] with y hy using hG y hy
    have hj : deriv (e.jCoord s) (f w - z) * deriv f w = l * (Complex.exp (Φ w) * deriv Φ w) :=
      hD.unique hD'
    have hΦ' : deriv Φ w ≠ 0 := fun h => by
      have := (hεp w (hmem w hw)).2.2.1
      rw [h] at this; simp at this
    have hIΦ : -I * deriv Φ w ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hΦ'
    have hj' : deriv (e.jCoord s) (f w - z) = l * (Complex.exp (Φ w) * deriv Φ w) / deriv f w := by
      rw [eq_div_iff (hf0 w hwR)]; exact hj
    have hes : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
    have hf0w := hf0 w hwR
    have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
    have hexpΦ := Complex.exp_ne_zero (Φ w)
    simp only [hT]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_sub, two_mul, Complex.exp_add,
      hQ.2.2 _ hx, hL.2.2 _ hx, Complex.exp_log hIΦ, hβe w hwR, hG w hwr, hj']
    field_simp
  have hw0 : ((min r ε / 2 : ℝ) : ℂ) * I ∈ halfDisk (min r ε) := by
    have hm0 : 0 < min r ε := lt_min hr hε
    refine ⟨?_, ?_⟩
    · show 0 < (((min r ε / 2 : ℝ) : ℂ) * I).im
      rw [Complex.mul_I_im, Complex.ofReal_re]; linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
  set w₀ : ℂ := ((min r ε / 2 : ℝ) : ℂ) * I with hw₀
  have hTconst : ∀ w ∈ halfDisk (min r ε), T w = T w₀ := by
    have hn : ∀ w ∈ halfDisk (min r ε), ∃ n : ℤ, T w = T w₀ + n * (2 * π * I) := fun w hw =>
      Complex.exp_eq_exp_iff_exists_int.1 ((hTe w hw).trans (hTe w₀ hw0).symm)
    set g : ℂ → ℝ := fun w => (T w - T w₀).im / (2 * π) with hg
    have hgc : ContinuousOn g (halfDisk (min r ε)) :=
      (Complex.continuous_im.comp_continuousOn (hTc.sub continuousOn_const)).div_const _
    have hgn : ∀ w ∈ halfDisk (min r ε), ∀ n : ℤ, T w = T w₀ + n * (2 * π * I) → g w = n := by
      intro w _ n hn'
      simp only [hg, hn', add_sub_cancel_left]
      have : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
      rw [this, mul_div_assoc, div_self (by positivity), mul_one]
    intro w hw
    obtain ⟨n, hn'⟩ := hn w hw
    have h3 : g w = g w₀ := by
      by_contra hne
      have hint : ∀ y ∈ halfDisk (min r ε), ∃ m : ℤ, g y = m := fun y hy => by
        obtain ⟨m, hm'⟩ := hn y hy
        exact ⟨m, hgn y hy m hm'⟩
      have himg : OrdConnected (g '' halfDisk (min r ε)) :=
        ((convex_halfDisk _).isPreconnected.image g hgc).ordConnected
      have hg0 : g w₀ = 0 := by simp [hg]
      have hgw : g w = n := hgn w hw n hn'
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hne (by rw [hgw, hg0, Int.cast_zero])
      have hhalf : ∃ h : ℝ, h ∈ g '' halfDisk (min r ε) ∧ (h = 1 / 2 ∨ h = -(1 / 2)) := by
        rcases lt_or_gt_of_ne hn0 with h | h
        · refine ⟨-(1 / 2), himg.out (mem_image_of_mem g hw) (mem_image_of_mem g hw0) ?_, Or.inr rfl⟩
          have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          rw [hgw, hg0]; exact ⟨by linarith, by norm_num⟩
        · refine ⟨1 / 2, himg.out (mem_image_of_mem g hw0) (mem_image_of_mem g hw) ?_, Or.inl rfl⟩
          have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          rw [hgw, hg0]; exact ⟨by norm_num, by linarith⟩
      obtain ⟨h, ⟨y, hy, rfl⟩, hh⟩ := hhalf
      obtain ⟨m, hm'⟩ := hint y hy
      rcases hh with hh | hh <;> rw [hm'] at hh
      · have : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 * m : ℝ) = 1 by linarith)
        omega
      · have : (2 * m : ℤ) = -1 := by exact_mod_cast (show (2 * m : ℝ) = -1 by linarith)
        omega
    rw [hgn w hw n hn', show g w₀ = 0 by simp [hg]] at h3
    have : n = 0 := by exact_mod_cast h3
    rw [hn', this, Int.cast_zero, zero_mul, add_zero]
  set c₀ : ℝ := p.σ * (T w₀).im - π * p.σ with hc₀
  have hmean : ∀ w ∈ halfDisk (min r ε), e.mean p s (f w - z) - p.σ * a w = F w + c₀ := by
    intro w hw
    have hwr := hsubε hw
    have hx := hm w (hsubR hwr)
    have hTim : (T w₀).im = 2 * (Q (f w - z)).im - (L (f w - z)).im - (Φ w).im
        + (-I * deriv Φ w).arg - a w := by
      rw [← hTconst w hw]
      simp only [hT, hβ, Complex.sub_im, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    have h3 : e.mean p s (f w - z) = (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s (f w - z))
        + (p.a * (Q (f w - z)).im - p.σ * (L (f w - z)).im - π * p.σ) := by
      rw [PlaneRay.mean, if_pos hx, PlaneRay.extMean, PlaneRay.chartTerm]
      simp only [hb0, ← hQd, ← hLd, zero_mul, add_zero]
    have h4 : (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s (f w - z))
        = p.C - ((e.lifted p.ρ s).w + (∑ i, (e.lifted p.ρ s).ρ i * (e.lifted p.ρ s).v i) / 2) /
          Real.sqrt p.q - 2 / Real.sqrt p.q * (1 - ζ₁ w).arg
          - p.ρ / Real.sqrt p.q * (1 - ζ₂ w).arg := by
      rw [hG w hwr]
      unfold CircleWord.harmonic
      congr 1
      exact Fin.sum_univ_one _
    rw [h3, h4, ha, hc₀, hF]
    simp only [hTim]
    ring
  -- `F` is constant on the diameter
  have hFcont : ∀ w ∈ ball (0 : ℂ) ε, ContinuousAt F w := by
    intro w hw
    obtain ⟨e1, e2, e3, e4⟩ := hεp w hw
    have hnorm : ∀ ζ : ℂ → ℂ, ContinuousAt ζ w → (ζ w).re < 1 →
        ContinuousAt (fun x => (1 - ζ x).arg) w := by
      intro ζ hc hlt
      have hs : 1 - ζ w ∈ slitPlane := Or.inl (by simp; linarith)
      have h : ContinuousAt (fun x => 1 - ζ x) w := continuousAt_const.sub hc
      exact ContinuousAt.comp (g := Complex.arg) (f := fun x => 1 - ζ x) (Complex.continuousAt_arg hs) h
    have hΦc : ContinuousAt Φ w := (hΦ.differentiableAt (isOpen_ball.mem_nhds e4)).continuousAt
    have hdcw : ContinuousAt (deriv Φ) w := ((hΦ.analyticOnNhd isOpen_ball).deriv _ e4).continuousAt
    have c1 := hnorm ζ₁ ((hΦc.cexp.const_mul l).mul_const _) e1
    have c2 := hnorm ζ₂ ((hΦc.cexp.const_mul l).mul_const _) e2
    have hs : -I * deriv Φ w ∈ slitPlane := Or.inl (by simpa using e3)
    have c3 : ContinuousAt (fun x => (-I * deriv Φ x).arg) w :=
      ContinuousAt.comp (g := Complex.arg) (f := fun x => -I * deriv Φ x) (Complex.continuousAt_arg hs)
        (continuousAt_const.mul hdcw)
    exact (((continuousAt_const.sub (continuousAt_const.mul c1)).sub
      (continuousAt_const.mul c2)).add (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp hΦc))).sub (continuousAt_const.mul c3)
  have hreal : ∀ t : ℝ, |t| < ε → (t : ℂ) ∈ ball (0 : ℂ) ε := fun t ht => by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hFd : ∀ t ∈ Ioo (-(min r ε)) (min r ε), HasDerivAt (fun x : ℝ => F x) 0 t := by
    intro t ht
    have htm : |t| < min r ε := abs_lt.2 ⟨ht.1, ht.2⟩
    have htr : |t| < r := lt_of_lt_of_le htm (min_le_left _ _)
    have htε : |t| < ε := lt_of_lt_of_le htm (min_le_right _ _)
    obtain ⟨e1, e2, e3, e4⟩ := hεp _ (hreal t htε)
    set τ : ℝ := (deriv Φ t).im with hτ
    have hD : HasDerivAt Φ (deriv Φ t) (t : ℂ) :=
      (hΦ.differentiableAt (isOpen_ball.mem_nhds e4)).hasDerivAt
    have hdre : (deriv Φ t).re = 0 := by
      have h3 : HasDerivAt (fun x : ℝ => (Φ x).re) (deriv Φ t).re t := hD.real_of_complex
      have h4 : (fun x : ℝ => (Φ x).re) =ᶠ[𝓝 t] fun _ => 0 := by
        have h5 : ∀ᶠ x : ℝ in 𝓝 t, |x| < r :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds htr
        filter_upwards [h5] with x hx using hre x hx
      exact h3.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h4)
    have hdτ : deriv Φ t = τ * I := Complex.ext (by simp [hdre]) (by simp [hτ])
    have hDr : HasDerivAt (fun x : ℝ => Φ x) (τ * I) t := hdτ ▸ hD.comp_ofReal
    have hζd : ∀ c : ℂ, HasDerivAt (fun x : ℝ => l * Complex.exp (Φ x) * c)
        (l * Complex.exp (Φ t) * c * (τ * I)) t := by
      intro c
      refine ((hDr.cexp.const_mul l).mul_const c).congr_deriv ?_
      ring
    have hn : ∀ u : ℝ, ‖l * Complex.exp (Φ t) * cis u‖ = 1 := by
      intro u
      rw [norm_mul, norm_mul, hl, one_mul, Complex.norm_exp, hre t htr, Real.exp_zero, one_mul, cis,
        Complex.norm_exp_ofReal_mul_I]
    have a1 := hasDerivAt_arg_one_sub (ζ := fun x : ℝ => ζ₁ x) (hζd _) (hn _)
      (fun h => by rw [h] at e1; simp at e1)
    have a2 := hasDerivAt_arg_one_sub (ζ := fun x : ℝ => ζ₂ x) (hζd _) (hn _)
      (fun h => by rw [h] at e2; simp at e2)
    have a3 : HasDerivAt (fun x : ℝ => (Φ x).im) τ t := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hDr
      simpa [Function.comp_def] using h
    have a4 : (fun x : ℝ => (-I * deriv Φ x).arg) =ᶠ[𝓝 t] fun _ => 0 := by
      have h5 : ∀ᶠ x : ℝ in 𝓝 t, |x| < min r ε :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds htm
      filter_upwards [h5] with x hx
      have hxr : |x| < r := lt_of_lt_of_le hx (min_le_left _ _)
      have hxε : |x| < ε := lt_of_lt_of_le hx (min_le_right _ _)
      have hxm := (hεp _ (hreal x hxε)).2.2
      have hDx : HasDerivAt Φ (deriv Φ x) (x : ℂ) :=
        (hΦ.differentiableAt (isOpen_ball.mem_nhds hxm.2)).hasDerivAt
      have hdx : (deriv Φ x).re = 0 := by
        have h3 : HasDerivAt (fun y : ℝ => (Φ y).re) (deriv Φ x).re x := hDx.real_of_complex
        have h4 : (fun y : ℝ => (Φ y).re) =ᶠ[𝓝 x] fun _ => 0 := by
          have h6 : ∀ᶠ y : ℝ in 𝓝 x, |y| < r :=
            (isOpen_lt continuous_abs continuous_const).mem_nhds hxr
          filter_upwards [h6] with y hy using hre y hy
        exact h3.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h4)
      have hpos : -I * deriv Φ x = ((deriv Φ x).im : ℂ) :=
        Complex.ext (by simp) (by simp [hdx])
      rw [hpos, Complex.arg_ofReal_of_nonneg hxm.1.le]
    have a5 : HasDerivAt (fun x : ℝ => (-I * deriv Φ x).arg) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq a4
    have htot := ((((hasDerivAt_const t (p.C - ((e.lifted p.ρ s).w +
        (∑ i, (e.lifted p.ρ s).ρ i * (e.lifted p.ρ s).v i) / 2) / Real.sqrt p.q)).sub
      (a1.const_mul (2 / Real.sqrt p.q))).sub (a2.const_mul (p.ρ / Real.sqrt p.q))).add
      (a3.const_mul p.σ)).sub (a5.const_mul p.σ)
    refine htot.congr_deriv ?_
    rw [hσ]; ring
  have hFt : ∀ t : ℝ, |t| < min r ε → F t = F 0 := by
    intro t ht
    have h3 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-(min r ε)) (min r ε)).isPreconnected
      (f := fun x : ℝ => F x) (fun x hx => (hFd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hFd x hx).deriv) (x := t) (y := 0) (abs_lt.1 ht)
      ⟨neg_lt_zero.2 (lt_min hr hε), lt_min hr hε⟩
    simpa using h3
  refine ⟨min r ε, lt_min hr hε, F 0 + c₀, fun t ht => ?_⟩
  have htε : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
  have htb : (t : ℂ) ∈ ball (0 : ℂ) (min r ε) := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hlim : Tendsto (fun w => F w + c₀) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (F t + c₀)) :=
    ((hFcont _ (hreal t htε)).tendsto.mono_left nhdsWithin_le_nhds).add_const _
  rw [hFt t ht] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with w hw1 hw2
  exact (hmean w ⟨hw1, hw2⟩).symm

end IGBlueprint.Lib.G19
