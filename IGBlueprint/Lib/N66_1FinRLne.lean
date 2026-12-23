import IGBlueprint.Lib.N66_1FinRLnc

/-!
# Node 66.1, `ReadStep`: the chart of the cover at a landing

`land_chart`: from `LandAt` to `LandCht`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N65_3Fin (Cht seg seg_base)
open QuantumZipper (Hbar)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {σ : Side} {m : ℕ} {t₀ b v₀ y : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

theorem real_im_zero (x : ℝ) : ((x : ℂ)).im = 0 := Complex.ofReal_im x

/-- **The chart at a landing, read in the cover.** -/
theorem land_chart (h : LandAt u J a σ m t₀ b v₀ y f θ) : ∃ V r Ψ L α ω, LandCht u J a σ m t₀ b v₀ f θ V r Ψ L α ω := by
  obtain ⟨ρ, hρ, cd, ci, cp'⟩ := cov_win h.hu h.lap
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨h.t0.trans_lt h.tb, h.b1⟩
  have hpb : (cp J a).pos b = v₀ := by show value (J.run b) = v₀; rw [h.at_]; rfl
  have hv₀ : (v₀ : ℂ) ∈ ball (v₀ : ℂ) ρ := mem_ball_self hρ
  -- the last piece of the bank
  obtain ⟨c, hc, hcB⟩ : ∃ c ∈ Ioo t₀ b, ∀ r ∈ Icc c b, (cp J a).pos r ∈ ball (v₀ : ℂ) ρ := by
    have h1 := h.bnk.pos_cont b (Ioo_subset_Ico_self hb01)
    have h2 := h1.eventually_mem (s := ball (v₀ : ℂ) ρ) (by rw [hpb]; exact ball_mem_nhds _ hρ)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    have hmax : max t₀ (b - ε) < b := max_lt h.tb (by linarith)
    refine ⟨(max t₀ (b - ε) + b) / 2, ⟨?_, by linarith⟩, fun r hr => h3 ⟨?_, ?_⟩⟩
    · have := le_max_left t₀ (b - ε); linarith
    · have := le_max_right t₀ (b - ε)
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · have := le_max_left t₀ (b - ε)
      exact ⟨by linarith [hr.1, h.t0], hr.2.trans_lt h.b1⟩
  have hcI : Icc c b ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨h.t0.trans (hc.1.le.trans hr.1), hr.2.trans_lt h.b1⟩
  have posc : ContinuousOn (cp J a).pos (Icc c b) := h.bnk.pos_cont.mono hcI
  have posi : InjOn (cp J a).pos (Icc c b) := fun r hr r' hr' e => by
    refine h.bnk.simple (Ico_subset_Icc_self (hcI hr)) (Ico_subset_Icc_self (hcI hr')) ?_
    rw [← h.bnk.pt (hcI hr), ← h.bnk.pt (hcI hr'), e]
  have hcov : ∀ r ∈ Icc c b, pt (cov u ((cp J a).pos r)) = coverOut u (J.run r) := fun r hr => by
    rw [← (cp' _ (hcB r hr)).1, h.bnk.pt (hcI hr)]
  obtain ⟨R, hR, fi, ff, fb⟩ := land_inj h hc (fun r hr r' hr' e => posi hr hr' (ci (hcB r hr) (hcB r' hr') e)) hcov
    (cd.continuousOn.comp posc hcB)
  have hyv : cov u v₀ = y := by
    have h1 := (cp' _ hv₀).1
    rw [h.img] at h1; exact (OnePoint.coe_injective h1).symm
  -- the inverse of the cover
  set B := ball (v₀ : ℂ) ρ with hB
  set g := Function.invFunOn (cov u) B with hg
  have g1 : ∀ w ∈ cov u '' B, g w ∈ B ∧ cov u (g w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have g2 : DifferentiableOn ℂ g (cov u '' B) := N11_1FinGeo.inv_diff isOpen_ball cd ci
  have g3 : ∀ z ∈ B, g (cov u z) = z := fun z hz => ci (g1 _ ⟨z, hz, rfl⟩).1 hz (g1 _ ⟨z, hz, rfl⟩).2
  have hWo : IsOpen (cov u '' B) := N24_3Fin.isOpen_image isOpen_ball cd ci
  have h0H : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
  obtain ⟨R', hR', hRR, hW⟩ : ∃ R' > 0, R' ≤ R ∧ ∀ z ∈ base R', f z ∈ cov u '' B := by
    have h1 : ∀ᶠ z in 𝓝[Hbar] (0 : ℂ), f z ∈ cov u '' B :=
      (h.plate.cont 0 h0H).eventually_mem (by rw [h.tip, ← hyv]; exact hWo.mem_nhds ⟨_, hv₀, rfl⟩)
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨min δ R, lt_min hδ hR, min_le_right _ _, fun z hz => h2 ⟨mem_ball_zero_iff.2 (hz.2.trans_le (min_le_left _ _)), hz.1⟩⟩
  set r := R' / 2 with hr
  have hr0 : 0 < r := half_pos hR'
  have hcl : closure (halfDisk r) ⊆ base R' := fun z hz => by
    have h1 : halfDisk r ⊆ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 r := fun z hz => ⟨(show (0 : ℝ) < z.im from hz.1).le, ball_subset_closedBall hz.2⟩
    have h2 := closure_minimal h1 ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) hz
    exact ⟨h2.1, (mem_closedBall_zero_iff.1 h2.2).trans_lt (by linarith)⟩
  have hbR : base r ⊆ base R' := base_mono (by linarith)
  have hbR' : base r ⊆ base R := hbR.trans (base_mono hRR)
  let Ψ : ℂ → ℂ := fun z => g (f z)
  have Ψc : ContinuousOn Ψ (base R') := g2.continuousOn.comp (h.plate.cont.mono fun z hz => hz.1) hW
  have Ψi : InjOn Ψ (base R') := fun z hz w hw e => fi (base_mono hRR hz) (base_mono hRR hw) (by
    rw [← (g1 _ (hW z hz)).2, ← (g1 _ (hW w hw)).2]; exact congrArg _ e)
  have hhR : halfDisk r ⊆ base R' := half_sub_base.trans hbR
  have Ψd : DifferentiableOn ℂ Ψ (halfDisk r) := g2.comp (h.plate.hol.mono fun z hz => hz.1) fun z hz => hW z (hhR hz)
  have ΨB : ∀ z ∈ base R', Ψ z ∈ B ∧ cov u (Ψ z) = f z := fun z hz => g1 _ (hW z hz)
  have ΨH : MapsTo Ψ (halfDisk r) (B ∩ H) := fun z hz => by
    obtain ⟨h1, h2⟩ := ΨB z (hhR hz)
    refine ⟨h1, (cp' _ h1).2.2.1.2 ?_⟩
    rw [h2]; exact h.plate.up hz.1
  have Ψ0 : Ψ 0 = v₀ := by show g (f 0) = _; rw [h.tip, ← hyv]; exact g3 _ hv₀
  -- the argument
  let α : ℂ → ℝ := fun z => θ z - coverArgument (Ψ z)
  have hL := N59_2Fin.lift_cover h.hu
  have hαl : Lift (halfDisk r) Ψ α := by
    refine ⟨(h.plate.lift.1.mono fun z hz => hz.1).sub (hL.1.comp Ψd.continuousOn fun z hz => (ΨH hz).2), fun z hz => ?_⟩
    have a1 := h.plate.lift.2 z hz.1
    have a2 := hL.2 (Ψ z) (ΨH hz).2
    have ho : halfDisk r ∈ 𝓝 z := (half_open r).mem_nhds hz
    have d1 := (Ψd.differentiableAt ho).hasDerivAt
    have d2 := (cd.differentiableAt (isOpen_ball.mem_nhds (ΨH hz).1)).hasDerivAt
    have d3 := (d2.comp z d1).congr_of_eventuallyEq (f₁ := f) (by filter_upwards [ho] with w hw using (ΨB w (hhR hw)).2.symm)
    have a3 := N27_1Fin.argOf_div' a1 a2
    rw [d3.deriv] at a3
    have : deriv (cov u) (Ψ z) ≠ 0 := a2.1
    rwa [show deriv (localCoord (coverOut u)) (Ψ z) = deriv (cov u) (Ψ z) from rfl, mul_div_cancel_left₀ _ this] at a3
  obtain ⟨L, hLp, hLd⟩ := N62_8Fin.exists_lift hr0 (Ψc.mono hcl) (Ψi.mono hcl) Ψd hαl
  have hVo : IsOpen (B ∩ H) := isOpen_ball.inter N59_2Fin.isOpen_uh
  -- the clock
  let ω : ℝ → ℝ := fun x => Function.invFunOn (cp J a).pos (Icc c b) (Ψ x)
  have hseg : ∀ x ∈ seg σ.opp r, σ.sign * x ≤ 0 ∧ |x| < r := fun x hx => by
    have h1 : σ.opp.sign * x ∈ Ico 0 r := hx
    rw [opp_sign] at h1
    refine ⟨by linarith [h1.1], ?_⟩
    rw [← abs_side σ x, abs_lt]; exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hxB : ∀ x : ℝ, |x| < r → (x : ℂ) ∈ base R' := fun x hx => hbR (real_mem_base (abs_lt.1 hx))
  have hrR : r ≤ R := by linarith
  have him : ∀ x ∈ seg σ.opp r, Ψ (x : ℝ) ∈ (cp J a).pos '' Icc c b := fun x hx => by
    obtain ⟨h1, h2⟩ := hseg x hx
    rcases h1.lt_or_eq with h3 | h3
    · obtain ⟨t, ht, e⟩ := fb x h3 (h2.trans_le hrR)
      have ht' : t ∈ Icc c b := Ioo_subset_Icc_self ht
      refine ⟨t, ht', ?_⟩
      show _ = g (f x)
      rw [e, g3 _ (hcB t ht')]
    · have hx0 : x = 0 := by cases σ <;> simp [Side.sign] at h3 <;> exact h3
      rw [hx0, Complex.ofReal_zero, Ψ0, ← hpb]; exact ⟨b, ⟨hc.2.le, le_rfl⟩, rfl⟩
  have hω : ∀ x ∈ seg σ.opp r, ω x ∈ Icc c b ∧ (cp J a).pos (ω x) = Ψ (x : ℝ) := fun x hx =>
    ⟨Function.invFunOn_mem (him x hx), Function.invFunOn_eq (him x hx)⟩
  have h00 : (0 : ℝ) ∈ seg σ.opp r := ⟨by simp, by simpa using hr0⟩
  have hω0 : ω 0 = b := posi (hω 0 h00).1 ⟨hc.2.le, le_rfl⟩ (by rw [(hω 0 h00).2, hpb, Complex.ofReal_zero, Ψ0])
  have hωc : ContinuousOn ω (seg σ.opp r) :=
    (cont_inv isCompact_Icc posc posi).comp ((Ψc.mono hbR).comp (by fun_prop) fun x hx => seg_base hx) him
  have hωi : InjOn ω (seg σ.opp r) := fun x hx x' hx' e => by
    have h1 : Ψ (x : ℝ) = Ψ (x' : ℝ) := by rw [← (hω x hx).2, ← (hω x' hx').2, e]
    exact Complex.ofReal_injective (Ψi (hbR (seg_base hx)) (hbR (seg_base hx')) h1)
  -- the free side
  have hfree : ∀ x ∈ Ioo 0 r, 0 < σ.sign * (σ.sign * x) ∧ |σ.sign * x| < r := fun x hx => by
    rw [abs_side, abs_of_pos hx.1]
    exact ⟨by rw [← mul_assoc, N59_1Fin.sign_sq, one_mul]; exact hx.1, hx.2⟩
  have hreal : ∀ x ∈ Ioo 0 r, (Ψ ((σ.sign * x : ℝ) : ℂ)).im = 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := hfree x hx
    obtain ⟨h3, h4⟩ := ΨB _ (hxB _ h2)
    refine (cp' _ h3).2.1.2 ?_
    rw [h4]; exact (ff _ h1 (h2.trans_le hrR)).1
  refine ⟨B ∩ H, r, Ψ, L, α, ω, hVo, inter_subset_right, cd.mono inter_subset_left, ci.mono inter_subset_left, fun z hz => ?_,
    ⟨hr0, Ψc.mono hbR, Ψi.mono hbR, Ψd, N27_3Fin.pairLift_mono hLp base_sub_closure, hLd, by rw [win_pts hVo]; exact ΨH⟩, hαl, fun z hz => (ΨB z (hbR hz)).2, Ψ0,
    fun z hz => ?_, fun _ _ => rfl, hreal, fun x hx => ?_, hω0, fun x hx => ⟨⟨hc.1.trans_le (hω x hx).1.1, (hω x hx).1.2⟩, (hω x hx).2.symm⟩, hωc,
    clock_mono hωc hωi fun x hx => by rw [hω0]; exact (hω x hx).1.2⟩
  · exact (cp' z hz.1).2.2.1.1 hz.2
  · obtain ⟨h1, h2⟩ := ΨB z (hbR hz)
    have h3 : 0 ≤ (f z).im := h.plate.maps hz.1
    rcases h3.eq_or_lt with h4 | h4
    · exact ((cp' _ h1).2.1.2 (by rw [h2]; exact h4.symm)).ge
    · exact ((cp' _ h1).2.2.1.2 (by rw [h2]; exact h4)).le
  · obtain ⟨h1, h2⟩ := hfree x hx
    have hxb := hxB _ h2
    obtain ⟨h3, h4⟩ := ΨB _ hxb
    have h5 := (cp' _ h3).2.2.2 (hreal x hx)
    have h6 : Ψ ((σ.sign * x : ℝ) : ℂ) = (((Ψ ((σ.sign * x : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hreal x hx)
    have hN : ∀ᶠ z in 𝓝[H] ((σ.sign * x : ℝ) : ℂ), z ∈ halfDisk r := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (show ((σ.sign * x : ℝ) : ℂ) ∈ ball (0 : ℂ) r by
        rw [mem_ball_zero_iff, Complex.norm_real]; exact h2))] with z h7 h8 using ⟨h7, h8⟩
    have h7 : Tendsto Ψ (𝓝[H] ((σ.sign * x : ℝ) : ℂ)) (𝓝[H] (((Ψ ((σ.sign * x : ℝ) : ℂ)).re : ℝ) : ℂ)) := by
      rw [← h6]
      refine tendsto_nhdsWithin_iff.2 ⟨(Ψc _ hxb).tendsto.mono_left ?_, hN.mono fun z hz => (ΨH hz).2⟩
      exact nhdsWithin_le_of_mem (hN.mono fun z hz => hhR hz)
    have h8 := (ff _ h1 (h2.trans_le hrR)).2.sub (h5.tendsto.comp h7)
    rw [lapInt_cast]
    refine (h8.congr fun z => rfl).trans (le_of_eq ?_)
    congr 1; ring

end IGBlueprint.Lib.N66_1Fin
