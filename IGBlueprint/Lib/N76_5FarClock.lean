import IGBlueprint.Lib.N76_5FarCut
import IGBlueprint.Lib.N17_2Window

/-! Lemma 76.5, far field: the bound of the seam clock at the far radii. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.N765

open IGBlueprint

/-- A curve which starts at the origin and is at a point of modulus more than `r` at the time `τ`
first reaches the radius `r` no later than `τ`. -/
theorem firstRadius_spec_of_far (A : Curve) (h0 : A.start = pt 0) {τ r : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    {z : ℂ} (hz : A.run τ = pt z) (hr : 0 < r) (hrz : r < ‖z‖) :
    A.firstRadius r ∈ Icc (0 : ℝ) τ ∧ ∃ u : ℂ, ‖u‖ = r ∧ A.run (A.firstRadius r) = pt u := by
  have hc : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hcl : IsClosed (radiusSet r) := by
    have hs : IsCompact {z : ℂ | ‖z‖ = r} := by
      have e : {z : ℂ | ‖z‖ = r} = Metric.sphere (0 : ℂ) r := by
        ext
        simp
      rw [e]
      exact isCompact_sphere _ _
    exact (hs.image OnePoint.continuous_coe).isClosed
  set T : Set ℝ := {t ∈ unitInterval | A.run t ∈ radiusSet r} with hT
  have hhit : ∃ t ∈ Icc (0 : ℝ) τ, A.run t ∈ radiusSet r := by
    by_contra hno
    push Not at hno
    have hopen : IsOpen (pt '' Metric.ball (0 : ℂ) r) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hout : IsOpen (pt '' Metric.closedBall (0 : ℂ) r)ᶜ :=
      ((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hpre : IsPreconnected (A.run '' Icc 0 τ) := isPreconnected_Icc.image _ hc.continuousOn
    have hdisj : Disjoint (pt '' Metric.ball (0 : ℂ) r) (pt '' Metric.closedBall (0 : ℂ) r)ᶜ :=
      disjoint_compl_right.mono_left (image_mono Metric.ball_subset_closedBall)
    have hcover : A.run '' Icc 0 τ ⊆
        pt '' Metric.ball (0 : ℂ) r ∪ (pt '' Metric.closedBall (0 : ℂ) r)ᶜ := by
      rintro p ⟨t, ht, rfl⟩
      by_cases hp : A.run t ∈ pt '' Metric.closedBall (0 : ℂ) r
      · obtain ⟨u, hu, hup⟩ := hp
        rw [mem_closedBall_zero_iff] at hu
        rcases lt_or_eq_of_le hu with h | h
        · exact Or.inl ⟨u, mem_ball_zero_iff.2 h, hup⟩
        · exact absurd (show A.run t ∈ radiusSet r from ⟨u, h, hup⟩) (hno t ht)
      · exact Or.inr hp
    have hstart : A.run 0 ∈ pt '' Metric.ball (0 : ℂ) r :=
      ⟨0, Metric.mem_ball_self hr, h0.symm⟩
    have hsub := hpre.subset_left_of_subset_union hopen hout hdisj hcover
      ⟨A.run 0, mem_image_of_mem _ (left_mem_Icc.2 hτ.1), hstart⟩
    obtain ⟨u, hu, hup⟩ := hsub (mem_image_of_mem _ (right_mem_Icc.2 hτ.1))
    rw [hz] at hup
    rw [mem_ball_zero_iff, hinj hup] at hu
    exact lt_asymm hu hrz
  obtain ⟨t, ht, htr⟩ := hhit
  have htT : t ∈ T := ⟨⟨ht.1, ht.2.trans hτ.2.le⟩, htr⟩
  have hTcl : IsClosed T := isClosed_Icc.inter (hcl.preimage hc)
  have hTbdd : BddBelow T := ⟨0, fun x hx => hx.1.1⟩
  have hmem : sInf T ∈ T := hTcl.csInf_mem ⟨t, htT⟩ hTbdd
  have hle : sInf T ≤ τ := (csInf_le hTbdd htT).trans ht.2
  have hfr : A.firstRadius r = sInf T := by
    change sInf (insert 1 T) = sInf T
    rw [csInf_insert hTbdd ⟨t, htT⟩]
    exact inf_eq_right.2 (hle.trans hτ.2.le)
  rw [hfr]
  obtain ⟨u, hu, hup⟩ := hmem.2
  exact ⟨⟨hmem.1.1, hle⟩, u, hu, hup.symm⟩

theorem far_clock : FarClockStmt := by
  intro A A' clk clk' f V x₀ lam κ R R' K K₀ hcont hmono hclk0 htop hmono' hstart hx₀ hlam hR
    hR' hK hK₀ hpole hpast hV hcorr hinj hfar τ' hτ' w hw hwfar hlate r hr
  have hK0 : 0 < K := by linarith
  set s : ℝ := (clk' τ' - κ) / lam with hs
  have hls : lam * s + κ = clk' τ' := by
    rw [hs, mul_div_cancel₀ _ hlam.ne']
    ring
  have hxs : x₀ < s := by
    rw [hs, lt_div_iff₀ hlam]
    nlinarith
  have hbound : x₀ + (clk' τ' - (lam * x₀ + κ)) / lam = s := by
    rw [hs]
    field_simp
    ring
  -- the time of the first seam at which the clock is `s`
  obtain ⟨b, hb, hbs⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, s < clk b := by
    have h1 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    exact (h1.and (htop.eventually_gt_atTop s)).exists
  obtain ⟨τ₁, hτ₁b, hτ₁⟩ : ∃ t ∈ Icc (0 : ℝ) b, clk t = s := by
    refine intermediate_value_Icc hb.1.le (hcont.mono fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩) ?_
    rw [hclk0]
    exact ⟨(hx₀.trans hxs).le, hbs.le⟩
  have hτ₁I : τ₁ ∈ Ico (0 : ℝ) 1 := ⟨hτ₁b.1, hτ₁b.2.trans_lt hb.2⟩
  obtain ⟨τ'', hτ'', hclk'', himg⟩ := hcorr τ₁ hτ₁I (hτ₁ ▸ hxs.le)
  have hττ : τ'' = τ' := hmono'.injOn hτ'' hτ' (by rw [hclk'', hτ₁, hls])
  rw [hττ, hw] at himg
  have hne : A.run τ₁ ≠ pole := fun h => by
    rw [h, hpole] at himg
    exact OnePoint.infty_ne_coe w himg
  obtain ⟨z₁, hz₁⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have hz₁' : A.run τ₁ = pt z₁ := hz₁.symm
  have hz₁V : pt z₁ ∈ V := hz₁' ▸ hV τ₁ hτ₁I (hτ₁ ▸ hxs)
  have hloc : localCoord f z₁ = w := by
    change value (f (pt z₁)) = w
    rw [← hz₁', himg]
    rfl
  have h6 : 6 ≤ 3 * K * K₀ := by nlinarith
  obtain ⟨z, hzV, hzw, hzfar⟩ := hfar w (le_trans (by nlinarith) hwfar)
  have hzz : z₁ = z := hinj hz₁V hzV (hloc.trans hzw.symm)
  have hz₁far : 3 * K₀ * R ≤ ‖z₁‖ := by
    rw [hzz]
    refine le_trans ?_ hzfar
    rw [le_div_iff₀ (by positivity)]
    calc 3 * K₀ * R * (K * R') = R * (3 * K * K₀ * R') := by ring
      _ ≤ R * ‖w‖ := mul_le_mul_of_nonneg_left hwfar hR.le
  have hKR : 0 < K₀ * R := mul_pos (by linarith) hR
  have hr0 : 0 < r := hKR.trans_le hr.1
  have hrz : r < ‖z₁‖ := by
    refine lt_of_le_of_lt hr.2 (lt_of_lt_of_le ?_ hz₁far)
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    calc Real.exp 1 * (K₀ * R) < 3 * (K₀ * R) := mul_lt_mul_of_pos_right h3 hKR
      _ = 3 * K₀ * R := by ring
  obtain ⟨ht0, u, hu, hrun⟩ := firstRadius_spec_of_far A hstart hτ₁I hz₁' hr0 hrz
  have ht0I : A.firstRadius r ∈ Ico (0 : ℝ) 1 := ⟨ht0.1, ht0.2.trans_lt hτ₁I.2⟩
  refine ⟨?_, ?_⟩
  · by_contra h
    obtain ⟨z0, hz0, hz0R⟩ := hpast _ ht0I (le_of_not_ge h)
    rw [hrun] at hz0
    have : u = z0 := OnePoint.coe_injective hz0
    rw [← this, hu] at hz0R
    have h2 : 2 * R ≤ K₀ * R := mul_le_mul_of_nonneg_right hK₀ hR.le
    linarith [hr.1]
  · rw [hbound, ← hτ₁]
    exact hmono.monotoneOn ht0I hτ₁I ht0.2

end IGBlueprint.N765
