import IGBlueprint.Lib.N62_8FinDetArr

/-!
# Node 62.8: the height difference at the contact

`heightStep`: a flattening of the wall, read in the half disc at the contact, has one number of turns on the reals and on the
half disc (`half_turn`); the wall fixes it from the field (`wall_height`), the incoming arc from the stage (`arc_arg`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp argOf_neg)

variable {k θ q t x₀ s' t' : ℝ} {U : Window} {h : Fld U} {w : Word} {X : Stage} {g : HField} {d : Receiver} {A C : Passage}
  {S : Set Sample} {r₁ : ℝ} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}

theorem sel_left {α : Type} (a b : α) : Side.left.select a b = a := by simp [Side.select]

theorem sel_right {α : Type} (a b : α) : Side.right.select a b = b := by simp [Side.select]

theorem opp_left : Side.left.opp = .right := rfl

theorem opp_right : Side.right.opp = .left := rfl

theorem pairLift_sign {V : Set ℂ} {f : ℂ → ℂ} {M : ℂ → ℂ → ℝ} (h : PairLift V f M) (s : Side) :
    PairLift V (fun z => (s.sign : ℂ) * f z) (fun z v => M z v + s.select π 0) := by
  cases s with
  | right => simpa [Side.sign, Side.select] using h
  | left =>
    refine ⟨h.1.add continuousOn_const, fun z hz v hv hzv => ⟨?_, congrArg (· + π) (h.2 z hz v hv hzv).2⟩⟩
    have h1 := argOf_neg (h.2 z hz v hv hzv).1
    have h2 : (((Side.left.sign : ℝ) : ℂ) * f v - ((Side.left.sign : ℝ) : ℂ) * f z) / (v - z) =
        -((f v - f z) / (v - z)) := by
      simp only [Side.sign]; push_cast; ring
    show ArgOf (M z v + π) ((((Side.left.sign : ℝ) : ℂ) * f v - ((Side.left.sign : ℝ) : ℂ) * f z) / (v - z))
    rw [h2]; exact h1

theorem sign_ne (s : Side) : (s.sign : ℂ) ≠ 0 := by cases s <;> simp [Side.sign]

/-- A flattening of the wall in the half disc. -/
def flat (d : Receiver) (x₀ : ℝ) (f : Flattening) (z : ℂ) : ℂ := (d.s.sign : ℂ) * f.F (seat d x₀ z)

theorem flat_im (f : Flattening) (z : ℂ) : (flat d x₀ f z).im = d.s.sign * (f.F (seat d x₀ z)).im := by
  rw [flat, Complex.im_ofReal_mul]

theorem flat_re (f : Flattening) (z : ℂ) : (flat d x₀ f z).re = d.s.sign * (f.F (seat d x₀ z)).re := by
  rw [flat, Complex.re_ofReal_mul]

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- **The number of turns of a flattening in the half disc.** -/
theorem flat_turn (hS : Seat d A U x₀ s' r₁ L ρ) {f : Flattening} (hf : f.straight A s') :
    ∃ r ∈ Ioc 0 r₁, ∃ m : ℤ, (∀ x ∈ Ioo (-r) r, (flat d x₀ f (x : ℝ)).im = 0) ∧
      (∀ x ∈ Ioo (-r) r, x ≠ 0 → L 0 (x : ℝ) + f.L (A.pos s') (A.pos (ρ x)) + d.s.select π 0 = m * fullTurn) ∧
      ∀ z ∈ base r, (0 < z.im → 0 < (flat d x₀ f z).im) ∧
        (z ≠ 0 → L 0 z + f.L (A.pos s') (seat d x₀ z) + d.s.select π 0 + z.arg = (flat d x₀ f z).arg + m * fullTurn) := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := hf
  have h0I : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith [hS.chart.pos], hS.chart.pos⟩
  have hs0 : seat d x₀ 0 = A.pos s' := by
    have := (hS.chart.mem 0 h0I).2
    rwa [Complex.ofReal_zero, hS.chart.at_] at this
  obtain ⟨r, hr, hr1, hrN⟩ : ∃ r > 0, r ≤ r₁ ∧ ∀ x ∈ Ioo (-r) r, ρ x ∈ N := by
    have h5 := hS.chart.time.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
    rw [ContinuousAt, hS.chart.at_] at h5
    obtain ⟨e, he, h6⟩ := Metric.eventually_nhds_iff.1 (h5.eventually hN)
    refine ⟨min e r₁, lt_min he hS.chart.pos, min_le_right _ _, fun x hx => h6 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.1, min_le_left e r₁], hx.2.trans_le (min_le_left _ _)⟩
  have hsub : Ioo (-r) r ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (by linarith) hr1
  have hseat : ∀ x ∈ Ioo (-r) r, seat d x₀ (x : ℝ) = A.pos (ρ x) := fun x hx => (hS.chart.mem x (hsub hx)).2
  have hP := pairLift_sign (pairLift_mono (pairLift_comp hS.chart.pair hS.chart.cont h1 (mapsTo_univ _ _))
    (base_mono hr1)) d.s
  have hre : ∀ x ∈ Ioo (-r) r, (flat d x₀ f (x : ℝ)).im = 0 := fun x hx => by
    rw [flat_im, hseat x hx, h4 _ (hrN x hx), mul_zero]
  have hc : ContinuousOn (flat d x₀ f) (base r) :=
    continuousOn_const.mul (f.F.continuous.comp_continuousOn (hS.chart.cont.mono (base_mono hr1)))
  have hm : StrictMonoOn (fun x : ℝ => (flat d x₀ f x).re) (Ioo (-r) r) := fun x hx y hy hxy => by
    have h5 := hS.chart.mono (hsub hx) (hsub hy) hxy
    simp only [opp_opp] at h5
    simp only [flat_re, hseat x hx, hseat y hy]
    cases hs : d.s <;> rw [hs] at h5 <;> simp only [Side.sign] at h5 ⊢
    · have := h3 (hrN y hy) (hrN x hx) (by linarith)
      simp only at this; linarith
    · have := h3 (hrN x hx) (hrN y hy) (by linarith)
      simp only at this; linarith
  obtain ⟨m, hm1, r', hr', hm2⟩ := half_turn hr hP hc (by simp [hs0, h2]) hre hm
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr1⟩, m, fun x hx => hre x (Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx),
    fun x hx hx0 => ?_, fun z hz => ⟨(hm2 z hz).1, fun hz0 => ?_⟩⟩
  · have hx' := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx
    have h5 := hm1 0 ⟨by linarith, hr⟩ x hx' (Ne.symm hx0)
    rwa [Complex.ofReal_zero, hs0, hseat x hx'] at h5
  · have h5 := (hm2 z hz).2 hz0
    rwa [hs0] at h5

/-- **Step 5: the height difference at the contact is the one of the weight.** -/
theorem heightStep (hk : flowing k) : HeightStep k := by
  intro U S θ q t x₀ s' t' h w X g d A C hG hP hrule hA hC
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := exists_seat hP one_pos
  obtain ⟨c, hc, r₂, hr₂, hcA⟩ := wall_height hk hG.reads hP hS hA
  obtain ⟨⟨e, D, hsg⟩, -, -⟩ := hrule
  obtain ⟨⟨hla, hlc, hpos⟩, f, hf, hside, m, n, ⟨hb1, hb2⟩, hD⟩ := hsg
  obtain ⟨r, hr, m₀, f1, f2, f3⟩ := flat_turn hS hf
  obtain ⟨s₁, hs₁, σ, hσt, hσ, harc⟩ := arc_arg hk hG hP hS hC hlc
  have h0I : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith [hS.chart.pos], hS.chart.pos⟩
  have hs0 : seat d x₀ 0 = A.pos s' := by
    have := (hS.chart.mem 0 h0I).2
    rwa [Complex.ofReal_zero, hS.chart.at_] at this
  have hπ := Real.pi_pos
  -- the wall
  have hA1 : fullTurn * m = c + m₀ * fullTurn - d.s.select π 0 := by
    have hcont : Tendsto (fun x : ℝ => ρ (d.s.sign * x)) (𝓝[>] 0) (𝓝 s') := by
      have h5 := hS.chart.time.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
      rw [ContinuousAt, hS.chart.at_] at h5
      have h6 : Tendsto (fun x : ℝ => d.s.sign * x) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℝ => d.s.sign * x) (𝓝 0) (𝓝 (d.s.sign * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      exact h5.comp h6
    set e₀ := min r r₂ with he₀
    have he0 : 0 < e₀ := lt_min hr.1 hr₂.1
    have hin : ∀ x ∈ Ioo 0 e₀, d.s.sign * x ∈ Ioo (-e₀) e₀ ∧ d.s.sign * x ≠ 0 ∧ s' < ρ (d.s.sign * x) := fun x hx => by
      have h7 : d.s.sign * x ∈ Ioo (-e₀) e₀ ∧ d.s.sign * x ≠ 0 := by
        cases d.s <;> simp only [Side.sign] <;> exact ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, by
          intro h; linarith [hx.1]⟩
      refine ⟨h7.1, h7.2, ?_⟩
      have h8 : d.s.sign * x ∈ Ioo (-r₁) r₁ :=
        Ioo_subset_Ioo (neg_le_neg ((min_le_left _ _).trans hr.2)) ((min_le_left _ _).trans hr.2) h7.1
      have h9 : ∀ a ∈ Ioo (-r₁) r₁, ∀ b ∈ Ioo (-r₁) r₁, a < b → d.s.sign * ρ a < d.s.sign * ρ b := fun a ha b hb hab => by
        have := hS.chart.mono ha hb hab
        simpa only [opp_opp] using this
      rw [← hS.chart.at_]
      cases hs : d.s <;> rw [hs] at h8 h9 <;> simp only [Side.sign] at h8 h9 ⊢
      · have := h9 _ h8 0 h0I (by linarith [hx.1]); linarith
      · have := h9 0 h0I _ h8 (by linarith [hx.1]); linarith
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f.angle A s' (ρ (d.s.sign * x)) = fullTurn * m := by
      refine (tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩).eventually hb1
      filter_upwards [Ioo_mem_nhdsGT he0] with x hx using (hin x hx).2.2
    obtain ⟨x, hx1, hx⟩ := (hev.and (Ioo_mem_nhdsGT he0)).exists
    obtain ⟨i1, i2, i3⟩ := hin x hx
    set y := d.s.sign * x with hy
    have iy : y ∈ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) i1
    have iy2 : y ∈ Ioo (-r₂) r₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) i1
    have i0 : (0 : ℝ) ∈ Ioo (-r₂) r₂ := ⟨by linarith [hr₂.1], hr₂.1⟩
    have h7 : A.arg s' (ρ y) = L 0 (y : ℝ) + c := by
      rcases lt_or_gt_of_ne i2 with hlt | hgt
      · have h8 := hcA y iy2 0 i0 hlt
        rw [hS.chart.at_, min_eq_right i3.le, max_eq_left i3.le] at h8
        rw [h8, (hS.chart.pair.2 _ (real_mem_base (Ioo_subset_Ioo (neg_le_neg hr.2) hr.2 iy)) _ (real_mem_base h0I)
          (by exact_mod_cast i2)).2, Complex.ofReal_zero]
      · have h8 := hcA 0 i0 y iy2 hgt
        rwa [hS.chart.at_, min_eq_left i3.le, max_eq_right i3.le, Complex.ofReal_zero] at h8
    have h8 := f2 y iy i2
    unfold Flattening.angle at hx1
    linarith
  -- the arc
  have hst : s₁ < t := hs₁.2
  have hvt : stand X t = x₀ := by rw [stand, hP.at_]; rfl
  obtain ⟨s₂, hs₂, hz2⟩ : ∃ s₂ ∈ Ico s₁ t, ∀ u ∈ Icc s₂ t, ‖stand X u - x₀‖ < r := by
    have h2 := ((stand_cont hG t ⟨hP.time.1.le, hP.time.2⟩).mono (show Icc s₁ t ⊆ Ico (0 : ℝ) 1 from fun u hu =>
      ⟨hs₁.1.trans hu.1, hu.2.trans_lt hP.time.2⟩)).sub_const (x₀ : ℂ) |>.norm
    have h3 : Tendsto (fun u => ‖stand X u - x₀‖) (𝓝[Icc s₁ t] t) (𝓝 0) := by
      simpa only [ContinuousWithinAt, hvt, sub_self, norm_zero] using h2
    obtain ⟨δ, hδ, hev⟩ := Metric.mem_nhdsWithin_iff.1 (h3.eventually (gt_mem_nhds hr.1))
    refine ⟨max s₁ (t - δ / 2), ⟨le_max_left _ _, max_lt hst (by linarith)⟩, fun u hu => hev ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, le_max_right s₁ (t - δ / 2)]
    · exact ⟨(le_max_left _ _).trans hu.1, hu.2⟩
  have hsub2 : Icc s₂ t ⊆ Icc s₁ t := Icc_subset_Icc_left hs₂.1
  have hreach : ∀ᶠ u in 𝓝[<] t', ∃ v ∈ Ico s₂ t, σ v = u := by
    have h3 : σ s₂ < t' := by
      rw [← hσt]; exact hσ.mono (hsub2 ⟨le_rfl, hs₂.2.le⟩) (hsub2 ⟨hs₂.2.le, le_rfl⟩) hs₂.2
    filter_upwards [Ioo_mem_nhdsLT h3] with u hu
    obtain ⟨v, hv, hvu⟩ := intermediate_value_Icc hs₂.2.le (hσ.cont.mono hsub2) (show u ∈ Icc (σ s₂) (σ t) from
      ⟨hu.1.le, by rw [hσt]; exact hu.2.le⟩)
    refine ⟨v, ⟨hv.1, lt_of_le_of_ne hv.2 fun he => ?_⟩, hvu⟩
    rw [he, hσt] at hvu; exact hu.2.ne hvu.symm
  have hview : ∀ v ∈ Ico s₂ t, stand X v - x₀ ∈ base r := fun v hv =>
    ⟨(harc v ⟨hs₂.1.trans hv.1, hv.2⟩).1.1, hz2 v ⟨hv.1, hv.2.le⟩⟩
  -- the side
  have he : e = d.s.opp := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (hside.2.and_eventually hreach).exists
    obtain ⟨a1, a2, a3, -⟩ := harc v ⟨hs₂.1.trans hv.1, hv.2⟩
    have hz := hview v hv
    set z := stand X v - x₀ with hzd
    unfold Flattening.height at hu
    rw [a3] at hu
    have h3 : 0 < z.im := by
      rcases hz.1.lt_or_eq with h | h
      · exact h
      exfalso
      have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
      have h4 := hz.2
      rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h4
      have h5 := f1 z.re h4
      rw [← e1, flat_im] at h5
      have h6 : (f.F (seat d x₀ z)).im = 0 := by
        rcases mul_eq_zero.1 h5 with h | h
        · exact absurd (by rw [h]; simp) (sign_ne d.s)
        · exact h
      rw [h6, mul_zero] at hu; exact lt_irrefl _ hu
    have h4 := (f3 z hz).1 h3
    rw [flat_im] at h4
    generalize (f.F (seat d x₀ z)).im = b at hu h4
    cases e <;> cases hs : d.s <;> rw [hs] at h4 <;> simp only [Side.sign] at hu h4 <;> first | rfl | (exfalso; linarith)
  have hC1 : (n : ℝ) = m₀ := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (hb2.and hreach).exists
    obtain ⟨a1, a2, a3, a4⟩ := harc v ⟨hs₂.1.trans hv.1, hv.2⟩
    have hz := hview v hv
    set z := stand X v - x₀ with hzd
    have hz1 : z ∈ base r₁ := a1
    have h0b : (0 : ℂ) ∈ base r₁ := by simpa using real_mem_base h0I
    have h3 := (f3 z hz).2 a2
    have h4 : 0 ≤ (flat d x₀ f z).im := by
      rcases hz.1.lt_or_eq with h | h
      · exact ((f3 z hz).1 h).le
      have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
      have h4 := hz.2
      rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h4
      have h5 := f1 z.re h4
      rw [← e1] at h5; exact h5.ge
    have hne : seat d x₀ z ≠ A.pos s' := fun h => a2 (hS.chart.inj hz1 h0b (h.trans hs0.symm))
    have h5 : flat d x₀ f z ≠ 0 := by
      refine mul_ne_zero (sign_ne _) fun h => hne (f.F.injective ?_)
      rw [h, hf.2.1]
    unfold Flattening.angle at hu
    rw [a3, a4, ← hpos, he, (hS.chart.pair.2 _ hz1 _ h0b a2).2, (hf.1.2 _ (mem_univ _) _ (mem_univ _) hne).2] at hu
    have h6 : (n : ℝ) * fullTurn = m₀ * fullTurn := by
      cases hs : d.s <;> simp only [hs, sel_left, sel_right, opp_left, opp_right, Flattening.halfArg] at hu h3
      · have h7 : -f.F (seat d x₀ z) = flat d x₀ f z := by rw [flat, hs]; simp [Side.sign]
        rw [h7] at hu; linarith
      · have h7 : f.F (seat d x₀ z) = flat d x₀ f z := by rw [flat, hs]; simp [Side.sign]
        rw [h7, arg_star_neg h5 h4] at hu; linarith
    have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact mul_right_cancel₀ hT h6
  subst he
  refine ⟨D, ⟨⟨hla, hlc, hpos⟩, f, hf, hside, m, n, ⟨hb1, hb2⟩, hD⟩, ?_⟩
  have hD' : D = C.offset - A.offset + (d.s.select π 0 - c) * chi k := by
    have h3 : ((n - m : ℤ) : ℝ) * fullTurn = d.s.select π 0 - c := by push_cast; rw [hC1]; linarith
    rw [hD, ← h3]; unfold period fullTurn; ring
  rw [hD', hP.offset]
  cases hs : d.s <;> rw [hs] at hc <;> simp only [opp_left, opp_right, sel_left, sel_right, Side.sign] at hc ⊢ <;> linarith

end IGBlueprint.Lib.N62_8Fin
