import IGBlueprint.Lib.N65_3FinBck
import IGBlueprint.Lib.N43_3FinWord

/-!
# Node 65.3: the height gap at a backward wall

`back_height`, `back_zero`: see `N65_3FinBck`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin

variable {k θ q t x₀ s' t' : ℝ} {U : Window} {h : Fld U} {w : Word} {X : Stage} {g : HField} {d : Receiver} {A C : Passage}
  {S : Set Sample}

/-- **The height gap at a backward wall of the weight `q`.** -/
theorem back_height (hk : flowing k) (hG : StageGood k S w X g) (hP : Pic k θ h w X g d q A C t x₀ s' t') (hrule : A.rule C k s' t')
    (hA : Banked k h A s') (hC : ∀ᶠ r in 𝓝 t', Banked k h C r) :
    ∃ D, A.signed C k s' t' d.s D ∧ d.s.sign * D = -(period k + lam k * q) := by
  obtain ⟨δ, hδ, hI, hP'⟩ := hP.flip
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := exists_seat hP' one_pos
  have hT := side_back hI hS
  obtain ⟨c, hc, r₂, hr₂, hcA⟩ := wall_back hk hG.reads hP hI hS hA
  obtain ⟨⟨e, D, hsg⟩, -, -⟩ := hrule
  obtain ⟨⟨hla, hlc, hpos⟩, f, hf, hside, m, n, ⟨hb1, hb2⟩, hD⟩ := hsg
  obtain ⟨r, hr, m₀, f1, f2, f3⟩ := flatB_turn hI hS hf
  obtain ⟨s₁, hs₁, σ, hσt, hσ, harc⟩ := arc_arg hk hG hP' hS hC hlc
  have h0I : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith [hT.pos], hT.pos⟩
  have hs0 : seat d x₀ 0 = A.pos s' := by
    have := (hT.mem 0 h0I).2
    rwa [Complex.ofReal_zero, hT.at_] at this
  have hπ := Real.pi_pos
  -- the wall
  have hA1 : fullTurn * m = c + m₀ * fullTurn - d.s.opp.select π 0 := by
    have hcont : Tendsto (fun x : ℝ => -ρ (d.s.opp.sign * x)) (𝓝[>] 0) (𝓝 s') := by
      have h5 := hT.time.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
      rw [ContinuousAt, hT.at_] at h5
      have h6 : Tendsto (fun x : ℝ => d.s.opp.sign * x) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℝ => d.s.opp.sign * x) (𝓝 0) (𝓝 (d.s.opp.sign * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      exact h5.comp h6
    set e₀ := min r r₂ with he₀
    have he0 : 0 < e₀ := lt_min hr.1 hr₂.1
    have hin : ∀ x ∈ Ioo 0 e₀, d.s.opp.sign * x ∈ Ioo (-e₀) e₀ ∧ d.s.opp.sign * x ≠ 0 ∧ s' < -ρ (d.s.opp.sign * x) := fun x hx => by
      have h7 : d.s.opp.sign * x ∈ Ioo (-e₀) e₀ ∧ d.s.opp.sign * x ≠ 0 := by
        cases d.s <;> simp only [Side.opp, Side.sign] <;> exact ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, by
          intro h; linarith [hx.1]⟩
      refine ⟨h7.1, h7.2, ?_⟩
      have h8 : d.s.opp.sign * x ∈ Ioo (-r₁) r₁ :=
        Ioo_subset_Ioo (neg_le_neg ((min_le_left _ _).trans hr.2)) ((min_le_left _ _).trans hr.2) h7.1
      have h9 : ∀ a ∈ Ioo (-r₁) r₁, ∀ b ∈ Ioo (-r₁) r₁, a < b → d.s.opp.sign * -ρ a < d.s.opp.sign * -ρ b := fun a ha b hb hab =>
        hT.mono ha hb hab
      rw [← hT.at_]
      cases hs : d.s <;> rw [hs] at h8 h9 <;> simp only [Side.opp, Side.sign] at h8 h9 ⊢
      · have := h9 0 h0I _ h8 (by linarith [hx.1]); linarith
      · have := h9 _ h8 0 h0I (by linarith [hx.1]); linarith
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f.angle A s' (-ρ (d.s.opp.sign * x)) = fullTurn * m := by
      refine (tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩).eventually hb1
      filter_upwards [Ioo_mem_nhdsGT he0] with x hx using (hin x hx).2.2
    obtain ⟨x, hx1, hx⟩ := (hev.and (Ioo_mem_nhdsGT he0)).exists
    obtain ⟨i1, i2, i3⟩ := hin x hx
    set y := d.s.opp.sign * x with hy
    have iy : y ∈ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) i1
    have iy2 : y ∈ Ioo (-r₂) r₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) i1
    have i0 : (0 : ℝ) ∈ Ioo (-r₂) r₂ := ⟨by linarith [hr₂.1], hr₂.1⟩
    have hat : -ρ 0 = s' := hT.at_
    have h7 : A.arg s' (-ρ y) = L 0 (y : ℝ) + c := by
      rcases lt_or_gt_of_ne i2 with hlt | hgt
      · have h8 := hcA y iy2 0 i0 hlt
        rw [hat, min_eq_right i3.le, max_eq_left i3.le] at h8
        rw [h8, (hT.pair.2 _ (real_mem_base (Ioo_subset_Ioo (neg_le_neg hr.2) hr.2 iy)) _ (real_mem_base h0I)
          (by exact_mod_cast i2)).2, Complex.ofReal_zero]
      · have h8 := hcA 0 i0 y iy2 hgt
        rwa [hat, min_eq_left i3.le, max_eq_right i3.le, Complex.ofReal_zero] at h8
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
    obtain ⟨δ', hδ', hev⟩ := Metric.mem_nhdsWithin_iff.1 (h3.eventually (gt_mem_nhds hr.1))
    refine ⟨max s₁ (t - δ' / 2), ⟨le_max_left _ _, max_lt hst (by linarith)⟩, fun u hu => hev ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, le_max_right s₁ (t - δ' / 2)]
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
  have he : e = d.s := by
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
      rw [← e1, flatB_im] at h5
      have h6 : (f.F (seat d x₀ z)).im = 0 := by
        rcases mul_eq_zero.1 h5 with h | h
        · exact absurd (by rw [h]; simp) (sign_ne d.s.opp)
        · exact h
      rw [h6, mul_zero] at hu; exact lt_irrefl _ hu
    have h4 := (f3 z hz).1 h3
    rw [flatB_im] at h4
    generalize (f.F (seat d x₀ z)).im = b at hu h4
    cases e <;> cases hs : d.s <;> rw [hs] at h4 <;> simp only [Side.opp, Side.sign] at hu h4 <;> first | rfl | (exfalso; linarith)
  have hC1 : (n : ℝ) = m₀ - d.s.sign := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (hb2.and hreach).exists
    obtain ⟨a1, a2, a3, a4⟩ := harc v ⟨hs₂.1.trans hv.1, hv.2⟩
    have hz := hview v hv
    set z := stand X v - x₀ with hzd
    have hz1 : z ∈ base r₁ := a1
    have h0b : (0 : ℂ) ∈ base r₁ := by simpa using real_mem_base h0I
    have h3 := (f3 z hz).2 a2
    have h4 : 0 ≤ (flatB d x₀ f z).im := by
      rcases hz.1.lt_or_eq with h | h
      · exact ((f3 z hz).1 h).le
      have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
      have h4 := hz.2
      rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h4
      have h5 := f1 z.re h4
      rw [← e1] at h5; exact h5.ge
    have hne : seat d x₀ z ≠ A.pos s' := fun h => a2 (hT.inj hz1 h0b (h.trans hs0.symm))
    have h5 : flatB d x₀ f z ≠ 0 := by
      refine mul_ne_zero (sign_ne _) fun h => hne (f.F.injective ?_)
      rw [h, hf.2.1]
    unfold Flattening.angle at hu
    rw [a3, a4, ← hpos, he, (hT.pair.2 _ hz1 _ h0b a2).2, (hf.1.2 _ (mem_univ _) _ (mem_univ _) hne).2] at hu
    have h6 : (n : ℝ) * fullTurn = (m₀ - d.s.sign) * fullTurn := by
      have hT' : fullTurn = 2 * π := rfl
      cases hs : d.s <;> simp only [hs, sel_left, sel_right, opp_left, opp_right, Flattening.halfArg] at hu h3 ⊢
      · have h7 : f.F (seat d x₀ z) = flatB d x₀ f z := by rw [flatB, hs]; simp [Side.opp, Side.sign]
        rw [h7, arg_star_neg h5 h4] at hu
        simp only [Side.sign]; linarith
      · have h7 : -f.F (seat d x₀ z) = flatB d x₀ f z := by rw [flatB, hs]; simp [Side.opp, Side.sign]
        rw [h7] at hu
        simp only [Side.sign]; linarith
    have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact mul_right_cancel₀ hT h6
  subst he
  refine ⟨D, ⟨⟨hla, hlc, hpos⟩, f, hf, hside, m, n, ⟨hb1, hb2⟩, hD⟩, ?_⟩
  have hD' : D = C.offset - A.offset + (d.s.opp.select π 0 - c - d.s.sign * fullTurn) * chi k := by
    have h3 : ((n - m : ℤ) : ℝ) * fullTurn = d.s.opp.select π 0 - c - d.s.sign * fullTurn := by push_cast; rw [hC1]; linarith
    rw [hD, ← h3]; unfold period fullTurn; ring
  rw [hD', hP.offset]
  have hp : period k = fullTurn * chi k := by unfold period fullTurn; ring
  rw [hp]
  cases hs : d.s <;> rw [hs] at hc <;> simp only [opp_left, opp_right, sel_left, sel_right, Side.sign] at hc ⊢ <;> linarith

/-- **At the weight `k - 4` the gap is zero.** -/
theorem back_zero (hk : flowing k) (hG : StageGood k S w X g) (hP : Pic k θ h w X g d (k - 4) A C t x₀ s' t') (hrule : A.rule C k s' t')
    (hA : Banked k h A s') (hC : ∀ᶠ r in 𝓝 t', Banked k h C r) : A.signed C k s' t' d.s 0 := by
  obtain ⟨D, h1, h2⟩ := back_height hk hG hP hrule hA hC
  have h3 := N43_3Fin.period_dual k hk.1
  have h4 : d.s.sign * D = 0 := by rw [h2, h3]; ring
  have h5 : D = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd (by rw [h]; simp) (sign_ne d.s)
    · exact h
  rwa [h5] at h1

end IGBlueprint.Lib.N65_3Fin
