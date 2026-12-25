import IGBlueprint.Lib.NoCrossLocal
import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N27_1_ExpTurn
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_5BankMatch

/-!
# Three strands through one point
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

private theorem sec_contAt {a : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {s : ℝ} (h : Sec a S s) : ContinuousAt a s := by
  obtain ⟨w, hw, hc, -⟩ := h
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- No cycle of sides: `v` comes from the side `e` of `u`, `w` from the side `e` of `v` and from the other side of `u`. -/
private theorem three_cyc {u v w : ℝ → ℂ} {Su Sv Sw : ℝ → ℝ → ℝ} {su sv sw : ℝ} {e : Side} {D1 D2 D3 : ℤ}
    (hu : Sec u Su su) (hv : Sec v Sv sv) (hw : Sec w Sw sw) (h1 : u su = v sv) (h2 : v sv = w sw)
    (huv : Arr u v Su Sv su sv e D1) (hvw : Arr v w Sv Sw sv sw e D2) (huw : Arr u w Su Sw su sw e.opp D3)
    (hon : OnS v u sv su e.opp) : False := by
  obtain ⟨f, hf⟩ := hvw
  obtain ⟨g, hg⟩ := huv
  have huw' := arr_chart hu hw (h1.trans h2) huw hg.1
  have hon' := onS_chart hv hu h1.symm hon hf.1
  have hsg : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have hf0 : f.F (Complex.exp (v sv)) = 0 := hf.1.2.1
  have hg0 : g.F (Complex.exp (v sv)) = 0 := by rw [← h1]; exact hg.1.2.1
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun z => g.F (f.F.symm z) := ⟨_, rfl⟩
  have hφc : Continuous φ := by rw [hφ]; exact g.F.continuous.comp f.F.symm.continuous
  have hφf : ∀ z : ℂ, φ (f.F z) = g.F z := fun z => by rw [hφ]; simp
  have hφ0 : φ 0 = 0 := by
    have := hφf (Complex.exp (v sv))
    rwa [hf0, hg0] at this
  -- the strand `u` covers a neighbourhood of zero on the real line of the chart `g`
  obtain ⟨N, hN, hmono, him⟩ := hg.1.2.2
  obtain ⟨wu, hwu, huc, -⟩ := hu
  have hev : ∀ᶠ t in 𝓝 su, t ∈ N ∧ 0 ≤ ht f e.opp u t ∧ t ∈ Ioo (su - wu) (su + wu) := by
    filter_upwards [hN, hon', Ioo_mem_nhds (show su - wu < su by linarith) (show su < su + wu by linarith)]
      with t a b c using ⟨a, b, c⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ t ∈ Icc (su - η / 2) (su + η / 2), t ∈ N ∧ 0 ≤ ht f e.opp u t ∧ t ∈ Ioo (su - wu) (su + wu) := by
    intro t htI
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t => (g.F (Complex.exp (u t))).re := ⟨_, rfl⟩
  have hkc : ContinuousOn k (Icc (su - η / 2) (su + η / 2)) := by
    rw [hk]
    refine Complex.continuous_re.comp_continuousOn (g.F.continuous.comp_continuousOn
      (Complex.continuous_exp.comp_continuousOn (huc.mono fun t htI => ?_)))
    exact Ioo_subset_Icc_self (hI t htI).2.2
  have hk0 : k su = 0 := by rw [hk]; simp only [h1, hg0, Complex.zero_re]
  have m0 : su ∈ Icc (su - η / 2) (su + η / 2) := ⟨by linarith, by linarith⟩
  have m1 : su - η / 2 ∈ Icc (su - η / 2) (su + η / 2) := ⟨le_rfl, by linarith⟩
  have m2 : su + η / 2 ∈ Icc (su - η / 2) (su + η / 2) := ⟨by linarith, le_rfl⟩
  have k1 : k (su - η / 2) < 0 := by
    have := hmono (hI _ m1).1 (hI _ m0).1 (show su - η / 2 < su by linarith)
    rw [← hk0, hk]
    exact this
  have k2 : 0 < k (su + η / 2) := by
    have := hmono (hI _ m0).1 (hI _ m2).1 (show su < su + η / 2 by linarith)
    rw [← hk0, hk]
    exact this
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ k (su - η / 2) ≤ -δ ∧ δ ≤ k (su + η / 2) := by
    refine ⟨min (-k (su - η / 2)) (k (su + η / 2)), lt_min (by linarith) k2, ?_, min_le_right _ _⟩
    have := min_le_left (-k (su - η / 2)) (k (su + η / 2))
    linarith
  obtain ⟨ρ, hρ, hρφ⟩ := Metric.continuousAt_iff.1 hφc.continuousAt δ hδ
  -- the half disc on the side `e` of `v` has no point of `u`
  set V : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < -e.sign * z.im} with hV
  have hVc : IsPreconnected V := by
    have e1 : V = Metric.ball (0 : ℂ) ρ ∩ {z | 0 < ((-e.sign) • Complex.imLm) z} := by
      ext z
      simp [hV]
    rw [e1]
    exact ((convex_ball _ _).inter (convex_halfSpace_gt ((-e.sign) • Complex.imLm).isLinear 0)).isPreconnected
  have hne : ∀ z ∈ V, -e.sign * (φ z).im ≠ 0 := by
    intro z hz h0
    have hs0 : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
    have him0 : (φ z).im = 0 := (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 hs0)
    have hnz : ‖φ z‖ < δ := by
      have := hρφ (show dist z 0 < ρ by rw [dist_zero_right]; exact hz.1)
      rwa [hφ0, dist_zero_right] at this
    have hre := abs_lt.1 ((Complex.abs_re_le_norm (φ z)).trans_lt hnz)
    obtain ⟨t, htI, htk⟩ := intermediate_value_Icc (show su - η / 2 ≤ su + η / 2 by linarith) hkc
      (show (φ z).re ∈ Icc (k (su - η / 2)) (k (su + η / 2)) from ⟨by linarith [hre.1], by linarith [hre.2]⟩)
    have h3 : g.F (Complex.exp (u t)) = φ z := by
      refine Complex.ext ?_ ?_
      · rw [hk] at htk; exact htk
      · rw [him t (hI t htI).1, him0]
    have h4 : f.F (Complex.exp (u t)) = z := by
      rw [hφ] at h3
      rw [g.F.injective h3]
      simp
    have h5 := (hI t htI).2.1
    rw [ht, opp_sign, h4, neg_neg] at h5
    have h6 := hz.2
    linarith
  have hcl : ∀ z : ℂ, ‖z‖ < ρ → 0 ≤ -e.sign * z.im → z ∈ closure V := by
    intro z hz hz0
    have ht0 : Tendsto (fun r : ℝ => z + ((-e.sign * r : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun r : ℝ => z + ((-e.sign * r : ℝ) : ℂ) * Complex.I) := by fun_prop
      have := hc.tendsto 0
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht0 ?_
    filter_upwards [ht0.norm.eventually (Iio_mem_nhds hz), self_mem_nhdsWithin] with r hr hr0
    refine ⟨hr, ?_⟩
    have hr1 : (0 : ℝ) < r := hr0
    have : -e.sign * (z + ((-e.sign * r : ℝ) : ℂ) * Complex.I).im = -e.sign * z.im + r := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero]
      linear_combination r * hsg
    rw [this]
    linarith
  have hsmall : ∀ {b : ℝ → ℂ} {t0 : ℝ}, ContinuousAt b t0 → b t0 = v sv →
      ∀ᶠ t in 𝓝[<] t0, ‖f.F (Complex.exp (b t))‖ < ρ := by
    intro b t0 hb hb0
    have hc : ContinuousAt (fun t => f.F (Complex.exp (b t))) t0 :=
      f.F.continuous.continuousAt.comp (Complex.continuous_exp.continuousAt.comp hb)
    have h3 : Tendsto (fun t => f.F (Complex.exp (b t))) (𝓝 t0) (𝓝 0) := by
      have := hc.tendsto
      rwa [hb0, hf0] at this
    exact nhdsWithin_le_nhds (h3.norm.eventually (Iio_mem_nhds (by simpa using hρ)))
  -- `v` shows the side of the image of the half disc
  have hcont : Continuous (fun z => -e.sign * (φ z).im) := continuous_const.mul (Complex.continuous_im.comp hφc)
  obtain ⟨N', hN', -, him'⟩ := hf.1.2.2
  have hpos : ∀ z ∈ V, 0 < -e.sign * (φ z).im := by
    obtain ⟨t, h3, h4, h5⟩ := (hg.2.2.1.and_eventually ((hsmall (sec_contAt hv) rfl).and
      (nhdsWithin_le_nhds hN' : ∀ᶠ t in 𝓝[<] sv, t ∈ N'))).exists
    intro z hz
    by_contra hcon
    have hz' : -e.sign * (φ z).im < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hne z hz)
    have hall : ∀ y ∈ V, -e.sign * (φ y).im ≤ 0 := by
      intro y hy
      by_contra hy0
      obtain ⟨c, hc, hc0⟩ := hVc.intermediate_value hz hy hcont.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hz'.le, (not_le.1 hy0).le⟩)
      exact hne c hc hc0
    have hmem := hcl (f.F (Complex.exp (v t))) h4 (by simp [him' t h5])
    have h6 := closure_minimal (t := {y | -e.sign * (φ y).im ≤ 0}) hall (isClosed_le hcont continuous_const) hmem
    rw [mem_ofPred_eq, hφf] at h6
    exact absurd h3 (not_lt.2 h6)
  -- `w` is on the two sides
  obtain ⟨t, h3, h4, h5⟩ := (huw'.2.2.1.and_eventually
    ((hsmall (sec_contAt hw) h2.symm).and hf.2.1)).exists
  have h6 := closure_minimal (t := {y | 0 ≤ -e.sign * (φ y).im}) (fun y hy => (hpos y hy).le)
    (isClosed_le continuous_const hcont) (hcl (f.F (Complex.exp (w t))) h4 h5)
  rw [mem_ofPred_eq, hφf] at h6
  rw [ht, opp_sign, neg_neg] at h3
  linarith

private theorem exp_ne_of_close {z w : ℂ} (h : z ≠ w) (hn : ‖z - w‖ < 2 * π) : Complex.exp z ≠ Complex.exp w := by
  intro he
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : z - w = (n : ℂ) * (2 * π * Complex.I) := by rw [hn']; ring
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h (sub_eq_zero.1 (by simpa using h1))
  have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [h1] at hn
  simp only [norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_of_pos Real.pi_pos] at hn
  exact absurd hn (not_lt.2 (le_mul_of_one_le_left (by positivity) h2))

private theorem lam_symm {f : Flattening} (hf : PairLift univ f.F f.L) {z w : ℂ} (h : Complex.exp z ≠ Complex.exp w)
    (him : |w.im - z.im| < π) : Lam f z w = Lam f w z := by
  simp only [Lam]
  rw [(hf.2 _ (mem_univ _) _ (mem_univ _) h).2, IGBlueprint.Lib.N27_1.Q025.expTurn_comm him]

/-- The half argument on the upper closed half plane, from the one on the lower closed half plane. -/
private theorem halfArg_flip {X : ℂ} (hX : X ≠ 0) (him : 0 ≤ X.im) :
    Flattening.halfArg .right X = Flattening.halfArg .left (-X) + π := by
  rw [IGBlueprint.Lib.N27_3.halfArg_eq .right hX (by simpa [Side.sign] using him),
    IGBlueprint.Lib.N27_3.halfArg_eq .left (neg_ne_zero.2 hX) (by simpa [Side.sign] using him),
    Complex.neg_re, norm_neg, neg_div, Real.arccos_neg]
  simp only [Side.sign]
  ring

private theorem one_side {s : ℝ} {P Q : ℝ → Prop} (hP : ∀ᶠ u in 𝓝 s, P u) (hQ : ∀ᶠ u in 𝓝[<] s, Q u) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Icc (s - r) s, P u ∧ (u < s → Q u) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hP.and (eventually_nhdsWithin_iff.1 hQ))
  refine ⟨ε / 2, by linarith, fun u hu => ?_⟩
  have hd : dist u s < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact ⟨(h hd).1, fun hlt => (h hd).2 hlt⟩

/-- The integers add up over the middle strand `z`: `x` is above it, `y` below. -/
private theorem three_mid {x y z : ℝ → ℂ} {Sx Sy Sz : ℝ → ℝ → ℝ} {sx sy sz : ℝ} {Dxy Dxz Dzy : ℤ}
    (hx : Sec x Sx sx) (hy : Sec y Sy sy) (hz : Sec z Sz sz) (h1 : x sx = y sy) (h2 : x sx = z sz)
    (hxy : Meet x y Sx Sy sx sy .right Dxy) (hzx : Arr z x Sz Sx sz sx .left (-Dxz))
    (hzy : Arr z y Sz Sy sz sy .right Dzy) : Dxy = Dxz + Dzy := by
  obtain ⟨f, hfx⟩ := hzx
  have hfy := arr_chart hz hy (h2.symm.trans h1) hzy hfx.1
  have hf : PairLift univ f.F f.L := hfx.1.1
  have hf0 : f.F (Complex.exp (x sx)) = 0 := by rw [h2]; exact hfx.1.2.1
  obtain ⟨-, hxs, -, m, n, hD, hm, hb⟩ := hfx
  obtain ⟨-, hys, -, m', n', hD', hm', hb'⟩ := hfy
  have hmm : m = m' := by
    obtain ⟨u, a1, a2⟩ := (hm.and hm').exists
    have h3 : fullTurn * (m : ℝ) = fullTurn * (m' : ℝ) := a1.symm.trans a2
    have h4 : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    exact_mod_cast mul_left_cancel₀ h4 h3
  obtain ⟨w, hw, hGr, F0, hF0⟩ := hxy.toF
  have near : ∀ {a : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {s : ℝ}, Sec a S s → a s = x sx →
      ∀ᶠ u in 𝓝 s, ‖a u - x sx‖ < 1 ∧ ContinuousAt a u := by
    intro a S s ha has
    obtain ⟨wa, hwa, hac, -⟩ := ha
    have hc : ContinuousAt a s := hac.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have h3 : ∀ᶠ u in 𝓝 s, a u ∈ Metric.ball (x sx) 1 := by
      refine hc.tendsto.eventually (Metric.isOpen_ball.mem_nhds ?_)
      rw [has]
      exact Metric.mem_ball_self one_pos
    filter_upwards [h3, Ioo_mem_nhds (show s - wa < s by linarith) (show s < s + wa by linarith)] with u a1 a2
    exact ⟨by rwa [Metric.mem_ball, dist_eq_norm] at a1, hac.continuousAt (Icc_mem_nhds a2.1 a2.2)⟩
  obtain ⟨r1, hr1, H1⟩ := one_side (near hx rfl) (hxs.and hb)
  obtain ⟨r2, hr2, H2⟩ := one_side (near hy h1.symm) (hys.and hb')
  obtain ⟨r, hr, c1, c2, c3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r1 ∧ r ≤ r2 ∧ r ≤ w :=
    ⟨min r1 (min r2 w), lt_min hr1 (lt_min hr2 hw), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have X1 : ∀ u ∈ Icc (sx - r) sx, ‖x u - x sx‖ < 1 ∧ ContinuousAt x u := fun u hu =>
    (H1 u ⟨by linarith [hu.1], hu.2⟩).1
  have Y1 : ∀ v ∈ Icc (sy - r) sy, ‖y v - x sx‖ < 1 ∧ ContinuousAt y v := fun v hv =>
    (H2 v ⟨by linarith [hv.1], hv.2⟩).1
  have Xim : ∀ u ∈ Icc (sx - r) sx, 0 ≤ (f.F (Complex.exp (x u))).im := by
    intro u hu
    rcases hu.2.lt_or_eq with hlt | rfl
    · have := ((H1 u ⟨by linarith [hu.1], hu.2⟩).2 hlt).1
      simpa [ht, Side.sign] using this
    · rw [hf0, Complex.zero_im]
  have Yim : ∀ v ∈ Icc (sy - r) sy, (f.F (Complex.exp (y v))).im ≤ 0 := by
    intro v hv
    rcases hv.2.lt_or_eq with hlt | rfl
    · have := ((H2 v ⟨by linarith [hv.1], hv.2⟩).2 hlt).1
      simpa [ht, Side.sign] using this
    · rw [← h1, hf0, Complex.zero_im]
  obtain ⟨Q, hQd⟩ : ∃ Q : Set (ℝ × ℝ), Q = {p | p ∈ Icc (sx - r) sx ×ˢ Icc (sy - r) sy ∧ x p.1 ≠ y p.2} := ⟨_, rfl⟩
  have hQ : IsPreconnected Q := by
    rw [hQd]
    exact hGr (sx - r) sx (sy - r) sy (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (fun v hv => hv.2)
  have Qm : ∀ p ∈ Q, p.1 ∈ Icc (sx - r) sx ∧ p.2 ∈ Icc (sy - r) sy ∧ x p.1 ≠ y p.2 := by
    intro p hp
    rw [hQd] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have Qc : ∀ p ∈ Q, ‖x p.1 - y p.2‖ < 2 := by
    intro p hp
    have a1 := (X1 _ (Qm p hp).1).1
    have a2 := (Y1 _ (Qm p hp).2.1).1
    have e1 : x p.1 - y p.2 = (x p.1 - x sx) - (y p.2 - x sx) := by ring
    have := norm_sub_le (x p.1 - x sx) (y p.2 - x sx)
    rw [← e1] at this
    linarith
  have Qe : ∀ p ∈ Q, Complex.exp (y p.2) ≠ Complex.exp (x p.1) := by
    intro p hp
    refine exp_ne_of_close (Qm p hp).2.2.symm ?_
    rw [norm_sub_rev]
    linarith [Qc p hp, Real.pi_gt_three]
  have Qi : ∀ p ∈ Q, |(x p.1 - y p.2).im| < π := fun p hp =>
    (Complex.abs_im_le_norm _).trans_lt (by linarith [Qc p hp, Real.pi_gt_three])
  have QX : ∀ p ∈ Q, f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2)) ≠ 0 := fun p hp h =>
    Qe p hp (f.F.injective (sub_eq_zero.1 h)).symm
  have QXi : ∀ p ∈ Q, 0 ≤ Side.right.sign * (f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))).im := by
    intro p hp
    have a1 := Xim _ (Qm p hp).1
    have a2 := Yim _ (Qm p hp).2.1
    simp only [Side.sign, one_mul, Complex.sub_im]
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun p =>
      Flattening.halfArg .right (f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))) - Lam f (y p.2) (x p.1) :=
    ⟨_, rfl⟩
  have hGarg : ∀ p ∈ Q, ArgOf (G p) (x p.1 - y p.2) := by
    intro p hp
    have A := IGBlueprint.Lib.N27_3.argOf_halfArg .right (QX p hp) (QXi p hp)
    rw [← IGBlueprint.Lib.N27_3.halfArg_eq .right (QX p hp) (QXi p hp)] at A
    have B := (hf.2 (Complex.exp (y p.2)) (mem_univ _) (Complex.exp (x p.1)) (mem_univ _) (Qe p hp)).1
    have C := IGBlueprint.Lib.N27_1Q5.argOf_expTurn (u := y p.2) (w := x p.1) (Qi p hp)
    have BC := IGBlueprint.Lib.N29_1.argOf_product B C
    have h3 := IGBlueprint.Lib.N27_1Fin.argOf_div' A BC
    have hxy' : y p.2 - x p.1 ≠ 0 := sub_ne_zero.2 (Qm p hp).2.2.symm
    have hxy'' : x p.1 - y p.2 ≠ 0 := sub_ne_zero.2 (Qm p hp).2.2
    have hee : Complex.exp (x p.1) - Complex.exp (y p.2) ≠ 0 := sub_ne_zero.2 (Qe p hp).symm
    have hXX := QX p hp
    have e1 : (f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))) /
        ((f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))) / (Complex.exp (x p.1) - Complex.exp (y p.2)) *
          IGBlueprint.Lib.N4_2.dd Complex.exp (y p.2) (x p.1)) = x p.1 - y p.2 := by
      have e2 : IGBlueprint.Lib.N4_2.dd Complex.exp (y p.2) (x p.1) =
          (Complex.exp (x p.1) - Complex.exp (y p.2)) / (x p.1 - y p.2) := by
        rw [IGBlueprint.Lib.N4_2.dd, ite_eq_right (Qm p hp).2.2.symm, div_eq_div_iff hxy' hxy'']
        ring
      rw [e2, div_mul_div_cancel₀ hee, div_div_cancel₀ hXX]
    rw [e1] at h3
    rw [hG]
    exact h3
  have Qsub : Q ⊆ {p | p ∈ Icc (sx - w) (sx + w) ×ˢ (Icc (sy - w) (sy + w) ∩ Iic sy) ∧ x p.1 ≠ y p.2} := by
    intro p hp
    obtain ⟨a1, a2, a3⟩ := Qm p hp
    exact ⟨⟨⟨by linarith [a1.1], by linarith [a1.2]⟩, ⟨by linarith [a2.1], by linarith [a2.2]⟩, a2.2⟩, a3⟩
  have hGc : ContinuousOn G Q := by
    have cx : ContinuousOn (fun p : ℝ × ℝ => x p.1) Q := fun p hp =>
      ((X1 _ (Qm p hp).1).2.comp continuous_fst.continuousAt).continuousWithinAt
    have cy : ContinuousOn (fun p : ℝ × ℝ => y p.2) Q := fun p hp =>
      ((Y1 _ (Qm p hp).2.1).2.comp continuous_snd.continuousAt).continuousWithinAt
    have ex : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (x p.1)) Q := Complex.continuous_exp.comp_continuousOn cx
    have ey : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (y p.2)) Q := Complex.continuous_exp.comp_continuousOn cy
    have cX : ContinuousOn (fun p : ℝ × ℝ => f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))) Q :=
      (f.F.continuous.comp_continuousOn ex).sub (f.F.continuous.comp_continuousOn ey)
    have c1 : ContinuousOn (fun p : ℝ × ℝ =>
        Flattening.halfArg .right (f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2)))) Q := by
      have c0 : ContinuousOn (fun p : ℝ × ℝ => Side.right.sign * Real.arccos
          ((f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))).re /
            ‖f.F (Complex.exp (x p.1)) - f.F (Complex.exp (y p.2))‖)) Q :=
        continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
          ((Complex.continuous_re.comp_continuousOn cX).div cX.norm fun p hp => norm_ne_zero_iff.2 (QX p hp)))
      exact c0.congr fun p hp => IGBlueprint.Lib.N27_3.halfArg_eq .right (QX p hp) (QXi p hp)
    have c2 : ContinuousOn (fun p : ℝ × ℝ => f.L (Complex.exp (y p.2)) (Complex.exp (x p.1))) Q :=
      hf.1.comp (ey.prodMk ex) fun p hp => ⟨mem_univ _, mem_univ _, Qe p hp⟩
    have c3 := IGBlueprint.Lib.N27_1Q5.expTurn_cont cy cx Qi
    rw [hG]
    exact c1.sub (c2.add c3)
  have hE : ContinuousOn (fun p => G p - F0 p.1 p.2) Q := hGc.sub (hF0.lift.1.mono Qsub)
  have hint : ∀ p ∈ Q, ∀ q ∈ Q, ∃ k : ℤ, (G p - F0 p.1 p.2) - (G q - F0 q.1 q.2) = k * (2 * π) := by
    intro p hp q hq
    obtain ⟨i, hi⟩ := IGBlueprint.Lib.N27_5.argOf_sub_turns (hGarg p hp) (hF0.lift.2 p.1 p.2 (Qsub hp).1 (Qm p hp).2.2)
    obtain ⟨j, hj⟩ := IGBlueprint.Lib.N27_5.argOf_sub_turns (hGarg q hq) (hF0.lift.2 q.1 q.2 (Qsub hq).1 (Qm q hq).2.2)
    exact ⟨i - j, by rw [hi, hj]; push_cast; ring⟩
  have hconst := IGBlueprint.Lib.N27_5.const_of_turns hQ hE hint
  -- the row and the column of the meeting
  have mx : sx - r ∈ Icc (sx - r) sx := ⟨le_rfl, by linarith⟩
  have my : sy - r ∈ Icc (sy - r) sy := ⟨le_rfl, by linarith⟩
  have fl := hF0.left (sx - r) ⟨by linarith, by linarith⟩
  have fb := hF0.before (sy - r) ⟨by linarith, by linarith⟩
  have q1 : (sx - r, sy) ∈ Q := by
    rw [hQd]
    exact ⟨⟨mx, ⟨by linarith, le_rfl⟩⟩, fl.1⟩
  have q2 : (sx, sy - r) ∈ Q := by
    rw [hQd]
    exact ⟨⟨⟨by linarith, le_rfl⟩, my⟩, fb.1⟩
  have G1 : G (sx - r, sy) = Sx (sx - r) sx - fullTurn * n + π := by
    have hfy0 : f.F (Complex.exp (y sy)) = 0 := by rw [← h1]; exact hf0
    have hX : f.F (Complex.exp (x (sx - r))) ≠ 0 := by
      have := QX _ q1
      simpa [hfy0] using this
    have he : Complex.exp (x (sx - r)) ≠ Complex.exp (x sx) := by
      have := Qe _ q1
      simp only [← h1] at this
      exact this.symm
    have hi : |(x sx).im - (x (sx - r)).im| < π := by
      have := Qi _ q1
      simp only [← h1, Complex.sub_im] at this
      rwa [abs_sub_comm]
    have hbr := ((H1 (sx - r) ⟨by linarith, by linarith⟩).2 (by linarith)).2
    have hfl := halfArg_flip hX (Xim _ mx)
    have hsy := lam_symm hf he hi
    rw [hG]
    simp only [← h1, hf0, sub_zero]
    rw [hfl, ← hsy]
    linear_combination -hbr
  have G2 : G (sx, sy - r) = Sy (sy - r) sy - fullTurn * n' := by
    have hbr := ((H2 (sy - r) ⟨by linarith, by linarith⟩).2 (by linarith)).2
    rw [← h1] at hbr
    rw [hG]
    simp only [hf0, zero_sub]
    linear_combination -hbr
  have hfin := hconst _ q1 _ q2
  simp only [G1, G2, fl.2, fb.2, Side.sign, one_mul] at hfin
  have h5 : fullTurn * ((Dxy : ℝ) - ((n' : ℝ) - (n : ℝ))) = 0 := by linear_combination -hfin
  have h4 : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  have h6 : (Dxy : ℝ) = (n' : ℝ) - (n : ℝ) := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h4)
  have h7 : Dxy = n' - n := by exact_mod_cast h6
  omega

/-- Three strands through one point, one pair a contact: the integers add up, and the sides give an order. -/
theorem three {a b c : ℝ → ℂ} {Sa Sb Sc : ℝ → ℝ → ℝ} {s t r : ℝ} {eab ebc eac : Side} {Dab Dbc Dac : ℤ}
    (ha : Sec a Sa s) (hb : Sec b Sb t) (hc : Sec c Sc r)
    (hab : Meet a b Sa Sb s t eab Dab) (hbc : Meet b c Sb Sc t r ebc Dbc) (hac : Meet a c Sa Sc s r eac Dac)
    (hT : Touch a b Sa Sb s t eab Dab ∨ Touch b c Sb Sc t r ebc Dbc ∨ Touch a c Sa Sc s r eac Dac) :
    Dac = Dab + Dbc ∧ ¬(eab = ebc ∧ eac = eab.opp) := by
  have pab : a s = b t := hab.here
  have pbc : b t = c r := hbc.here
  have pac : a s = c r := hac.here
  have opp2 : ∀ e : Side, e.opp.opp = e := fun e => by cases e <;> rfl
  have hno : ¬(eab = ebc ∧ eac = eab.opp) := by
    rintro ⟨h1, h2⟩
    have hbc' : Meet b c Sb Sc t r eab Dbc := by rw [h1]; exact hbc
    have hac' : Meet a c Sa Sc s r eab.opp Dac := by rw [← h2]; exact hac
    have hca : Arr c a Sc Sa r s eab (-Dac) := by simpa only [opp2] using hac'.back
    rcases hT with T | T | T
    · exact three_cyc ha hb hc pab pbc hab.arr hbc'.arr hac'.arr T.onb
    · exact three_cyc hb hc ha pbc pac.symm hbc'.arr hca hab.back (by rw [h1]; exact T.onb)
    · exact three_cyc hc ha hb pac.symm pab hca hab.arr hbc'.back (by rw [← h2]; exact T.on)
  refine ⟨?_, hno⟩
  cases eab <;> cases ebc <;> cases eac
  · -- `c` above `b` above `a`
    have h := three_mid (Dxz := -Dbc) (Dzy := -Dab) hc ha hb pac.symm (pbc.symm) hac.symm
      (by rw [neg_neg]; exact hbc.arr) hab.back
    omega
  · exact absurd ⟨rfl, rfl⟩ hno
  · -- `b` above `c` above `a`
    have h := three_mid (Dxz := Dbc) (Dzy := -Dac) hb ha hc pab.symm pbc hab.symm hbc.back hac.back
    omega
  · -- `b` above `a` above `c`
    have h := three_mid (Dxz := -Dab) (Dzy := Dac) hb hc ha pbc pab.symm hbc
      (by rw [neg_neg]; exact hab.arr) hac.arr
    omega
  · -- `c` above `a` above `b`
    have h := three_mid (Dxz := -Dac) (Dzy := Dab) hc hb ha (pbc.symm) pac.symm hbc.symm
      (by rw [neg_neg]; exact hac.arr) hab.arr
    omega
  · -- `a` above `c` above `b`
    have h := three_mid (Dxz := Dac) (Dzy := -Dbc) ha hb hc pab pac hab hac.back hbc.back
    omega
  · exact absurd ⟨rfl, rfl⟩ hno
  · -- `a` above `b` above `c`
    exact three_mid ha hc hb pac pab hac hab.back hbc.arr

end IGBlueprint.NoCross
