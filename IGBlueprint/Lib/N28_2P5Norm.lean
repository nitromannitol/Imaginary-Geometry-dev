import IGBlueprint.Lib.N28_2P5Mob
import IGBlueprint.Lib.N28_2P5Nest

/-!
# Node 28.2, the landing chart: normalization of an extended Riemann map

`exists_norm`: let `Gh` be a Riemann map of `C` on the disc which extends injectively to an open arc `θ` of the
circle. Then it can be normalized to a chart of the half-plane with a rational base point such that a given
compact part of the disc with the arc lies in the inner cap of a nest of the countable family `Kn`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (ratC)

/-- The real Moebius maps which make an interval nearly symmetric. -/
theorem exists_sym {L L' R' R : ℝ} (h1 : L < L') (h2 : L' < 0) (h3 : 0 < R') (h4 : R' < R) :
    ∃ a b c : ℚ, 0 < a ∧ a < b ∧ b < c ∧ ∃ c₀ : ℝ, ∀ᶠ p in 𝓝 ((c₀, 1) : ℝ × ℝ),
      0 < p.2 ∧ 0 < p.2 + p.1 * L ∧ 0 < p.2 + p.1 * R ∧ -(a * (p.2 + p.1 * L')) < L' ∧
      R' < a * (p.2 + p.1 * R') ∧ L < -(c * (p.2 + p.1 * L)) ∧ c * (p.2 + p.1 * R) < R := by
  have hL : L < 0 := h1.trans h2
  have hR : 0 < R := h3.trans h4
  have hRL : 0 < R - L := by linarith
  set c₀ : ℝ := (L + R) / (-2 * L * R) with hc₀
  set T : ℝ := -2 * L * R / (R - L) with hT
  have hLR : 0 < -2 * L * R := by nlinarith
  have hTp : 0 < T := div_pos hLR hRL
  have e1 : 1 + c₀ * L = (R - L) / (2 * R) := by
    rw [hc₀]; field_simp [hL.ne, hR.ne']; ring
  have e2 : 1 + c₀ * R = (R - L) / (-2 * L) := by
    rw [hc₀]; field_simp [hL.ne, hR.ne']; ring
  have hcT : c₀ * T = (L + R) / (R - L) := by
    rw [hc₀, hT]; field_simp [hL.ne, hR.ne', hRL.ne']
  have k1 : -(T * (1 + c₀ * L')) < L' := by
    have : L' + T * (1 + c₀ * L') = 2 * R * (L' - L) / (R - L) := by
      rw [show T * (1 + c₀ * L') = T + (c₀ * T) * L' by ring, hcT, hT]; field_simp; ring
    have h5 : 0 < 2 * R * (L' - L) / (R - L) := div_pos (by nlinarith) hRL
    linarith
  have k2 : R' < T * (1 + c₀ * R') := by
    have : T * (1 + c₀ * R') - R' = 2 * (-L) * (R - R') / (R - L) := by
      rw [show T * (1 + c₀ * R') = T + (c₀ * T) * R' by ring, hcT, hT]; field_simp; ring
    have h5 : 0 < 2 * (-L) * (R - R') / (R - L) := div_pos (by nlinarith) hRL
    linarith
  have p1 : 0 < 1 + c₀ * L := by rw [e1]; exact div_pos hRL (by linarith)
  have p2 : 0 < 1 + c₀ * R := by rw [e2]; exact div_pos hRL (by linarith)
  have q1 : T * (1 + c₀ * L) = -L := by rw [e1, hT]; field_simp
  have q2 : T * (1 + c₀ * R) = R := by rw [e2, hT]; field_simp [hL.ne]
  -- the first rational number
  have hev : ∀ᶠ t in 𝓝 T, 0 < t ∧ -(t * (1 + c₀ * L')) < L' ∧ R' < t * (1 + c₀ * R') := by
    refine (lt_mem_nhds hTp).and (Filter.Eventually.and ?_ ?_)
    · exact ((show Continuous fun t : ℝ => -(t * (1 + c₀ * L')) by fun_prop).tendsto T).eventually_lt_const k1
    · exact ((show Continuous fun t : ℝ => t * (1 + c₀ * R') by fun_prop).tendsto T).eventually_const_lt k2
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show T - ε < T by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hb2
  obtain ⟨a1, a2, a3⟩ := hb a (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨a, b, c, by exact_mod_cast a1, by exact_mod_cast hb1, by exact_mod_cast hc1, c₀, ?_⟩
  have cont : ∀ (f : ℝ × ℝ → ℝ) (_ : Continuous f) (r : ℝ), f (c₀, 1) < r → ∀ᶠ p in 𝓝 ((c₀, 1) : ℝ × ℝ), f p < r :=
    fun f hf r h => (hf.tendsto _).eventually_lt_const h
  have cont' : ∀ (f : ℝ × ℝ → ℝ) (_ : Continuous f) (r : ℝ), r < f (c₀, 1) → ∀ᶠ p in 𝓝 ((c₀, 1) : ℝ × ℝ), r < f p :=
    fun f hf r h => (hf.tendsto _).eventually_const_lt h
  have hc1' : (0 : ℝ) < c := a1.trans (hb1.trans hc1)
  refine (cont' (fun p => p.2) (by fun_prop) 0 one_pos).and ((cont' (fun p => p.2 + p.1 * L) (by fun_prop) 0 p1).and
    ((cont' (fun p => p.2 + p.1 * R) (by fun_prop) 0 p2).and
    ((cont (fun p => -(a * (p.2 + p.1 * L'))) (by fun_prop) L' a2).and
    ((cont' (fun p => a * (p.2 + p.1 * R')) (by fun_prop) R' a3).and
    ((cont' (fun p => -(c * (p.2 + p.1 * L))) (by fun_prop) L ?_).and
    (cont (fun p => c * (p.2 + p.1 * R)) (by fun_prop) R ?_))))))
  · have := mul_lt_mul_of_pos_right hc2 p1
    change L < -(c * (1 + c₀ * L)); linarith
  · have := mul_lt_mul_of_pos_right hc2 p2
    change c * (1 + c₀ * R) < R; linarith

/-- The rational points are dense. -/
theorem exists_ratC {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) : ∃ i : ℚ × ℚ, ratC i ∈ U := by
  have h1 : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨z, hz⟩ := hne
  let f : ℝ × ℝ → ℂ := fun p => p.1 + p.2 * Complex.I
  have hf : Continuous f := by fun_prop
  obtain ⟨q, hq⟩ := h1.exists_mem_open (hU.preimage hf) ⟨(z.re, z.im), by
    change (z.re : ℂ) + z.im * Complex.I ∈ U
    rwa [Complex.re_add_im]⟩
  refine ⟨q, ?_⟩
  have : ratC q = f ((q.1 : ℝ), (q.2 : ℝ)) := by
    apply Complex.ext <;> simp [ratC, f]
  rw [this]; exact hq

/-- The position of the two parts of an arc on the real line. -/
theorem exists_side {f : ℝ → ℝ} {ρ ρ₁ : ℝ} (h0 : 0 < ρ) (h1 : ρ < ρ₁) (hf : ContinuousOn f (Icc (-ρ₁) ρ₁))
    (hi : InjOn f (Icc (-ρ₁) ρ₁)) : ∃ (L L' R' R : ℝ) (e : Side), L < L' ∧ L' < 0 ∧ 0 < R' ∧ R' < R ∧
      (∀ r ∈ Icc (-ρ) ρ, f r - f 0 ∈ Icc L' R') ∧ (∀ s ∈ Icc L R, ∃ r ∈ Icc (-ρ₁) ρ₁, f r - f 0 = s) ∧
      ∀ r ∈ Ico (-ρ) 0, ∀ m > 0, (f r - f 0) / m ∈ e.opp.ray := by
  have m1 : -ρ₁ ∈ Icc (-ρ₁) ρ₁ := ⟨le_rfl, by linarith⟩
  have m2 : -ρ ∈ Icc (-ρ₁) ρ₁ := ⟨by linarith, by linarith⟩
  have m3 : (0 : ℝ) ∈ Icc (-ρ₁) ρ₁ := ⟨by linarith, by linarith⟩
  have m4 : ρ ∈ Icc (-ρ₁) ρ₁ := ⟨by linarith, by linarith⟩
  have m5 : ρ₁ ∈ Icc (-ρ₁) ρ₁ := ⟨by linarith, le_rfl⟩
  have hsub : ∀ r ∈ Icc (-ρ) ρ, r ∈ Icc (-ρ₁) ρ₁ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hi with hm | hm
  · have a1 := hm m1 m2 (by linarith)
    have a2 := hm m2 m3 (by linarith)
    have a3 := hm m3 m4 h0
    have a4 := hm m4 m5 h1
    refine ⟨f (-ρ₁) - f 0, f (-ρ) - f 0, f ρ - f 0, f ρ₁ - f 0, .right, by linarith, by linarith, by linarith,
      by linarith, fun r hr => ?_, fun s hs => ?_, fun r hr m hm0 => ?_⟩
    · have b1 := hm.monotoneOn m2 (hsub r hr) hr.1
      have b2 := hm.monotoneOn (hsub r hr) m4 hr.2
      constructor <;> linarith
    · obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by linarith) hf (show s + f 0 ∈ Icc (f (-ρ₁)) (f ρ₁) by
        constructor <;> linarith [hs.1, hs.2])
      exact ⟨r, hr, by linarith⟩
    · have b1 := hm (hsub r ⟨hr.1, by linarith [hr.2]⟩) m3 hr.2
      have b2 : (f r - f 0) / m < 0 := div_neg_of_neg_of_pos (sub_neg.2 b1) hm0
      change 0 < (-1 : ℝ) * ((f r - f 0) / m)
      linarith
  · have a1 := hm m1 m2 (by linarith)
    have a2 := hm m2 m3 (by linarith)
    have a3 := hm m3 m4 h0
    have a4 := hm m4 m5 h1
    refine ⟨f ρ₁ - f 0, f ρ - f 0, f (-ρ) - f 0, f (-ρ₁) - f 0, .left, by linarith, by linarith, by linarith,
      by linarith, fun r hr => ?_, fun s hs => ?_, fun r hr m hm0 => ?_⟩
    · have b1 := hm.antitoneOn m2 (hsub r hr) hr.1
      have b2 := hm.antitoneOn (hsub r hr) m4 hr.2
      constructor <;> linarith
    · obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (by linarith) hf (show s + f 0 ∈ Icc (f ρ₁) (f (-ρ₁)) by
        constructor <;> linarith [hs.1, hs.2])
      exact ⟨r, hr, by linarith⟩
    · have b1 := hm (hsub r ⟨hr.1, by linarith [hr.2]⟩) m3 hr.2
      have b2 : 0 < (f r - f 0) / m := div_pos (sub_pos.2 b1) hm0
      change 0 < (1 : ℝ) * ((f r - f 0) / m)
      linarith

/-- The chart of the closed half-plane which `exists_norm` constructs: `χ` maps `H` onto `C`, and `n` is the inverse
on a given compact set `K` of the disc. The function `x` gives the real coordinates of the arc `θ`. -/
structure Normed (Gh : ℂ → ℂ) (C : Set ℂ) (θ : ℝ → ℂ) (K : Set ℂ) (ρ : ℝ) (u : ℂ) (e : Side) (N : Nest)
    (χ n : ℂ → ℂ) (x : ℝ → ℝ) : Prop where
  holo : DifferentiableOn ℂ χ H
  bij : BijOn χ H C
  base : χ Complex.I = u
  cont : ContinuousOn χ (closure (points N.outer.inside))
  inj : InjOn χ (closure (points N.outer.inside))
  maps : ∀ w ∈ closure (points N.outer.inside), χ w ∈ C ∨ χ w ∈ (Gh ∘ θ) '' Ioo (-1) 1
  flat : ∀ x ∈ N.outer.flat, χ x ∈ (Gh ∘ θ) '' Ioo (-1) 1
  xcont : ContinuousOn x (Icc (-ρ) ρ)
  xzero : x 0 = 0
  xside : ∀ r ∈ Ico (-ρ) 0, x r ∈ e.opp.ray
  xval : ∀ r ∈ Icc (-ρ) ρ, χ (x r) = Gh (θ r)
  ncont : ContinuousOn n K
  nzero : n (θ 0) = 0
  nup : ∀ z ∈ K, 0 ≤ (n z).im
  nval : ∀ z ∈ K, χ (n z) = Gh z
  inner : ∀ z ∈ K, n z ∈ closure (points N.inner.inside) ∧ n z ∉ value '' N.inner.edge.trace

theorem aff_pos {p q A B s : ℝ} (h1 : 0 < p + q * A) (h2 : 0 < p + q * B) (hs : s ∈ Icc A B) : 0 < p + q * s := by
  rcases le_total 0 q with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hs.1 h]
  · nlinarith [mul_le_mul_of_nonpos_left hs.2 h]

theorem mv_base {P : ℂ} {x : ℝ} (hP : 0 < P.im) :
    mv x (-(P - x).re / P.im) (Complex.normSq (P - x) / P.im) P = Complex.I := by
  have h1 : (P - x).im = P.im := by simp
  have h2 : P - x ≠ 0 := fun h => by rw [h] at h1; simp at h1; exact hP.ne h1
  have h3 : ((Complex.normSq (P - x) / P.im : ℝ) : ℂ) + ((-(P - x).re / P.im : ℝ) : ℂ) * (P - x) =
      -Complex.I * (P - x) := by
    have h4 : P - x = ((P - x).re : ℂ) + (P.im : ℂ) * Complex.I := by
      nth_rewrite 1 [← Complex.re_add_im (P - x)]; rw [h1]
    have h5 : (P.im : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    rw [Complex.normSq_apply, h1]
    set t := (P - x).re
    rw [h4]
    push_cast
    field_simp
    linear_combination ((P.im : ℂ) ^ 2) * Complex.I_sq
  rw [mv, h3]
  field_simp
  linear_combination -Complex.I_sq

theorem yy_surj {ω : ℂ} (hω : ‖ω‖ = 1) {P : ℂ} (hP : 0 < P.im) : ∃ z ∈ ball (0 : ℂ) 1, yy ω z = P := by
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  have h1 := mm_ball (x := 0) (c := 0) (d := 1) hω one_pos hP
  have h2 : ∀ w, mm ω 0 0 1 w = ω * (w - Complex.I) / (w + Complex.I) := fun w => by
    simp [mm, mN, mA]
  refine ⟨_, h1, mm_inj (x := 0) (c := 0) (d := 1) hω one_pos (yy_pos hω h1).le hP.le ?_⟩
  rw [h2 (yy ω _), cay_yy hω0 fun h => ?_]
  rw [mem_ball_zero_iff, h, hω] at h1
  exact lt_irrefl _ h1

/-- The choice of the rational base point and of the real Moebius map. -/
theorem exists_base {Gh : ℂ → ℂ} {C : Set ℂ} (hGd : DifferentiableOn ℂ Gh (ball 0 1)) (hGb : BijOn Gh (ball 0 1) C)
    {ω : ℂ} (hω : ‖ω‖ = 1) (x₁ : ℝ) {L L' R' R : ℝ} (l1 : L < L') (l2 : L' < 0) (l3 : 0 < R') (l4 : R' < R) :
    ∃ a b c : ℚ, 0 < a ∧ a < b ∧ b < c ∧ ∃ (γ δ : ℝ) (i : ℚ × ℚ), ∃ zP ∈ ball (0 : ℂ) 1, Gh zP = ratC i ∧
      mv x₁ γ δ (yy ω zP) = Complex.I ∧ 0 < δ ∧ 0 < δ + γ * L ∧ 0 < δ + γ * R ∧ -(a * (δ + γ * L')) < L' ∧
      R' < a * (δ + γ * R') ∧ L < -(c * (δ + γ * L)) ∧ c * (δ + γ * R) < R := by
  have hneb : ∀ z ∈ ball (0 : ℂ) 1, z ≠ ω := fun z hz h => by
    rw [mem_ball_zero_iff, h, hω] at hz; exact lt_irrefl _ hz
  obtain ⟨a, b, c, ha, hab, hbc, c₀, hev⟩ := exists_sym l1 l2 l3 l4
  let P₀ : ℂ := x₁ + (-c₀ + Complex.I) / (1 + c₀ ^ 2)
  let g : ℂ → ℝ × ℝ := fun P => (-(P - x₁).re / P.im, Complex.normSq (P - x₁) / P.im)
  have hq : (0 : ℝ) < 1 + c₀ ^ 2 := by positivity
  have e1 : (-c₀ + Complex.I) / (1 + c₀ ^ 2) = ((-c₀ / (1 + c₀ ^ 2) : ℝ) : ℂ) + ((1 / (1 + c₀ ^ 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp
  have hP₀i : P₀.im = 1 / (1 + c₀ ^ 2) := by
    simp only [P₀, e1, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  have hP₀r : (P₀ - x₁).re = -c₀ / (1 + c₀ ^ 2) := by
    simp only [P₀, e1, add_sub_cancel_left, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have hP₀pos : 0 < P₀.im := by rw [hP₀i]; positivity
  have hg₀ : g P₀ = (c₀, 1) := by
    have : (P₀ - x₁).im = P₀.im := by simp
    simp only [g, Complex.normSq_apply, this, hP₀i, hP₀r]
    refine Prod.ext ?_ ?_
    · simp only; field_simp
    · simp only; field_simp; ring
  have hgc : ContinuousAt g P₀ := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) hP₀pos.ne'
    · exact ContinuousAt.div (Complex.continuous_normSq.continuousAt.comp (by fun_prop)) (by fun_prop) hP₀pos.ne'
  have hev' : ∀ᶠ P in 𝓝 P₀, 0 < P.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hP₀pos
  have hev'' := (hgc.eventually (hg₀ ▸ hev)).and hev'
  obtain ⟨U, hU1, hU2, hU3⟩ := _root_.eventually_nhds_iff.1 hev''
  have hVo : IsOpen (ball (0 : ℂ) 1 ∩ yy ω ⁻¹' U) :=
    (yy_cont.mono fun z hz => hneb z hz).isOpen_inter_preimage isOpen_ball hU2
  obtain ⟨z₀, hz₀, hz₀'⟩ := yy_surj hω hP₀pos
  obtain ⟨i, zP, ⟨hzP, hzU⟩, hzi⟩ := exists_ratC
    (QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hGb.injOn hVo inter_subset_left)
    ⟨_, z₀, ⟨hz₀, show yy ω z₀ ∈ U from hz₀' ▸ hU3⟩, rfl⟩
  obtain ⟨hc, hPi⟩ := hU1 _ hzU
  exact ⟨a, b, c, ha, hab, hbc, _, _, i, zP, hzP, hzi, mv_base hPi, hc⟩

/-- **Normalization of an extended Riemann map.** -/
theorem exists_norm {Gh : ℂ → ℂ} {C : Set ℂ} (hGd : DifferentiableOn ℂ Gh (ball 0 1)) (hGb : BijOn Gh (ball 0 1) C)
    {θ : ℝ → ℂ} (θc : ContinuousOn θ (Ioo (-1) 1)) (θi : InjOn θ (Ioo (-1) 1))
    (θs : ∀ r ∈ Ioo (-1 : ℝ) 1, θ r ∈ sphere (0 : ℂ) 1)
    (hc : ContinuousOn Gh (ball 0 1 ∪ θ '' Ioo (-1) 1)) (hi : InjOn Gh (ball 0 1 ∪ θ '' Ioo (-1) 1))
    {K : Set ℂ} (hK : IsCompact K) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hKs : K ⊆ ball 0 1 ∪ θ '' Icc (-ρ) ρ) :
    ∃ (i : ℚ × ℚ) (e : Side), ∃ N ∈ Kn, ∃ (χ n : ℂ → ℂ) (x : ℝ → ℝ), Normed Gh C θ K ρ (ratC i) e N χ n x := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  set ρ₁ := (1 + ρ) / 2 with hρ₁
  set ρ₂ := (1 + ρ₁) / 2 with hρ₂
  have r1 : ρ < ρ₁ := by linarith
  have r2 : ρ₁ < ρ₂ := by linarith
  have r3 : ρ₂ < 1 := by linarith
  set ω := θ ρ₂ with hωd
  have hsub : ∀ r ∈ Icc (-ρ₁) ρ₁, r ∈ Ioo (-1 : ℝ) 1 := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsub' : ∀ r ∈ Icc (-ρ) ρ, r ∈ Icc (-ρ₁) ρ₁ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hω : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.1 (θs _ ⟨by linarith, r3⟩)
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  have hne : ∀ r ∈ Icc (-ρ₁) ρ₁, θ r ≠ ω := fun r hr h =>
    absurd (θi (hsub r hr) ⟨by linarith, r3⟩ h) (by linarith [hr.2] : r < ρ₂).ne
  have hneb : ∀ z ∈ ball (0 : ℂ) 1, z ≠ ω := fun z hz h => by
    rw [mem_ball_zero_iff, h, hω] at hz; exact lt_irrefl _ hz
  let f : ℝ → ℝ := fun r => (yy ω (θ r)).re
  have hf : ∀ r ∈ Icc (-ρ₁) ρ₁, yy ω (θ r) = f r := fun r hr => yy_real hω (θs r (hsub r hr))
  have hfc : ContinuousOn f (Icc (-ρ₁) ρ₁) :=
    Complex.continuous_re.comp_continuousOn (yy_cont.comp (θc.mono hsub) fun r hr => hne r hr)
  have hfi : InjOn f (Icc (-ρ₁) ρ₁) := fun r hr r' hr' h => by
    have h1 : yy ω (θ r) = yy ω (θ r') := by rw [hf r hr, hf r' hr', h]
    have h2 := cay_yy hω0 (hne r hr)
    rw [h1, cay_yy hω0 (hne r' hr')] at h2
    exact (θi (hsub r' hr') (hsub r hr) h2).symm
  obtain ⟨L, L', R', R, e, l1, l2, l3, l4, hin, hsur, hside⟩ := exists_side hρ0 r1 hfc hfi
  set x₁ := f 0 with hx₁
  obtain ⟨a, b, c, ha, hab, hbc, γ, δ, i, zP, hzP, hzi, hbase, c1, c2, c3, c4, c5, c6, c7⟩ :=
    exists_base hGd hGb hω x₁ l1 l2 l3 l4
  -- the real part of the map
  have hden : ∀ s ∈ Icc L R, 0 < δ + γ * s := fun s hs => aff_pos c2 c3 hs
  have hs1 : ∀ r ∈ Icc (-ρ) ρ, f r - x₁ ∈ Icc L R := fun r hr =>
    ⟨l1.le.trans (hin r hr).1, (hin r hr).2.trans l4.le⟩
  have hR' : 0 < δ + γ * R' := hden _ ⟨by linarith, l4.le⟩
  have hL' : 0 < δ + γ * L' := hden _ ⟨l1.le, by linarith⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hyθ : ∀ r ∈ Icc (-ρ₁) ρ₁, yy ω (θ r) = ((x₁ + (f r - x₁) : ℝ) : ℂ) := fun r hr => by
    rw [hf r hr]; congr 1; ring
  let x : ℝ → ℝ := fun r => (f r - x₁) / (δ + γ * (f r - x₁))
  let n : ℂ → ℂ := mv x₁ γ δ ∘ yy ω
  let m : ℂ → ℂ := mm ω x₁ γ δ
  have hnθ : ∀ r ∈ Icc (-ρ₁) ρ₁, n (θ r) = x r := fun r hr => by
    change mv x₁ γ δ (yy ω (θ r)) = _
    rw [hyθ r hr, mv_real]
  have hdθ : ∀ r ∈ Icc (-ρ₁) ρ₁, f r - x₁ ∈ Icc L R → (δ : ℂ) + γ * (yy ω (θ r) - x₁) ≠ 0 := fun r hr h => by
    rw [hf r hr]
    exact_mod_cast (hden _ h).ne'
  have hKd : ∀ z ∈ K, z ≠ ω ∧ (δ : ℂ) + γ * (yy ω z - x₁) ≠ 0 := fun z hz => by
    rcases hKs hz with h | ⟨r, hr, rfl⟩
    · exact ⟨hneb z h, mv_den c1 (yy_pos hω h)⟩
    · exact ⟨hne r (hsub' r hr), hdθ r (hsub' r hr) (hs1 r hr)⟩
  have hmn : ∀ z, z ≠ ω → (δ : ℂ) + γ * (yy ω z - x₁) ≠ 0 → m (n z) = z := fun z h1 h2 => by
    change mm ω x₁ γ δ (mv x₁ γ δ (yy ω z)) = z
    rw [mm_mv c1 h2, cay_yy hω0 h1]
  have hnc : ContinuousOn n K := fun z hz =>
    ((mv_cont (hKd z hz).2).comp (yy_cont.continuousAt (isOpen_ne.mem_nhds (hKd z hz).1))).continuousWithinAt
  have hnup : ∀ z ∈ K, 0 ≤ (n z).im := fun z hz => by
    rcases hKs hz with h | ⟨r, hr, rfl⟩
    · change 0 ≤ (mv x₁ γ δ (yy ω z)).im
      rw [mv_im]
      exact div_nonneg (mul_nonneg c1.le (yy_pos hω h).le) (Complex.normSq_nonneg _)
    · rw [hnθ r (hsub' r hr)]; simp
  have hnr : ∀ z ∈ K, (n z).im = 0 → |(n z).re| < a := fun z hz h0 => by
    rcases hKs hz with h | ⟨r, hr, rfl⟩
    · change (mv x₁ γ δ (yy ω z)).im = 0 at h0
      rw [mv_im] at h0
      exact absurd h0 (div_pos (mul_pos c1 (yy_pos hω h)) (Complex.normSq_pos.2 (hKd z hz).2)).ne'
    · rw [hnθ r (hsub' r hr), Complex.ofReal_re, abs_lt]
      have h1 := hden _ (hs1 r hr)
      have h2 : 0 < a * δ + (a * γ + 1) * (f r - x₁) := aff_pos (by nlinarith) (by nlinarith) (hin r hr)
      have h3 : 0 < a * δ + (a * γ - 1) * (f r - x₁) := aff_pos (by nlinarith) (by nlinarith) (hin r hr)
      exact ⟨(lt_div_iff₀ h1).2 (by nlinarith), (div_lt_iff₀ h1).2 (by nlinarith)⟩
  obtain ⟨N, hN, h1, h2, h3⟩ := exists_nest (hK.image_of_continuousOn hnc)
    (by rintro _ ⟨z, hz, rfl⟩; exact hnup z hz) ha hab hbc (by rintro _ ⟨z, hz, rfl⟩; exact hnr z hz)
  -- the outer base lies in the arc
  have hflat : ∀ t ∈ Icc (-(c : ℝ)) c, ∃ r ∈ Icc (-ρ₁) ρ₁, m t = θ r := fun t ht => by
    have hcont : ContinuousOn (fun s : ℝ => s / (δ + γ * s)) (Icc L R) :=
      continuousOn_id.div (by fun_prop) fun s hs => (hden s hs).ne'
    have k1 : L / (δ + γ * L) < -c := (div_lt_iff₀ c2).2 (by linarith)
    have k2 : c < R / (δ + γ * R) := (lt_div_iff₀ c3).2 c7
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by linarith) hcont ⟨k1.le.trans ht.1, ht.2.trans k2.le⟩
    obtain ⟨r, hr, hrs⟩ := hsur s hs
    refine ⟨r, hr, ?_⟩
    have h4 : (t : ℂ) = n (θ r) := by
      rw [hnθ r hr]
      change (t : ℂ) = (((f r - x₁) / (δ + γ * (f r - x₁)) : ℝ) : ℂ)
      rw [hrs, ← hst]
    rw [h4, hmn _ (hne r hr) (hdθ r hr (hrs ▸ hs))]
  have hmaps : ∀ w ∈ closure (points N.outer.inside), 0 ≤ w.im ∧
      (m w ∈ ball (0 : ℂ) 1 ∨ ∃ r ∈ Icc (-ρ₁) ρ₁, m w = θ r) := fun w hw => by
    rcases h2 hw with h | ⟨h, h'⟩
    · exact ⟨h.le, Or.inl (mm_ball hω c1 h)⟩
    · refine ⟨h.ge, Or.inr ?_⟩
      have : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h)
      rw [this]; exact hflat _ h'
  have hmaps' : MapsTo m (closure (points N.outer.inside)) (ball 0 1 ∪ θ '' Ioo (-1) 1) := fun w hw => by
    rcases (hmaps w hw).2 with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, hsub r hr, h.symm⟩
  refine ⟨i, e, N, hN, Gh ∘ m, n, x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnc, ?_, hnup, ?_, ?_⟩
  · exact hGd.comp (fun w hw => (mm_diff c1 (le_of_lt hw)).differentiableWithinAt) (mm_bij hω c1).mapsTo
  · exact hGb.comp (mm_bij hω c1)
  · change Gh (m Complex.I) = _
    rw [← hbase]
    change Gh (m (n zP)) = _
    rw [hmn _ (hneb _ hzP) (mv_den c1 (yy_pos hω hzP)), hzi]
  · exact hc.comp (fun w hw => (mm_diff c1 (hmaps w hw).1).continuousAt.continuousWithinAt) hmaps'
  · exact hi.comp ((mm_inj hω c1).mono fun w hw => (hmaps w hw).1) hmaps'
  · intro w hw
    rcases (hmaps w hw).2 with h | ⟨r, hr, h⟩
    · exact Or.inl (hGb.mapsTo h)
    · exact Or.inr ⟨r, hsub r hr, by simp only [Function.comp_apply]; rw [h]⟩
  · intro t ht
    rw [h3] at ht
    obtain ⟨r, hr, h⟩ := hflat t ht
    exact ⟨r, hsub r hr, by simp only [Function.comp_apply]; rw [h]⟩
  · have h4 : ContinuousOn f (Icc (-ρ) ρ) := hfc.mono hsub'
    exact (h4.sub continuousOn_const).div (continuousOn_const.add (continuousOn_const.mul (h4.sub continuousOn_const)))
      fun r hr => (hden _ (hs1 r hr)).ne'
  · simp [x, hx₁]
  · exact fun r hr => hside r hr _ (hden _ (hs1 r ⟨hr.1, by linarith [hr.2]⟩))
  · intro r hr
    change Gh (m (x r)) = _
    rw [← hnθ r (hsub' r hr), hmn _ (hne r (hsub' r hr)) (hdθ r (hsub' r hr) (hs1 r hr))]
  · rw [hnθ 0 ⟨by linarith, by linarith⟩]
    simp [x, hx₁]
  · intro z hz
    change Gh (m (n z)) = _
    rw [hmn z (hKd z hz).1 (hKd z hz).2]
  · exact fun z hz => h1 _ ⟨z, hz, rfl⟩

end IGBlueprint.Lib.N28_2P5
