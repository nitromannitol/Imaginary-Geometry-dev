import IGBlueprint.Lib.N79_1FollowedTransfer

/-!
# Following the rays passes through a conformal chart

`clause_of_chart`: if the clause of a followed line holds at the time `s'` for a path `γ` in a chart `G` of an open
set `U` of the disk, for the family and the field read there, then it holds at the time `τ + s'` for the radial line
which is the pull back of `γ` near `s'`. `N79_1FollowedTransfer.clause_of_rest` is the case of the chart of a restart;
here the chart, the path, its argument and the two branches of logarithm are data.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1ChartClause

open IGBlueprint IGBlueprint.Lib N79_1 N79_1RadialRay N23_1 N23_1Fin RadSew N79_1FollowedTransfer

/-- `N79_1FollowedTransfer.Clause` for a path `γ` with argument `θ` in place of the line of a driver -/
def ClauseAlong (k s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (γ : ℝ≥0 → ℂ) (θ : ℝ≥0 → ℝ) (φ : Fld dWin) (t : ℝ≥0) :
    Prop :=
  ∀ N ∈ 𝓝 (γ t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - θ a.toNNReal| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (γ (a + (b - a) * u).toNNReal)).subarc
        (ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- `N79_1FollowedTransfer.Charts` for the old windows inside `U` only -/
def ChartsIn (k s : ℝ) (G : ℂ → ℂ) (a0 : ℂ → ℝ) (Z : ℕ → ℂ) (U : Set ℂ) (φ' : Fld dWin) : Prop :=
  ∀ (n : ℕ) (c c' : ℂ) (δ η ε δ' η' ε' β β' : ℚ), ratPoint c → ratPoint c' → Metric.ball c (ε : ℝ) ⊆ U →
    ChartAt k s G a0 (Z n) c c' δ η ε δ' η' ε' β β' φ'

theorem clause_of_chart {k s : ℝ} {W : Angle} (hA : AllGen W) {τ s' t : ℝ≥0} (hτs : τ + s' = t) (hs'0 : 0 < s')
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (hy : radialTip W t ∈ Ω) (Z : ℕ → ℂ)
    {U V : Set ℂ} (hUo : IsOpen U) (hUD : U ⊆ D) (hVo : IsOpen V) (hVD : V ⊆ D) (hV0 : (0 : ℂ) ∉ V)
    {G F : ℂ → ℂ} (hGV : MapsTo G U V) (hFG' : ∀ z ∈ U, F (G z) = z)
    (hGF : ∀ v ∈ V, G (F v) = v) (hGd : DifferentiableOn ℂ G U) (hFd : ContinuousOn F V)
    {ℓ1 ℓ2 : ℂ → ℂ} (hℓ1 : ContinuousOn ℓ1 U) (hℓ2 : ContinuousOn ℓ2 U)
    (hℓe1 : ∀ u ∈ U, Complex.exp (ℓ1 u) = u / G u) (hℓe2 : ∀ u ∈ U, deriv G u = Complex.exp (-(ℓ2 u)))
    {γ : ℝ≥0 → ℂ} {θ' : ℝ≥0 → ℝ}
    (hyU : radialTip W t ∈ U) (hx : γ s' = G (radialTip W t))
    (htip : ∀ᶠ r in 𝓝 s', ContinuousAt γ r ∧ γ r = (‖γ r‖ : ℂ) * Complex.exp ((θ' r : ℂ) * Complex.I) ∧
      radialTip W (τ + r) = F (γ r) ∧ (radialCoverTip W (τ + r)).re = θ' r + (ℓ1 (radialTip W (τ + r))).im)
    (φ φ' : Fld dWin)
    (hφ' : ∀ (c : ℂ) (η : ℝ), Metric.ball c η ⊆ U → restrictField (win (Metric.ball c η)) φ =
      pullAdd (win (Metric.ball c η)) G (fun u => chi k * (ℓ2 u).im - s * (ℓ1 u).im) φ')
    (hch : ChartsIn k s G (fun u => -(ℓ2 u).im) Z U φ')
    (hnew : ClauseAlong k s (G '' (Ω ∩ U)) (fun n => if Z n ∈ U then G (Z n) else 0) γ θ' φ' s') :
    Clause k s Ω Z W φ t := by
  intro N hN e he
  set y : ℂ := radialTip W t with hydef
  set x : ℂ := γ s' with hxdef
  have hD : IsOpen D := Metric.isOpen_ball
  have hτt : τ < t := by rw [← hτs]; exact lt_add_of_pos_right _ hs'0
  have hGU : ∀ z ∈ U, G z ∈ D := fun z hz => hVD (hGV hz)
  have hGi : InjOn G U := fun a ha b hb hab => by rw [← hFG' a ha, ← hFG' b hb, hab]
  have hGy : G y = x := hx.symm
  have hxV : x ∈ V := by rw [hx]; exact hGV hyU
  have hxD : x ∈ D := hVD hxV
  have hx0 : x ≠ 0 := fun h => hV0 (h ▸ hxV)
  have hy0 : y ≠ 0 := fun h => (hΩD hy).2 h
  -- the old balls
  have hGc : ContinuousAt G y := hGd.continuousOn.continuousAt (hUo.mem_nhds hyU)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ N ∧ z ∈ Ω ∧ z ∈ U ∧ G z ∈ Metric.ball x (‖x‖ / 8) := by
    have h1 : ∀ᶠ z in 𝓝 y, G z ∈ Metric.ball x (‖x‖ / 8) := by
      have h2 := hGc.tendsto
      rw [hGy] at h2
      exact h2.eventually (Metric.ball_mem_nhds _ (by have := norm_pos_iff.2 hx0; positivity))
    filter_upwards [hN, hΩ.mem_nhds hy, hUo.mem_nhds hyU, h1] with z h2 h3 h4 h5
    exact ⟨h2, h3, h4, h5⟩
  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r0 : ℝ := min r1 (‖y‖ / 8) with hr0def
  have hr0 : 0 < r0 := lt_min hr1 (by have := norm_pos_iff.2 hy0; positivity)
  obtain ⟨c, hcr, hcy⟩ : ∃ c : ℂ, ratPoint c ∧ dist y c < r0 / 16 := by
    have h16 : (0 : ℝ) < r0 / 32 := by positivity
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show y.re - r0 / 32 < y.re + r0 / 32 by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y.im - r0 / 32 < y.im + r0 / 32 by linarith)
    refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ⟨p, q, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(y - ((p : ℂ) + (q : ℂ) * Complex.I)).re| < r0 / 32 := by
      rw [abs_lt]; simp; constructor <;> linarith
    have e2 : |(y - ((p : ℂ) + (q : ℂ) * Complex.I)).im| < r0 / 32 := by
      rw [abs_lt]; simp; constructor <;> linarith
    linarith
  obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn (show r0 / 16 < r0 / 8 by linarith)
  obtain ⟨η, hη1, hη2⟩ := exists_rat_btwn (show r0 / 8 < r0 / 4 by linarith)
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (show r0 / 4 < r0 / 2 by linarith)
  have hδη : (δ : ℝ) < η := hδ2.trans hη1
  have hηε : (η : ℝ) < ε := hη2.trans hε1
  have hyc : y ∈ Metric.ball c δ := by rw [Metric.mem_ball]; linarith
  have hsub : Metric.closedBall c ε ⊆ Metric.ball y r0 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    calc dist z y ≤ dist z c + dist c y := dist_triangle _ _ _
      _ < r0 := by rw [dist_comm c y]; linarith
  have hin : ∀ z ∈ Metric.closedBall c ε, z ∈ N ∧ z ∈ Ω ∧ z ∈ U ∧ G z ∈ Metric.ball x (‖x‖ / 8) := fun z hz =>
    hball z (Metric.ball_subset_ball (min_le_left _ _) (hsub hz))
  have hinb : ∀ z ∈ Metric.ball c ε, z ∈ N ∧ z ∈ Ω ∧ z ∈ U ∧ G z ∈ Metric.ball x (‖x‖ / 8) := fun z hz =>
    hin z (Metric.ball_subset_closedBall hz)
  have hbε : Metric.ball c ε ⊆ U := fun z hz => (hinb z hz).2.2.1
  have hbδ : Metric.ball c δ ⊆ Metric.ball c ε := Metric.ball_subset_ball (hδη.trans hηε).le
  have hbη : Metric.ball c η ⊆ Metric.ball c ε := Metric.ball_subset_ball hηε.le
  -- the new neighbourhood
  set N' : Set ℂ := G '' Metric.ball c δ with hN'def
  have hN'o : IsOpen N' := by
    have e : N' = V ∩ F ⁻¹' Metric.ball c δ := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huU := hbε (hbδ hu)
        exact ⟨hGV huU, by rw [mem_preimage, hFG' u huU]; exact hu⟩
      · rintro ⟨hv, hv'⟩
        exact ⟨F v, hv', hGF v hv⟩
    rw [e]
    exact hFd.isOpen_inter_preimage hVo Metric.isOpen_ball
  have hxN' : x ∈ N' := ⟨y, hyc, hGy⟩
  obtain ⟨e1, he1, hnear1⟩ : ∃ e1 > 0, ∀ r : ℝ≥0, |(r : ℝ) - s'| < e1 → γ r ∈ N' ∧
      (ContinuousAt γ r ∧ γ r = (‖γ r‖ : ℂ) * Complex.exp ((θ' r : ℂ) * Complex.I) ∧
      radialTip W (τ + r) = F (γ r) ∧ (radialCoverTip W (τ + r)).re = θ' r + (ℓ1 (radialTip W (τ + r))).im) := by
    have h1 : γ ⁻¹' N' ∈ 𝓝 s' := htip.self_of_nhds.1.preimage_mem_nhds (hN'o.mem_nhds hxN')
    obtain ⟨e1, he1, h2⟩ := Metric.eventually_nhds_iff.1 ((show ∀ᶠ r in 𝓝 s', γ r ∈ N' from h1).and htip)
    refine ⟨e1, he1, fun r hr => h2 ?_⟩
    rw [NNReal.dist_eq]
    exact hr
  set e' : ℝ := min e (min (1 / 4) e1) with he'def
  have he' : 0 < e' := lt_min he (lt_min (by norm_num) he1)
  have he'e : e' ≤ e := min_le_left _ _
  have he'4 : e' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have he'1 : e' ≤ e1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, c', δ', η', ε', β', a', b', hc'r, hδη', hηε', hball', hZ', ha'0, ha's, hsb', hsa', hbs', hβ'near,
    _, hsubarc⟩ := hnew N' (hN'o.mem_nhds hxN') e' he'
  have hδη'' : (δ' : ℝ) < η' := by exact_mod_cast hδη'
  have hηε'' : (η' : ℝ) < ε' := by exact_mod_cast hηε'
  -- the point of the new family
  have hZ'ε : (if Z n ∈ U then G (Z n) else 0) ∈ N' ∩ (G '' (Ω ∩ U)) :=
    hball' (Metric.ball_subset_ball (hδη''.trans hηε'').le hZ')
  have h0Ω : (0 : ℂ) ∉ G '' (Ω ∩ U) := by
    rintro ⟨u, ⟨_, huU⟩, hu0⟩
    exact hV0 (hu0 ▸ hGV huU)
  have hZU : Z n ∈ U := by
    by_contra h
    rw [if_neg h] at hZ'ε
    exact h0Ω hZ'ε.2
  dsimp only at hZ'
  rw [if_pos hZU] at hZ' hZ'ε
  have hZδ : Z n ∈ Metric.ball c δ := by
    obtain ⟨u, hu, huZ⟩ := hZ'ε.1
    have : u = Z n := hGi (hbε (hbδ hu)) hZU huZ
    exact this ▸ hu
  -- the base point
  set r : ℝ≥0 := a'.toNNReal with hrdef
  have hr : (r : ℝ) = a' := Real.coe_toNNReal _ ha'0.le
  set v0 : ℂ := γ r with hv0def
  set u0 : ℂ := radialTip W (τ + r) with hu0def
  have hr1 : |(r : ℝ) - s'| < e1 := by
    rw [hr, abs_lt]
    constructor <;> linarith
  have hv0N' : v0 ∈ N' := (hnear1 r hr1).1
  have hu0F : u0 = F v0 := (hnear1 r hr1).2.2.2.1
  obtain ⟨u1, hu1, hu1v⟩ := hv0N'
  have hu1u0 : u1 = u0 := by rw [hu0F, ← hu1v]; exact (hFG' u1 (hbε (hbδ hu1))).symm
  have hu0δ : u0 ∈ Metric.ball c δ := hu1u0 ▸ hu1
  have hu0ε : u0 ∈ Metric.ball c ε := hbδ hu0δ
  have hGu0 : G u0 = v0 := by rw [← hu1u0]; exact hu1v
  have hv0D : v0 ∈ D := hGu0 ▸ hGU u0 (hbε hu0ε)
  -- the two arguments at the base point
  set θ : ℝ := (radialCoverTip W (τ + r)).re with hθdef
  have hpolar : ∀ (V : Angle) (m : ℝ≥0), Continuous V → diskGenerated V m →
      radialTip V m = (‖radialTip V m‖ : ℂ) * Complex.exp (((radialCoverTip V m).re : ℂ) * Complex.I) := by
    intro V m hV hg
    have h1 := radialCoverTip_exp hV hg
    set z := radialCoverTip V m
    have h2 : Complex.exp (Complex.I * z) = (Real.exp (-z.im) : ℂ) * Complex.exp ((z.re : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    have h3 : ‖radialTip V m‖ = Real.exp (-z.im) := by
      rw [← h1, h2, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h3, ← h2, h1]
  have hv0p : v0 = (‖v0‖ : ℂ) * Complex.exp ((θ' r : ℂ) * Complex.I) := (hnear1 r hr1).2.2.1
  have hu0p : u0 = (‖u0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := hpolar W (τ + r) hA.cont (hA.gen0 _)
  have hθθ : θ = θ' r + (ℓ1 u0).im := (hnear1 r hr1).2.2.2.2
  -- the old angle
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show θ - e' < θ + e' by linarith)
  have hβθ : |θ - (β : ℝ)| < e' := by rw [abs_lt]; constructor <;> linarith
  have hβ'θ : |θ' r - (β' : ℝ)| < e' := by rw [abs_sub_comm]; exact hβ'near
  have hux : ∀ u ∈ Metric.ball c ε, ‖u - u0‖ < ‖u0‖ / 2 := by
    intro u hu
    have h1 := hsub (Metric.ball_subset_closedBall hu)
    have h2 := hsub (Metric.ball_subset_closedBall hu0ε)
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have h3 : r0 ≤ ‖y‖ / 8 := min_le_right _ _
    have h4 : ‖u - u0‖ ≤ ‖u - y‖ + ‖u0 - y‖ := by
      rw [norm_sub_rev u0 y]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h5 : ‖y‖ - ‖u0‖ ≤ ‖u0 - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have := norm_pos_iff.2 hy0
    linarith
  have hGx : ∀ u ∈ Metric.ball c ε, ‖G u - v0‖ < ‖v0‖ / 2 := by
    intro u hu
    have h1 := (hinb u hu).2.2.2
    have h2 := (hinb u0 hu0ε).2.2.2
    rw [hGu0] at h2
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have h4 : ‖G u - v0‖ ≤ ‖G u - x‖ + ‖v0 - x‖ := by
      rw [norm_sub_rev v0 x]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h5 : ‖x‖ - ‖v0‖ ≤ ‖v0 - x‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have := norm_pos_iff.2 hx0
    linarith
  have hhβ : ∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re := fun u hu =>
    re_pos_near hu0p (hβθ.le.trans he'4) (hux u hu)
  have hhβ' : ∀ u ∈ Metric.ball c ε, 0 < (G u * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)).re := fun u hu =>
    re_pos_near hv0p (hβ'θ.le.trans he'4) (hGx u hu)
  have hne : ∀ u ∈ Metric.ball c ε, u ≠ 0 := by
    intro u hu h
    have := hhβ u hu
    rw [h] at this
    simp at this
  have hGne : ∀ u ∈ Metric.ball c ε, G u ≠ 0 := by
    intro u hu h
    have := hhβ' u hu
    rw [h] at this
    simp at this
  have hGball : ContinuousOn G (Metric.ball c ε) := hGd.continuousOn.mono hbε
  have hGmaps : MapsTo G (Metric.ball c ε) D := fun u hu => hGU u (hbε hu)
  have hGmapsV : MapsTo G (Metric.ball c ε) V := fun u hu => hGV (hbε hu)
  have hdiff : ∀ u ∈ Metric.ball c ε, argAt β u - argAt β' (G u) = (ℓ1 u).im := by
    have hc : ContinuousOn (fun u => argAt β u - argAt β' (G u) - (ℓ1 u).im) (Metric.ball c ε) :=
      ((continuousOn_argAt (g := id) continuousOn_id hhβ).sub (continuousOn_argAt hGball hhβ')).sub
        (Complex.continuous_im.comp_continuousOn (hℓ1.mono hbε))
    have h1 := eq_zero_of_exp (convex_ball c (ε : ℝ)).isPreconnected hc (u0 := u0) (by
      intro u hu
      have hu0' := hne u hu
      have hv0' := hGne u hu
      have h2 : Complex.exp (ℓ1 u) = u / G u := by
        exact hℓe1 u (hbε hu)
      have h3 : Complex.exp (((ℓ1 u).im : ℂ) * Complex.I) = (u / G u) / (‖u / G u‖ : ℂ) := by
        rw [← h2, Complex.norm_exp, eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne'), mul_comm,
          Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      have hpu : Complex.exp ((argAt β u : ℂ) * Complex.I) = u / (‖u‖ : ℂ) := by
        rw [eq_div_iff (by exact_mod_cast (norm_pos_iff.2 hu0').ne'), mul_comm, exp_argAt]
      have hpv : Complex.exp ((argAt β' (G u) : ℂ) * Complex.I) = G u / (‖G u‖ : ℂ) := by
        rw [eq_div_iff (by exact_mod_cast (norm_pos_iff.2 hv0').ne'), mul_comm, exp_argAt]
      rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, hpu, hpv,
        h3, norm_div, Complex.ofReal_div]
      have n1 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hu0').ne'
      have n2 : (‖G u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hv0').ne'
      field_simp) hu0ε (by
      have h2 : argAt β u0 = θ := argAt_eq (hne u0 hu0ε) hu0p (hβθ.le.trans he'4)
      have h3 : argAt β' (G u0) = θ' r := by
        rw [hGu0]
        exact argAt_eq (hGu0 ▸ hGne u0 hu0ε) hv0p (hβ'θ.le.trans he'4)
      rw [h2, h3, hθθ]
      ring)
    intro u hu
    linarith [h1 u hu]
  -- the argument of the derivative
  set a0 : ℂ → ℝ := fun u => -(ℓ2 u).im with ha0def
  have ha0c : ContinuousOn a0 (Metric.ball c ε) :=
    (Complex.continuous_im.comp_continuousOn (hℓ2.mono hbε)).neg
  have ha0 : Lift (Metric.ball c ε) G a0 := by
    refine ⟨ha0c, fun u hu => ?_⟩
    have h1 : deriv G u = Complex.exp (-(ℓ2 u)) := hℓe2 u (hbε hu)
    refine ⟨by rw [h1]; exact Complex.exp_ne_zero _, ?_⟩
    rw [h1, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [ha0def]
  -- the old field through the new one
  set κ : ℂ → ℝ := correction k s β β' G a0 with hκdef
  have hκc : ContinuousOn κ (Metric.ball c ε) := by
    refine ((continuousOn_const.mul (continuousOn_argAt hGball hhβ')).sub (continuousOn_const.mul ha0c)).sub
      (continuousOn_const.mul (continuousOn_argAt (g := id) continuousOn_id hhβ))
  have hfield : restrictField (win (Metric.ball c η)) φ = pullAdd (win (Metric.ball c η)) G κ φ' := by
    have hpts : points (win (Metric.ball c η)) = Metric.ball c η := Metric.isOpen_ball.interior_eq
    rw [hφ' c η (hbη.trans hbε)]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z _; rfl
    · intro z hz
      rw [hpts] at hz
      have h1 := hdiff z (hbη hz)
      simp only [hκdef, correction, ha0def]
      rw [← h1]
      ring
  -- the rays
  have hZ'ball : G (Z n) ∈ Metric.ball c' δ' := hZ'
  obtain ⟨R, hRc, hRm, hray, σ, hσ, hray'⟩ := hch n c c' δ η ε δ' η' ε' β β' hcr hc'r hbε hδη hηε hZδ hδη'' hηε'' hZ'ball
    (fun u hu => by
      have := hUD (hbε hu)
      rwa [D, Metric.mem_ball, dist_zero_right] at this)
    (hGd.mono hbε) (hGi.mono hbε)
    (fun u hu => by
      have := hGmaps hu
      rwa [D, Metric.mem_ball, dist_zero_right] at this)
    (fun z hz => (hball' hz).1) ha0 hhβ hhβ' φ hfield
  -- the old clause
  have hab' : a' < b' := ha's.trans hsb'
  have htime : ∀ u ∈ unitInterval, ((τ : ℝ) + a' + ((τ : ℝ) + b' - ((τ : ℝ) + a')) * u).toNNReal =
      τ + (a' + (b' - a') * u).toNNReal := by
    intro u hu
    have h1 : 0 ≤ a' + (b' - a') * u := by
      have := mul_nonneg (sub_nonneg.2 hab'.le) hu.1
      linarith
    rw [← toNNReal_add h1]
    congr 1
    ring
  have hs'r : (s' : ℝ) = t - τ := by rw [← hτs]; push_cast; ring
  have har : ((τ : ℝ) + a').toNNReal = τ + r := toNNReal_add ha'0.le
  refine ⟨n, c, δ, η, ε, β, τ + a', τ + b', hcr, by exact_mod_cast hδη, by exact_mod_cast hηε,
    fun z hz => ⟨(hinb z hz).1, (hinb z hz).2.1⟩, hZδ, by positivity, by linarith, by linarith, by linarith,
    by linarith, ?_, hhβ, ?_⟩
  · rw [har, abs_sub_comm]
    exact hβθ.trans_le he'e
  · rw [hray]
    set A : ℝ → ℂ := fun u => γ (a' + (b' - a') * u).toNNReal with hAdef
    set B : ℝ → ℂ := fun u => G (R (σ * u)) with hBdef
    have hσI : MapsTo (fun u => σ * u) unitInterval unitInterval := fun u hu =>
      ⟨mul_nonneg hσ.1.le hu.1, by nlinarith [hσ.1, hσ.2, hu.1, hu.2]⟩
    have hRσ : ContinuousOn (fun u => R (σ * u)) unitInterval :=
      hRc.comp (continuous_const.mul continuous_id).continuousOn hσI
    have hRσm : MapsTo (fun u => R (σ * u)) unitInterval (Metric.closedBall c ε) := fun u hu => hRm (hσI hu)
    have hBc : ContinuousOn B unitInterval :=
      (hGd.continuousOn.mono fun z hz => (hin z hz).2.2.1).comp hRσ hRσm
    set K : Set ℂ := G '' Metric.closedBall c ε with hKdef
    have hBm : MapsTo B unitInterval K := fun u hu => ⟨_, hRσm hu, rfl⟩
    have hAr : ∀ u ∈ unitInterval, |(((a' + (b' - a') * u).toNNReal : ℝ≥0) : ℝ) - s'| < e1 := by
      intro u hu
      have h0 := mul_nonneg (sub_nonneg.2 hab'.le) hu.1
      have h2 : (b' - a') * u ≤ b' - a' := mul_le_of_le_one_right (sub_nonneg.2 hab'.le) hu.2
      rw [Real.coe_toNNReal _ (by linarith), abs_lt]
      constructor <;> linarith
    have hAm : MapsTo A unitInterval K := fun u hu =>
      image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hδη.trans hηε).le))
        (hnear1 _ (hAr u hu)).1
    have hAc : ContinuousOn A unitInterval := fun u hu =>
      ((hnear1 _ (hAr u hu)).2.1.comp (f := fun u => (a' + (b' - a') * u).toNNReal)
        (continuous_real_toNNReal.comp (by fun_prop)).continuousAt).continuousWithinAt
    have hKV : K ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      exact hGV (hin z hz).2.2.1
    have hFK : ContinuousOn F K := hFd.mono hKV
    have h1 : (Curve.ofFun fun u => pt (A u)).subarc (Curve.ofFun fun u => pt (B u)) := by
      dsimp only at hsubarc
      rw [if_pos hZU] at hsubarc
      rw [hray'] at hsubarc
      exact hsubarc
    have hFpt : ContinuousOn (atInfinity F) (Curve.ofFun fun u => pt (B u)).trace := by
      have h2 : ContinuousOn (atInfinity F) (pt '' K) := by
        refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
        exact OnePoint.continuous_coe.comp_continuousOn hFK
      refine h2.mono ?_
      rw [N30_2Trace.trace_ofFun (f := fun u => pt (B u)) (OnePoint.continuous_coe.comp_continuousOn hBc)]
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨B u, hBm hu, rfl⟩
    have h2 : ((Curve.ofFun fun u => pt (A u)).map (atInfinity F)).subarc
        ((Curve.ofFun fun u => pt (B u)).map (atInfinity F)) := by
      obtain ⟨p, hp, q, hq, e⟩ := h1
      set Y : Curve := Curve.ofFun fun u => pt (B u)
      have hK : IsCompact Y.trace := isCompact_Icc.image (N17_2Window.continuous_run Y)
      set g : RawCurve := N17_2Chart.comp (atInfinity F) Y.rep hFpt fun u => N17_2Chart.rep_mem_trace Y u with hg
      have hGc : Continuous fun u : ℝ => g (projIcc 0 1 zero_le_one u) := g.continuous.comp continuous_projIcc
      have e1 : (Y.part p q).map (atInfinity F) =
          Curve.ofFun fun u => g (projIcc 0 1 zero_le_one (p + (q - p) * u)) := by
        rw [N17_2Raw.part_map hK subset_rfl hFpt]
        exact (N17_2Chart.ofFun_eq fun _ => rfl).symm
      have e2 : Y.map (atInfinity F) = Curve.ofFun fun u => g (projIcc 0 1 zero_le_one u) := by
        rw [N17_2Chart.map_eq hK subset_rfl hFpt]
        refine (N17_2Chart.ofFun_eq fun u => ?_).symm
        rw [projIcc_of_mem zero_le_one u.2]
      rw [← e, e1, e2]
      exact N79_1SubarcKit.ofFun_window_subarc (F := fun u => g (projIcc 0 1 zero_le_one u)) hGc.continuousOn
        hp.1 hq.1 hq.2
    rw [map_ofFun_pt hAc hAm hFK, map_ofFun_pt hBc hBm hFK] at h2
    have eA : (Curve.ofFun fun u => pt (F (A u))) =
        Curve.ofFun fun u => pt (radialTip W ((τ : ℝ) + a' + ((τ : ℝ) + b' - ((τ : ℝ) + a')) * u).toNNReal) := by
      apply N34_3.ofFun_congr
      intro u
      rw [htime u u.2, (hnear1 _ (hAr u u.2)).2.2.2.1]
    have eB : (Curve.ofFun fun u => pt (F (B u))) = Curve.ofFun fun u => pt (R (σ * u)) := by
      apply N34_3.ofFun_congr
      intro u
      simp only [hBdef]
      rw [hFG' _ (hin _ (hRσm u.2)).2.2.1]
    rw [eA, eB] at h2
    refine N79_1SubarcKit.subarc_of_subarc_window (F := fun u => pt (R u))
      (OnePoint.continuous_coe.comp_continuousOn hRc) (α := 0) (β := σ) le_rfl hσ.1.le hσ.2 ?_
    simpa only [sub_zero, zero_add] using h2

end IGBlueprint.Lib.N79_1ChartClause
