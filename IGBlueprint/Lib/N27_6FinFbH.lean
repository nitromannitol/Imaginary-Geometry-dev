import IGBlueprint.Lib.N27_6FinFbG

/-!
# Node 27.6: the growth of the mean given the whole ray

`FibL.grow`: if the exponential integral of the averages has a finite mean in the fibre, then the mean minus the original mean grows
slower than any power near the ray, uniformly, with a fixed polynomial weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpMass bumpMass_pos)

variable {U V : Window} {γ : Ray} {μ : Measure (Fld U)} {g m : ℂ → ℝ} {M : Fld U}

theorem char_sub {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} {X : Ω → Fld U} {M N : Fld U} {A : Set ℂ}
    (hc : ∀ φ : Test U, ∫ k, cis (X k φ) ∂Γ = charGaussian (M φ) (greenCov A φ φ)) (φ : Test U) :
    ∫ k, cis ((X k - N) φ) ∂Γ = charGaussian ((M - N) φ) (greenCov A φ φ) := by
  have e : ∀ k, cis ((X k - N) φ) = cis (-(N φ)) * cis (X k φ) := fun k => by
    show cis (X k φ - N φ) = _
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_const_mul, hc φ]
  show _ = charGaussian (M φ - N φ) _
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- One term of the exponential integral. -/
theorem GG_ge (c : ℝ) (n j : ℕ) (X : Fld U) : ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) *
    ∫⁻ y in SS U n j, ee U c n j X y ≤ GG U c X := by
  rw [GG_eq]
  exact (ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) *
    ∫⁻ y in SS U n j, ee U c n j X y) j).trans (ENNReal.le_tsum (f := fun n : ℕ => ∑' j : ℕ,
      ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) * ∫⁻ y in SS U n j, ee U c n j X y) n)

theorem le_ee {c s : ℝ} (hs : s = c ∨ s = -c) (n j : ℕ) (X : Fld U) (y : ℂ) :
    ENNReal.ofReal (Real.exp (s * bf U n j X y)) ≤ ee U c n j X y := by
  rcases hs with rfl | rfl
  · exact le_self_add
  · exact le_add_self

theorem bf_eq {n j : ℕ} {T : Fld U} {A : Set ℂ} (hA : IsOpen A) {g : ℂ → ℝ} (hg : Harmonic A g) (hT : Represents T A g) {y : ℂ}
    (hy : y ∈ SS U n j) (hyA : closedBall y ((1 / 2) ^ n) ⊆ A) : bf U n j T y = g y :=
  bumpField_eq (sc_pos n) (SS_thick U n j) hA hg hT hy hyA

theorem FibL.moment (B : FibL U γ μ V g M) (hU : properData U m) {c s : ℝ} (hs : s = c ∨ s = -c) {n j : ℕ} {y : ℂ}
    (hy : y ∈ SS U n j) {N : Fld U} (hbf : bf U n j (M - N) y = g y - m y) :
    ENNReal.ofReal (Real.exp (s * (g y - m y))) ≤ ∫⁻ h, ee U c n j (h - N) y ∂μ := by
  have hμ := B.prob
  have hXm : Measurable fun h : Fld U => h - N :=
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp (measurable_id.prodMk (measurable_const (a := N)))
  have hch : ∀ φ : Test U, ∫ k, cis ((k - N) φ) ∂μ = charGaussian ((M - N) φ) (greenCov (points V) φ φ) :=
    fun φ => char_sub (X := id) B.chr φ
  have a1 := bf_lint hU.1.2 B.sub hXm hch hy s
  rw [hbf] at a1
  have a2 : ENNReal.ofReal (Real.exp (s * (g y - m y))) ≤ ∫⁻ h, ENNReal.ofReal (Real.exp (s * bf U n j (h - N) y)) ∂μ := by
    rw [a1]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := vv_nonneg hU.1.2 B.sub n y
    have : 0 ≤ vv U V n y * s ^ 2 / 2 := by positivity
    linarith
  exact a2.trans (lintegral_mono fun h => le_ee hs n j _ y)

theorem swap_ge {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ] {S B : Set ℂ} (hS : IsCompact S)
    (hB : MeasurableSet B) (hBS : B ⊆ S) {F : Ω → ℂ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {G : ℂ → ℝ≥0∞}
    (h : ∀ y ∈ B, G y ≤ ∫⁻ x, F x y ∂Γ) : ∫⁻ y in B, G y ≤ ∫⁻ x, (∫⁻ y in S, F x y) ∂Γ := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  rw [lintegral_lintegral_swap hF.aemeasurable]
  exact (setLIntegral_mono' hB h).trans (lintegral_mono_set hBS)

theorem mul_ge {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} {S : Set ℂ} {F : Ω → ℂ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {a : ℝ≥0∞} {G : Ω → ℝ≥0∞} (h : ∀ x, a * ∫⁻ y in S, F x y ≤ G x) : a * ∫⁻ x, (∫⁻ y in S, F x y) ∂Γ ≤ ∫⁻ x, G x ∂Γ := by
  have hm : Measurable fun x => ∫⁻ y in S, F x y := Measurable.lintegral_prod_right' (ν := volume.restrict S) hF
  exact (lintegral_const_mul a hm).symm.le.trans (lintegral_mono h)

/-- **The exponential of the mean in a ball.** -/
theorem FibL.exp_le (B : FibL U γ μ V g M) (hU : properData U m) {c : ℝ} {n j : ℕ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (h1 : closedBall w r ⊆ SS U n j) (h2 : ∀ y ∈ closedBall w r, closedBall y ((1 / 2) ^ n) ⊆ points V) :
    ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) * ENNReal.ofReal (Real.exp (c * |g w - m w|) * (r ^ 2 * bumpMass)) ≤
      ENNReal.ofReal (expNegInvGlue 1) * ∫⁻ h, GG U c (h - regular U m) ∂μ := by
  have hμ := B.prob
  have hVU : points V ⊆ points U := B.sub
  have hXm : Measurable fun h : Fld U => h - regular U m :=
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp (measurable_id.prodMk (measurable_const (a := regular U m)))
  have hdh : Harmonic (points V) fun z => g z - m z := fun z hz => (B.har z hz).sub (hU.2.2.2.2 z (hVU hz))
  have hrep : Represents (M - regular U m) (points V) fun z => g z - m z := fun φ hφ => by
    have i1 := N27_1Fin.integrable_harm (N30_4Fin.HD.cont B.har) φ hφ
    have i2 := N27_1Fin.integrable_harm (N30_4Fin.HD.cont fun z hz => hU.2.2.2.2 z (hVU hz) : ContinuousOn m (points V)) φ hφ
    show M φ - regular U m φ = _
    rw [B.rep φ hφ, reg_rep hU φ (hφ.trans hVU), ← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => by show _ = (g z - m z) * φ z; ring)
  have hbf : ∀ y ∈ closedBall w r, bf U n j (M - regular U m) y = g y - m y := fun y hy =>
    bf_eq V.isOpen hdh hrep (h1 hy) (h2 y hy)
  -- the moments
  have hee : ∀ (s : ℝ) (y : ℂ), y ∈ closedBall w r → (s = c ∨ s = -c) →
      ENNReal.ofReal (Real.exp (s * (g y - m y))) ≤ ∫⁻ h, ee U c n j (h - regular U m) y ∂μ := fun s y hy hs =>
    B.moment hU hs (h1 hy) (hbf y hy)
  have hme : Measurable (Function.uncurry fun (h : Fld U) (y : ℂ) => ee U c n j (h - regular U m) y) := measurable_ee n j hXm c
  have key : ∀ s : ℝ, (s = c ∨ s = -c) → ENNReal.ofReal (Real.exp (s * (g w - m w)) * (r ^ 2 * bumpMass)) ≤
      ENNReal.ofReal (expNegInvGlue 1) * ∫⁻ h, (∫⁻ y in SS U n j, ee U c n j (h - regular U m) y) ∂μ := fun s hs => by
    have hsh : Harmonic (points V) fun z => s * (g z - m z) := fun z hz => (hdh z hz).const_smul (c := s)
    have hB : closedBall w r ⊆ points V := fun y hy => h2 y hy (mem_closedBall_self (sc_pos n).le)
    refine (exp_mean V.isOpen hsh hr hB).trans (mul_le_mul_right ?_ _)
    exact swap_ge (SS_cpt U n j) measurableSet_closedBall h1 hme fun y hy => hee s y hy hs
  have hkey : ENNReal.ofReal (Real.exp (c * |g w - m w|) * (r ^ 2 * bumpMass)) ≤
      ENNReal.ofReal (expNegInvGlue 1) * ∫⁻ h, (∫⁻ y in SS U n j, ee U c n j (h - regular U m) y) ∂μ := by
    rcases abs_cases (g w - m w) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact key c (Or.inl rfl)
    · rw [h, show c * -(g w - m w) = -c * (g w - m w) by ring]; exact key (-c) (Or.inr rfl)
  refine (mul_le_mul_right hkey _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (mul_ge hme fun h => GG_ge c n j _) _

/-- **The growth of the mean.** -/
theorem FibL.grow (B : FibL U γ μ V g M) (hU : properData U m) {c : ℝ} (hc : 0 < c)
    (hG : ∫⁻ h, GG U c (h - regular U m) ∂μ < ⊤) (k : ℕ) : ∃ C : ℝ, ∀ (w : ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → ball w δ ⊆ points V →
      |g w - m w| ^ (2 * k) ≤ C * (δ⁻¹) ^ 4 * (1 + ‖w‖) ^ 4 := by
  set G := (∫⁻ h, GG U c (h - regular U m) ∂μ).toReal with hGd
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have he0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
  have hM0 := bumpMass_pos
  set E := expNegInvGlue 1 * G / bumpMass with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨(2 * k).factorial / c ^ (2 * k) * (16384 * E), fun w δ hδ hδ1 hB => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (show (0 : ℝ) < δ / 4 by linarith) (by linarith : δ / 4 ≤ 1)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  set j := ⌈‖w‖⌉₊ with hj
  have hj1 : ‖w‖ ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < ‖w‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
  have hVU : points V ⊆ points U := B.sub
  have b1 : ∀ y ∈ closedBall w (δ / 4), closedBall y ((1 / 2) ^ (n + 1)) ⊆ points V := fun y hy v hv => by
    refine hB (mem_ball.2 ?_)
    have := dist_triangle v y w
    have := mem_closedBall.1 hv
    have := mem_closedBall.1 hy
    linarith
  have b2 : closedBall w (δ / 4) ⊆ SS U (n + 1) j := fun y hy => by
    have hy' := mem_closedBall.1 hy
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have h1 := norm_le_norm_add_norm_sub' y w
      rw [← dist_eq_norm] at h1
      linarith
    · have hne : ((points U)ᶜ).Nonempty := by
        rw [nonempty_compl]
        intro h
        exact hU.2.2.2.1 (SetLike.coe_injective (h.trans TopologicalSpace.Opens.coe_top.symm))
      refine (le_infDist hne).2 fun v hv => ?_
      by_contra h
      refine hv (hVU (hB (mem_ball.2 ?_)))
      have h1 := dist_triangle v y w
      rw [dist_comm v y] at h1
      linarith [not_le.1 h]
  have h1 := B.exp_le hU (c := c) (by linarith : 0 < δ / 4) b2 b1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hG.ne, ← ENNReal.ofReal_mul he0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  -- the numbers
  set X := Real.exp (c * |g w - m w|) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hw0 := norm_nonneg w
  have hq : (δ / 8) ^ 2 ≤ (1 / 4 : ℝ) ^ (n + 1) := by
    have e : (1 / 4 : ℝ) ^ (n + 1) = ((1 / 2) ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [pow_succ]; linarith
  have hp : (1 / (2 * (1 + ‖w‖))) ^ 4 ≤ (1 / ((j : ℝ) + 1)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (by linarith)) 4
  have h2 : (δ / 8) ^ 2 * (1 / (2 * (1 + ‖w‖))) ^ 4 * (X * ((δ / 4) ^ 2 * bumpMass)) ≤ expNegInvGlue 1 * G :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hq hp (by positivity) (by positivity)) (by positivity)).trans h1
  have h3 : X ≤ 16384 * E * (δ⁻¹) ^ 4 * (1 + ‖w‖) ^ 4 := by
    have e : (δ / 8) ^ 2 * (1 / (2 * (1 + ‖w‖))) ^ 4 * (X * ((δ / 4) ^ 2 * bumpMass)) =
        X * (bumpMass * δ ^ 4 / (16384 * (1 + ‖w‖) ^ 4)) := by field_simp; norm_num
    rw [e] at h2
    have hd : 0 < bumpMass * δ ^ 4 / (16384 * (1 + ‖w‖) ^ 4) := by positivity
    rw [← le_div_iff₀ hd] at h2
    refine h2.trans_eq ?_
    rw [hE]; field_simp
  have h4 : (c * |g w - m w|) ^ (2 * k) / (2 * k).factorial ≤ X := Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [mul_pow, div_le_iff₀ (by positivity)] at h4
  have hck : 0 < c ^ (2 * k) := by positivity
  have h5 : |g w - m w| ^ (2 * k) ≤ X * (2 * k).factorial / c ^ (2 * k) := by
    rw [le_div_iff₀ hck]; linarith
  refine h5.trans ?_
  have h6 : X * (2 * k).factorial / c ^ (2 * k) = (2 * k).factorial / c ^ (2 * k) * X := by ring
  rw [h6]
  calc _ ≤ (2 * k).factorial / c ^ (2 * k) * (16384 * E * (δ⁻¹) ^ 4 * (1 + ‖w‖) ^ 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end IGBlueprint.Lib.N27_6Fin
