import IGBlueprint.Lib.PrintedP16PlaneInfinityCis

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.PlaneInf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N21_2Fin (bumpT ctr rad tests)


local instance : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})

variable (p : Seed) (hp : p.good) (J : Measure (PlanePair p))

/-! # The field represents the limit, up to one multiple of the period -/

/-- From the points of the circle on countably many tests to the representation. -/
theorem represents_of_cis {p : Seed} {e : PlaneRay} (h : Path p e) (hr : 0 < p.r)
    (M : PlaneField) (i j : ℕ) (hb : tsupport (bumpT i j : ℂ → ℝ) ⊆ outsideUpTo e ⊤)
    (hone : cis (M ((2 * π / p.r) • bumpT i j))
      = cis (∫ z, meanUpTo p e ⊤ z * ((2 * π / p.r) • bumpT i j) z))
    (hflat : ∀ k (a : ℝ), (a = 1 ∨ a = Real.sqrt 2) →
      tsupport (tests k : ℂ → ℝ) ⊆ outsideUpTo e ⊤ →
      cis (M (a • (tests k - mass (tests k) • bumpT i j)))
        = cis (∫ z, meanUpTo p e ⊤ z * (a • (tests k - mass (tests k) • bumpT i j)) z)) :
    ∃ n : ℤ, Represents M (outsideUpTo e ⊤) (fun w => meanUpTo p e ⊤ w + n * p.r) := by
  set O := outsideUpTo e ⊤ with hO
  set g := meanUpTo p e ⊤ with hg
  have hOo : IsOpen O := h.isOpen_top
  have hgc : ContinuousOn g O := h.continuousOn_limit
  have hint (χ : PlaneTest) (hχ : tsupport (χ : ℂ → ℝ) ⊆ O) : Integrable (fun z => g z * χ z) :=
    continuous_mul_test hOo hgc χ hχ
  set D : PlaneTest → ℝ := fun χ => M χ - ∫ z, g z * χ z with hD
  have hDs (a : ℝ) (χ : PlaneTest) : D (a • χ) = a * D χ := by
    have e : ∀ z, g z * (a • χ) z = a * (g z * χ z) := fun z => by
      change g z * (a * χ z) = _
      ring
    simp only [hD, map_smul, smul_eq_mul, e]
    rw [integral_const_mul]
    ring
  have hu : (2 * π / p.r) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ := sub_eq_of_cis hone
  have hDb : D (bumpT i j) = m * p.r := by
    have h1 : D ((2 * π / p.r) • bumpT i j) = m * (2 * π) := hm
    rw [hDs] at h1
    have hr0 := hr.ne'
    have hpi := Real.pi_ne_zero
    field_simp at h1
    linear_combination h1
  have htest (k) (hk : tsupport (tests k : ℂ → ℝ) ⊆ O) :
      M (tests k) = ∫ z, (g z + m * p.r) * tests k z := by
    set c := mass (tests k) with hc
    set χ := tests k - c • bumpT i j with hχ
    have h1 : D χ = D (tests k) - c * D (bumpT i j) := by
      have i1 := hint (tests k) hk
      have i2 := hint (bumpT i j) hb
      have e : ∀ z, g z * χ z = g z * tests k z - c * (g z * bumpT i j z) := fun z => by
        change g z * (tests k z - c * bumpT i j z) = _
        ring
      simp only [hD, e]
      rw [integral_sub i1 (i2.const_mul _), integral_const_mul, hχ, map_sub, map_smul, smul_eq_mul]
      ring
    obtain ⟨m1, hm1⟩ := sub_eq_of_cis (hflat k 1 (Or.inl rfl) hk)
    obtain ⟨m2, hm2⟩ := sub_eq_of_cis (hflat k (Real.sqrt 2) (Or.inr rfl) hk)
    have h2 : D χ = m1 * (2 * π) := by
      have : D ((1 : ℝ) • χ) = m1 * (2 * π) := hm1
      rwa [one_smul] at this
    have h3 : Real.sqrt 2 * D χ = m2 * (2 * π) := by
      rw [← hDs]; exact hm2
    have h4 : D χ = 0 := by
      have h5 : Real.sqrt 2 * m1 = m2 := by
        rw [h2] at h3
        have := Real.two_pi_pos.ne'
        exact mul_right_cancel₀ this (by linear_combination h3)
      have h6 : m1 = 0 := by
        by_contra h6
        have h7 : Irrational (Real.sqrt 2 * (m1 : ℝ)) := irrational_sqrt_two.mul_intCast h6
        rw [h5] at h7
        exact m2.not_irrational h7
      rw [h2, h6]
      simp
    have h8 : D (tests k) = c * (m * p.r) := by
      rw [← hDb]; linarith [h1, h4]
    have i1 := hint (tests k) hk
    have i2 : Integrable (tests k : ℂ → ℝ) :=
      (tests k).continuous.integrable_of_hasCompactSupport (tests k).hasCompactSupport
    have e : ∀ z, (g z + m * p.r) * tests k z = g z * tests k z + (m * p.r) * tests k z :=
      fun z => by ring
    simp only [e]
    rw [integral_add i1 (i2.const_mul _), integral_const_mul]
    change _ = _ + (m * p.r) * mass (tests k)
    change M (tests k) - (∫ z, g z * tests k z) = _ at h8
    rw [← hc]
    linear_combination h8
  refine ⟨m, fun ψ hψ => ?_⟩
  let U : Window := ⟨O, hOo⟩
  have hreg : LocallyIntegrableOn (fun z => g z + m * p.r) (points U) :=
    (hgc.add continuousOn_const).locallyIntegrableOn hOo.measurableSet
  have key := IGBlueprint.Lib.N21_2Fin.eq_of_tests (U := U)
    (f := fun φ => restrictField U M φ) (g := fun φ => regular U (fun z => g z + m * p.r) φ)
    (restrictField U M).continuous (regular U _).continuous
    (fun k hk => by
      rw [IGBlueprint.Lib.N21_2Fin.restrict_eval (U := ⊤) le_top M
          (IGBlueprint.Lib.N21_2Fin.toWin (V := U) (tests k) hk) (tests k) rfl,
        IGBlueprint.Lib.N25_2.regular_apply hreg]
      exact htest k hk)
    (IGBlueprint.Lib.N21_2Fin.toWin (V := U) ψ hψ)
  rw [IGBlueprint.Lib.N21_2Fin.restrict_eval (U := ⊤) le_top M
      (IGBlueprint.Lib.N21_2Fin.toWin (V := U) ψ hψ) ψ rfl,
    IGBlueprint.Lib.N25_2.regular_apply hreg] at key
  exact key

include hp in
/-- **The mean represents the field at the time infinity.** -/
theorem ae_repr_top (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw)
    {τ : PlaneRay → EReal} (hτ : AEMeasurable τ p.rayLaw) (hbot : ∀ᵐ e ∂p.rayLaw, τ e ≠ ⊥)
    (hstop : ∀ t : ℝ, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ e ≤ (t : EReal)})
    (M : PlanePair p → PlaneField)
    (hM : ModGreenGiven J (⨆ n, readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))) Prod.snd M
      (fun x => outsideUpTo x.1 (τ x.1)))
    (hpath : ∀ᵐ x ∂J, Path p x.1) :
    ∀ᵐ x ∂J, τ x.1 = ⊤ → ∃ n : ℤ, Represents (M x) (outsideUpTo x.1 ⊤)
      (fun w => meanUpTo p x.1 ⊤ w + n * p.r) := by
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have h1 (i j : ℕ) := ae_cis_top p hp J hJ hJf hτ hbot hstop M hM hpath
    ((2 * π / p.r) • bumpT i j) ⟨1, by
      rw [mass_smul_test, mass_bumpT, mul_one, Int.cast_one, mul_one]
      field_simp⟩
  have h2 (i j : ℕ) (k) (a : ℝ) := ae_cis_top p hp J hJ hJf hτ hbot hstop M hM hpath
    (a • (tests k - mass (tests k) • bumpT i j)) ⟨0, by
      have i1 : Integrable (tests k : ℂ → ℝ) :=
        (tests k).continuous.integrable_of_hasCompactSupport (tests k).hasCompactSupport
      have i2 : Integrable (bumpT i j : ℂ → ℝ) :=
        (bumpT i j).continuous.integrable_of_hasCompactSupport (bumpT i j).hasCompactSupport
      have e : mass (tests k - mass (tests k) • bumpT i j) = 0 := by
        have e1 : ∀ z, (tests k - mass (tests k) • bumpT i j) z
            = tests k z - mass (tests k) * bumpT i j z := fun _ => rfl
        change ∫ z, (tests k - mass (tests k) • bumpT i j) z = 0
        simp only [e1]
        rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
        change mass (tests k) - mass (tests k) * mass (bumpT i j) = 0
        rw [mass_bumpT, mul_one, sub_self]
      rw [mass_smul_test, e]
      simp⟩
  have h3 : ∀ᵐ x ∂J, ∀ i j, τ x.1 = ⊤ →
      tsupport (((2 * π / p.r) • bumpT i j : PlaneTest) : ℂ → ℝ) ⊆ outsideUpTo x.1 ⊤ →
      cis (M x ((2 * π / p.r) • bumpT i j))
        = cis (∫ z, meanUpTo p x.1 ⊤ z * ((2 * π / p.r) • bumpT i j) z) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => h1 i j
  have h4 : ∀ᵐ x ∂J, ∀ i j k, ∀ a ∈ ({1, Real.sqrt 2} : Set ℝ), τ x.1 = ⊤ →
      tsupport ((a • (tests k - mass (tests k) • bumpT i j) : PlaneTest) : ℂ → ℝ)
        ⊆ outsideUpTo x.1 ⊤ →
      cis (M x (a • (tests k - mass (tests k) • bumpT i j)))
        = cis (∫ z, meanUpTo p x.1 ⊤ z * (a • (tests k - mass (tests k) • bumpT i j)) z) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      (ae_ball_iff (Set.toFinite _).countable).2 fun a _ => h2 i j k a
  filter_upwards [h3, h4, hpath] with x h5 h6 hP htop
  rcases (outsideUpTo x.1 ⊤).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [he, subset_empty_iff, tsupport_eq_empty_iff] at hψ
    have e : ψ = 0 := DFunLike.coe_injective hψ
    subst e
    rw [map_zero]
    have e1 : ∀ z, (0 : PlaneTest) z = 0 := fun _ => rfl
    simp only [e1, mul_zero, integral_zero]
  obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.1 hP.isOpen_top z hz
  obtain ⟨i, j, -, -, hs⟩ := IGBlueprint.Lib.N21_2Fin.exists_ball_idx isOpen_ball
    (mem_ball_self hd) (ε := 1) one_pos
  have hb : tsupport (bumpT i j : ℂ → ℝ) ⊆ outsideUpTo x.1 ⊤ := by
    rw [IGBlueprint.Lib.N21_2Fin.tsupport_bumpT]
    exact hs.trans hB
  have hsm (c : ℝ) (χ : PlaneTest) :
      tsupport ((c • χ : PlaneTest) : ℂ → ℝ) ⊆ tsupport (χ : ℂ → ℝ) :=
    closure_mono (Function.support_const_smul_subset c (χ : ℂ → ℝ))
  refine represents_of_cis hP hr (M x) i j hb (h5 i j htop ((hsm _ _).trans hb))
    fun k a ha hk => h6 i j k a ha htop ((hsm _ _).trans ?_)
  have e : ((tests k - mass (tests k) • bumpT i j : PlaneTest) : ℂ → ℝ)
      = (tests k : ℂ → ℝ) - ((mass (tests k) • bumpT i j : PlaneTest) : ℂ → ℝ) := rfl
  rw [e]
  exact (tsupport_sub _ _).trans (union_subset hk ((hsm _ _).trans hb))

end IGBlueprint.PrintedIV.PlaneInf
