import IGBlueprint.Lib.RingStrandsLocDef

/-!
# The pieces are enough for the localisation
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N27_1Fin (Bk)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem ae_goodL (h2 : TrialLoc) (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (Y : ℕ → ℂ) {J : PlaneField → ℤ}
    (hJ : ∀ᵐ h ∂plaw (sd k), ((ray F θ 0 h).addIndex (J h)).aligned (sd k) (moveField ⊤ 0 (θ * (sd k).σ) h)) :
    ∃ T : ℕ → PlaneField → Ray, (∀ i, Measurable (T i)) ∧ ∀ᵐ h ∂plaw (sd k), GoodL hk F θ Y J T h := by
  choose T hTm hT hT' using fun n => exists_ray_sample hk hF θ (Y n)
  obtain ⟨S, -, hS, hS1⟩ := exists_sample (good hk) hF 0 θ
  have hS2 : ∀ᵐ h ∂plaw (sd k), S h = ((ray F θ 0 h).addIndex (J h)).sequence := by
    filter_upwards [hS1, hJ] with h h1 h2 using h1 (J h) h2
  have hS3 := hS2.mono fun h hh => (⟨J h, hh⟩ : ∃ j : ℤ, S h = ((ray F θ 0 h).addIndex j).sequence)
  refine ⟨T, hTm, ?_⟩
  filter_upwards [ae_ray hk hF θ 0, ae_ray_of hk hF θ (N29_7Fin.ae_fine (good hk) hk.2),
    ae_all_iff.2 fun n => ae_smp hk hF (Y n) θ (hTm n) (hT n) (hT' n), hS2,
    ae_all_iff.2 fun n => ae_joined_of_trial IGBlueprint.n27_5 IGBlueprint.n28_2 hk hF θ hS hS3 (hT n) (hT' n),
    ae_all_iff.2 fun n => h2 hk hF θ hS hS3 (hT n) (hT' n)] with h h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2, h3, fun n d O K ht => h5 n d 0 O K (by rw [h4]; exact ht)⟩,
    fun n d O ht => h6 n d 0 O (by rw [h4]; exact ht)⟩

theorem locCore_of (h1 : NullLoc) (h2 : TrialLoc) (h3 : TipSeats) (h4 : LocRec) : LocCore := by
  intro k hk F hF θ ε hε Y hY
  obtain ⟨p', c, C₁, Λ₁, hp', hp1, hc, hC₁, hΛ₁, hB⟩ := h4 hk
  obtain ⟨J, hJm, hJ, hν⟩ := liftLaw hk hF θ
  obtain ⟨ν, hνM, hνl, hνQ, hνR, hνB⟩ := recordInt hk hF θ
  obtain ⟨T, hTm, hT⟩ := ae_goodL h2 hk hF θ Y hJ
  have hprob := isProb_plaw (good hk)
  have hnull : NullMeasurableSet {h | ∀ n, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε} (plaw (sd k)) := by
    have hset : {h | ∀ n, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε} =
        ⋂ n, {h | LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε}ᶜ := by ext h; simp
    rw [hset]
    exact NullMeasurableSet.iInter fun n => (h1 hk hF θ 0 (Y n) 0 ε).compl
  have hiso : ∀ᵐ h ∂plaw (sd k), ∀ d : Side,
      volume {y ∈ Bk d (ray F θ 0 h) 0 | ¬ Iso (ray F θ 0 h) 0 y} = 0 := ae_ray_of hk hF θ (isoNull hk)
  have hle : ∀ (m : ℕ) (Λ : ℝ), Λ₁ ≤ Λ → plaw (sd k) {h | ∀ n, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε} ≤
      ENNReal.ofReal (C₁ * m * Real.exp (-c * Λ ^ 2) + (1 - p') ^ m) := fun m Λ hΛ => by
    refine hνB _ _ hnull ?_
    filter_upwards [hνQ {h | GoodL hk F θ Y J T h} hT, hνR, hν ν hνM hνl, hiso,
      ae_ray_of hk hF θ (N29_7Fin.ae_fine (good hk) hk.2)] with h₀ g1 g2 g3 g4 g5
    obtain ⟨d, n, y, hy⟩ := h3 (ray F θ 0 h₀) g5 m Λ ε (hΛ₁.trans hΛ) hε Y hY
    exact hB hΛ hε g5 hy (g4 d) hJm hTm g1 (g2.mono fun h hh => hh.symm) g3
  have hlim1 : ∀ m : ℕ, plaw (sd k) {h | ∀ n, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε} ≤
      ENNReal.ofReal ((1 - p') ^ m) := fun m => by
    have e1 : Tendsto (fun Λ : ℝ => -c * Λ ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    have e2 : Tendsto (fun Λ : ℝ => C₁ * m * Real.exp (-c * Λ ^ 2) + (1 - p') ^ m) atTop (𝓝 ((1 - p') ^ m)) := by
      simpa using ((Real.tendsto_exp_atBot.comp e1).const_mul (C₁ * m)).add_const ((1 - p') ^ m)
    exact ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp e2)
      ((eventually_ge_atTop Λ₁).mono fun Λ hΛ => hle m Λ hΛ)
  have hzero : plaw (sd k) {h | ∀ n, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε} = 0 := by
    have e3 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - p') ^ m)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - p') (by linarith))
      rwa [ENNReal.ofReal_zero] at this
    exact le_antisymm (ge_of_tendsto e3 (Eventually.of_forall hlim1)) bot_le
  have := measure_eq_zero_iff_ae_notMem.1 hzero
  filter_upwards [this] with h hh
  by_contra hn
  exact hh fun n hj => hn ⟨n, hj⟩

/-- **The root of the localisation.** -/
theorem localJoin_of (h1 : NullLoc) (h2 : TrialLoc) (h3 : TipSeats) (h4 : LocRec) (h5 : LocInv) : LocalJoin :=
  h5 h1 (locCore_of h1 h2 h3 h4)

end IGBlueprint.Lib.RingStrands
