import IGBlueprint.Lib.N31_1FinCore

/-!
# Node 31.1: the core estimate from the pieces

`ae_goodF`: almost every plane field has the properties `GoodF`. `coreEst_of`: the core estimate `CoreEst` from the lift law
and the estimate for separated windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Fin (Bk)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)
open IGBlueprint.Lib.N21_2Fin (planeField)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- An almost sure property of the canonical ray holds for the ray from `0` in the plane field. -/
theorem ae_ray_of (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂(sd k).rayLaw, Q e) : ∀ᵐ h ∂plaw (sd k), Q (ray F θ 0 h) :=
  ae_read (good hk) hF 0 _ (Q := fun y => Q y.1) (Rk.ae_entrance_fst (good hk) hQ)

/-- **Almost every plane field is good.** -/
theorem ae_goodF (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (Y : ℕ → ℂ)
    {J : PlaneField → ℤ}
    (hJ : ∀ᵐ h ∂plaw (sd k), ((ray F θ 0 h).addIndex (J h)).aligned (sd k) (moveField ⊤ 0 (θ * (sd k).σ) h)) :
    ∃ T : ℕ → PlaneField → Ray, (∀ i, Measurable (T i)) ∧ ∀ᵐ h ∂plaw (sd k), GoodF hk F θ Y J T h := by
  choose T hTm hT hT' using fun n => exists_ray_sample hk hF θ (Y n)
  obtain ⟨S, -, hS, hS1⟩ := exists_sample (good hk) hF 0 θ
  have hS2 : ∀ᵐ h ∂plaw (sd k), S h = ((ray F θ 0 h).addIndex (J h)).sequence := by
    filter_upwards [hS1, hJ] with h h1 h2 using h1 (J h) h2
  refine ⟨T, hTm, ?_⟩
  filter_upwards [ae_ray hk hF θ 0, ae_ray_of hk hF θ (N29_7Fin.ae_fine (good hk) hk.2),
    ae_all_iff.2 fun n => ae_smp hk hF (Y n) θ (hTm n) (hT n) (hT' n), hS2,
    ae_all_iff.2 fun n => ae_joined_of_trial h27 h28 hk hF θ hS (hS2.mono fun h hh => ⟨J h, hh⟩) (hT n) (hT' n)]
    with h h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, fun n d O K ht => h5 n d 0 O K (by rw [h4]; exact ht)⟩

/-- **The core estimate.** -/
theorem coreEst_of (h27 : Frozen27_5) (h28 : Frozen28_2) (hL : LiftLaw) (hWT : WindowTrials) : CoreEst := by
  intro k hk F hF θ
  obtain ⟨κ, c₀, C, hc₀, hC, hWS⟩ := windowSeats
  obtain ⟨p', c, C₁, Λ₁, hp', hp1, hc, hC₁, hΛ₁, hB⟩ := rec_bound hWT hk
  obtain ⟨J, hJm, hJ, hν⟩ := hL hk hF θ
  obtain ⟨ν, hνM, hνl, hνQ, hνR, hνB⟩ := recordInt hk hF θ
  refine ⟨C, hC, fun A => ?_⟩
  obtain ⟨K, hK, hN⟩ := coreNumbers κ c₀ p' c C₁ Λ₁ hc₀ hp' hp1 hc hC₁ A
  refine ⟨K, fun ε hε hε1 Y hY => ?_⟩
  have hprob := isProb_plaw (good hk)
  rcases hN ε hε hε1 with h1 | ⟨m, Λ, hm, hΛ, hcond, hle⟩
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  obtain ⟨T, hTm, hT⟩ := ae_goodF h27 h28 hk hF θ Y hJ
  refine (hνB _ _ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hle)
  · have hset : {h | ∀ n, ¬ Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C)} =
        ⋂ n, {h | Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C)}ᶜ := by
      ext h; simp
    rw [hset]
    exact NullMeasurableSet.iInter fun n => ((joinedLaw hk hF θ).1 0 (Y n) _ isClosed_closedBall).compl
  · have hiso : ∀ᵐ h ∂plaw (sd k), ∀ d : Side,
        volume {y ∈ Bk d (ray F θ 0 h) 0 | ¬ Iso (ray F θ 0 h) 0 y} = 0 := ae_ray_of hk hF θ (isoNull hk)
    filter_upwards [hνQ {h | GoodF hk F θ Y J T h} hT, hνR, hν ν hνM hνl, hiso,
      ae_ray_of hk hF θ (N29_7Fin.ae_fine (good hk) hk.2)] with h₀ g1 g2 g3 g4 g5
    obtain ⟨w1, w2, w3⟩ := hWS (ray F θ 0 h₀) g5
    obtain ⟨d, n, y, y1, y2, y3⟩ := w3 m Λ ε hm (hΛ₁.trans hΛ) hε hcond Y hY
    exact hB hΛ g5 y1 y2 y3 (g4 d) w1 w2 hJm hTm g1 (g2.mono fun h hh => hh.symm) g3

end IGBlueprint.Lib.N31_1Fin
