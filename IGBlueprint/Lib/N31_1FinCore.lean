import IGBlueprint.Lib.N31_1FinEst
import IGBlueprint.Lib.N31_1FinC1
import IGBlueprint.Lib.N31_1FinC2
import IGBlueprint.Lib.N31_1FinC3
import IGBlueprint.Lib.N31_1FinN3
import IGBlueprint.Lib.N31_1FinN7
import IGBlueprint.Lib.N31_1FinN8
import IGBlueprint.Lib.N31_1FinT2

/-!
# Node 31.1: the core estimate

`rec_bound`: over one record the ray from `0` meets none of the rays from the seats of `m` separated windows with a
probability at most `C m exp (-c Λ²) + (1 - p')^m`. `ae_goodF`: the almost sure properties. `coreEst_of`: the core estimate,
from the estimate for separated windows (`WindowTrials`).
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

variable {k : ℝ}

/-- **The estimate over one record.** -/
theorem rec_bound (hWT : WindowTrials) (hk : flowing k) :
    ∃ p' c C₁ Λ₁ : ℝ, 0 < p' ∧ p' ≤ 1 ∧ 0 < c ∧ 0 < C₁ ∧ 1 ≤ Λ₁ ∧
      ∀ {Λ : ℝ}, Λ₁ ≤ Λ → ∀ {m : ℕ} {d : Side} {e : PlaneRay} {y : Fin m → ℂ} {n : Fin m → ℕ} {C : ℝ}
        {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {Y : ℕ → ℂ} {J : PlaneField → ℤ} {T : ℕ → PlaneField → Ray}
        {μ : Measure PlaneField}, N29_7Fin.Fine e → Apart Λ y →
        (∀ j, ∀ x : ℝ, |x| ≤ Λ * (y j).im → (y j).re + x ∈ Bk d e 0) →
        (∀ j, cexp (Psi e 0 (y j)) = Y (n j)) → volume {t ∈ Bk d e 0 | ¬ Iso e 0 t} = 0 →
        e.trace 0 ⊆ ball 0 C → (∀ u : ℂ, Vis e 0 u → u.im ≤ 2 → cexp (Psi e 0 u) ∈ ball (0 : ℂ) C) →
        Measurable J → (∀ i, Measurable (T i)) → (∀ᵐ h ∂μ, GoodF hk F θ Y J T h) →
        (∀ᵐ h ∂μ, e.absolute 0 = (ray F θ 0 h).absolute 0) →
        μ.map (fun h => restrictField (ow e) (lft k θ (J h) h)) =
          (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) →
        μ {h | ∀ i, ¬ Joined (ln F θ 0 h) (ln F θ (Y i) h) (closedBall 0 C)} ≤
          ENNReal.ofReal (C₁ * m * Real.exp (-c * Λ ^ 2) + (1 - p') ^ m) := by
  obtain ⟨p₁, hp₁, h₁⟩ := exists_win_reader hk Side.left
  obtain ⟨p₂, hp₂, h₂⟩ := exists_win_reader hk Side.right
  obtain ⟨p', c, C₁, Λ₀, hp', hp1, hc, hC₁, hΛ₀, hW⟩ := hWT (min p₁ p₂) (lt_min hp₁ hp₂)
  obtain ⟨Λ₂, hΛ₂, hB⟩ := bankMean hk
  refine ⟨p', c, C₁, max 4 (max Λ₀ Λ₂), hp', hp1, hc, hC₁, le_max_of_le_left (by norm_num), ?_⟩
  intro Λ hΛ m d e y n C F θ Y J T μ hfe hap hbk hseat hnull htr hC hJ hT hgood hrec hlaw
  have hΛ4 : 4 ≤ Λ := (le_max_left _ _).trans hΛ
  have hw : ∀ j, Win0 Λ d e (y j).re (y j).im := fun j => ⟨hfe, hap.pos j, hΛ4, hap.small j, hbk j⟩
  have hmean := fun j => hB e hfe d (y j).re (y j).im Λ (hap.pos j) ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
    (hap.small j) (hbk j)
  have hadm : LQGMetric.ZBAdmissible (ow e) := adm_exterior hfe.gen 0
  have hfl : (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) = gffLaw (ow e) (e.extMean (sd k) 0) :=
    fieldLaw_full hfe.gen (sd k) 0
  -- the readers
  have hG : ∀ j : Fin m, ∃ G : Fld (hCap 2) → ℝ≥0∞, Measurable G ∧ (∀ u, G u ≤ 1) ∧
      min p₁ p₂ ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => d.sign * lam k) ∧
      ∀ᵐ h ∂μ, G (wrd k e (y j) (restrictField (ow e) (lft k θ (J h) h))) ≠ 0 →
        Joined (ln F θ 0 h) (ln F θ (Y (n j)) h) (closedBall 0 C) := fun j => by
    cases d with
    | left =>
      obtain ⟨G, g1, g2, g3, g4⟩ := h₁ (hw j) hnull hadm hfl (hmean j).2
      exact ⟨G, g1, g2, (min_le_left _ _).trans g3,
        g4 hJ (hT (n j)) hgood hrec hlaw htr hC (hseat j)⟩
    | right =>
      obtain ⟨G, g1, g2, g3, g4⟩ := h₂ (hw j) hnull hadm hfl (hmean j).2
      exact ⟨G, g1, g2, (min_le_right _ _).trans g3,
        g4 hJ (hT (n j)) hgood hrec hlaw htr hC (hseat j)⟩
  choose G hGm hG1 hGp hGj using hG
  have hm : ∀ j, MapsTo (wf e (y j).re (y j).im) (halfDisk 4) (points (ow e)) := fun j v hv => by
    rw [points_ow hfe.gen]; exact ((hw j).ext hv).1
  let Φ : Fld (ow e) → ℝ≥0∞ := fun g => ∏ j, (1 - G j (wrd k e (y j) g))
  have hΦ : Measurable Φ := Finset.measurable_fun_prod _ fun j _ =>
    measurable_const.sub ((hGm j).comp (measurable_wrd (hw j) (hm j)))
  have hlm : Measurable fun h : PlaneField => restrictField (ow e) (lft k θ (J h) h) :=
    (N25_2.measurable_restrictField le_top).comp (measurable_lft_J k θ hJ)
  have hWe : points (ow e) ⊆ e.exterior 0 := (points_ow hfe.gen).subset
  have hmp : Measurable (planeField (ow e) e (sd k) 0 : DiskField → Fld (ow e)) :=
    N27_1Q8.meas_pull (N21_2Fin.jd hfe.gen hWe) (N21_2Fin.ji hfe.gen hWe) (N21_2Fin.jm hfe.gen hWe)
      (N21_2Fin.contOn_chartTerm hfe.gen (sd k) hWe)
  have s1 : μ {h | ∀ i, ¬ Joined (ln F θ 0 h) (ln F θ (Y i) h) (closedBall 0 C)} ≤
      μ {h | 1 ≤ Φ (restrictField (ow e) (lft k θ (J h) h))} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_all_iff.2 hGj] with h hh hbad
    show 1 ≤ ∏ j, (1 - G j (wrd k e (y j) (restrictField (ow e) (lft k θ (J h) h))))
    have : ∀ j, G j (wrd k e (y j) (restrictField (ow e) (lft k θ (J h) h))) = 0 := fun j =>
      by_contra fun h0 => hbad (n j) (hh j h0)
    simp [this]
  have s2 : μ {h | 1 ≤ Φ (restrictField (ow e) (lft k θ (J h) h))} ≤
      ∫⁻ h, Φ (restrictField (ow e) (lft k θ (J h) h)) ∂μ := by
    have := mul_meas_ge_le_lintegral₀ (μ := μ) (hΦ.comp hlm).aemeasurable 1
    rwa [one_mul] at this
  have s3 : ∫⁻ h, Φ (restrictField (ow e) (lft k θ (J h) h)) ∂μ =
      ∫⁻ D, ∏ j, (1 - G j (pullAdd (hCap 2) (wch (y j)) (wL k e (y j)) D)) ∂gffLaw dWin (wM k e) := by
    rw [← lintegral_map (μ := μ) hΦ hlm, hlaw, lintegral_map hΦ hmp]
    refine lintegral_congr fun D => Finset.prod_congr rfl fun j _ => ?_
    rw [wrd_disc (hw j) hWe (hm j) D]
  refine s1.trans (s2.trans (s3.le.trans ?_))
  refine hW Λ ((le_max_left _ _).trans ((le_max_right _ _).trans hΛ)) m y hap (wM k e)
    (N21_3.harmonicOnNhd_harmonic _ _ _) (fun _ => d.sign * lam k) (fun j => wL k e (y j)) (fun j => wL_cont (hw j))
    (fun j => ?_) (fun j v hv => ?_) G hGm hG1 hGp
  · intro v hv
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ((hmean j).1 v hv)
    filter_upwards [(N26_2.isOpen_halfDisk 4).mem_nhds hv] with u hu using wL_mean (hw j) hu
  · rw [wL_mean (hw j) hv]
    exact (hmean j).2 v hv

end IGBlueprint.Lib.N31_1Fin
