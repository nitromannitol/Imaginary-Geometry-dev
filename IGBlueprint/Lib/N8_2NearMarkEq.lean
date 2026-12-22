import IGBlueprint.Lib.N8_2NearMark

/-!
Card 07 of node 8.2: along a path with one near mark, a cut flow ending at a given separation is
the level-variable mark flow of the log-angle path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed InteractingSLE.Sec2.Jacobi
open InteractingSLE.Supp12.Aux4 InteractingSLE.Supp12.DS3Reach
open IGBlueprint.Lib.N8_2NearHit

section Entrance

variable {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞}

theorem near_mark_eq {R : ℝ≥0} {U : ℝ → ℝ} (he : 0 < e) (hκ : 0 < κ) (hρL : -2 < ρL 0)
    (hρR : -2 < ρR 0)
    (h : IsIntegratedSLEPath κ (fun _ : Fin 1 => 0) (fun _ => e) ρL ρR w vL vR b ζ)
    (hb : Continuous b) (hUc : Continuous U) (hU01 : ∀ v, U v ∈ Icc (0:ℝ) 1)
    (hUeq : ∀ u, U u = logAngle w vL vR ζ u) {t₁ : ℝ≥0} (ht₁ : (t₁ : ℝ≥0∞) < ζ)
    (hR : (R:ℝ) = sepN vL vR t₁) {δ : ℝ} {F : ℝ → ℝ} (hF : IsCut δ F)
    (hk : (R:ℝ) ^ 2 / (4 * δ ^ 2) < 1) (hsign : (∀ x, F x ≤ 0) ∨ ∀ x, 0 ≤ F x) {Y : ℝ≥0 → ℝ} {x₀ : ℝ}
    (hYc : ContinuousOn (fun s : ℝ => Y s.toNNReal) (Icc 0 t₁))
    (hY : ∀ t ≤ t₁, Y t = x₀ + ∫ s in (0:ℝ)..t, 2 * F (Y s.toNNReal - w s.toNNReal)) :
    Y t₁ = e + mark F (x₀ - e) (vPath (R := R) U hUc) R := by
  have hmaps : MapsTo Real.toNNReal (Icc (0:ℝ) t₁) {t | (t : ℝ≥0∞) < ζ} := by
    intro s hs
    have h1 : s.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 h1) ht₁
  have hmono : ∀ s₁ s₂ : ℝ≥0, s₁ ≤ s₂ → s₂ ≤ t₁ → sepN vL vR s₁ ≤ sepN vL vR s₂ := by
    intro s₁ s₂ h12 h2
    rcases h12.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (near_sepN_lt he hκ hρL hρR h ht₁ h3 h2).le
  have he_le : ∀ s : ℝ≥0, s ≤ t₁ → e ≤ sepN vL vR s := by
    intro s hs
    have h1 := hmono 0 s (zero_le) hs
    rwa [near_sepN_zero h] at h1
  -- the hitting time of the level of a separation is its time
  have hhit : ∀ s : ℝ≥0, s ≤ t₁ → hitTime vL vR ζ (log (sepN vL vR s)) = s := by
    intro s hs
    have hpos : 0 < sepN vL vR s := he.trans_le (he_le s hs)
    have hu : log e ≤ log (sepN vL vR s) := log_le_log he (he_le s hs)
    obtain ⟨hlt, hsep, -⟩ := near_hitTime_spec he hκ hρL hρR h hb hu
    rw [exp_log hpos] at hsep
    have hsζ : (s : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) ht₁
    rcases lt_trichotomy (hitTime vL vR ζ (log (sepN vL vR s))) s with h1 | h1 | h1
    · have h2 := near_sepN_lt he hκ hρL hρR h hsζ h1 le_rfl
      exact absurd hsep h2.ne
    · exact h1
    · have h2 := near_sepN_lt he hκ hρL hρR h hlt h1 le_rfl
      exact absurd hsep h2.ne'
  have h8 : 8 * (t₁:ℝ) ≤ (R:ℝ) ^ 2 := by
    have hRpos : (0:ℝ) < R := hR ▸ he.trans_le (he_le t₁ le_rfl)
    have h1 := near_eight_mul_hitTime_le he hκ hρL hρR h hb (log (R:ℝ))
    rw [exp_log hRpos] at h1
    have h2 : hitTime vL vR ζ (log (R:ℝ)) = t₁ := by rw [hR]; exact hhit t₁ le_rfl
    rwa [h2] at h1
  have hU : U = logAngle w vL vR ζ := funext hUeq
  have hlc : ContinuousOn (fun t : ℝ => sepN vL vR t.toNNReal) (Icc 0 t₁) := by
    have h1 := (near_continuousOn_vR h).comp continuous_real_toNNReal.continuousOn hmaps
    have h2 := (near_continuousOn_vL h).comp continuous_real_toNNReal.continuousOn hmaps
    exact h1.sub h2
  have hwc : ContinuousOn (fun s : ℝ => w s.toNNReal - e) (Icc 0 t₁) :=
    ((near_continuousOn_w h).comp continuous_real_toNNReal.continuousOn hmaps).sub
      continuousOn_const
  have key := mark_eq_of_level (R := R) (vPath (R := R) U hUc) (t₁ := t₁)
    (l := fun t : ℝ => sepN vL vR t.toNNReal) hlc
    (fun t ht => by
      have h1 : t.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 ht.2
      refine ⟨he.le.trans (he_le _ h1), ?_⟩
      rw [hR]
      exact hmono _ _ h1 le_rfl)
    (by simp only [Real.toNNReal_coe]; exact hR.symm)
    h8 (w := fun t => w t - e) hwc
    (fun s hs => by
      have h1 : s.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 hs.2
      have hpos : 0 < sepN vL vR s.toNNReal := he.trans_le (he_le _ h1)
      have hle : sepN vL vR s.toNNReal ≤ R := by rw [hR]; exact hmono _ _ h1 le_rfl
      have hu : log e ≤ log (sepN vL vR s.toNNReal) := log_le_log he (he_le _ h1)
      have hw := (near_recover he hκ hρL hρR h hb hu).2.2
      rw [hhit _ h1, ← hU] at hw
      rw [drv_vPath hUc hU01 ⟨hpos, hle⟩, hw]
      ring)
    (fun H hHm hH0 hHb t ht => by
      obtain ⟨Bd, hBd⟩ := hHb
      have h1 : t.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 ht.2
      have h2 := near_integral_coef_mul_eq (R := R) he hκ hρL hρR h hb hUc hU01 hUeq
        (t₀ := t.toNNReal) (lt_of_le_of_lt (ENNReal.coe_le_coe.2 h1) ht₁)
        (hR ▸ hmono _ _ h1 le_rfl) hHm hH0 hBd
      rw [Real.coe_toNNReal t ht.1] at h2
      exact h2)
    hF hk hsign (Y := fun t => Y t - e) (x₀ := x₀ - e) (hYc.sub continuousOn_const)
    (fun t ht => by
      have h1 := hY t ht
      have h2 : ∀ s : ℝ, Y s.toNNReal - e - (w s.toNNReal - e) = Y s.toNNReal - w s.toNNReal :=
        fun s => by ring
      simp only [h2]
      rw [h1]; ring)
  linarith

end Entrance

end IGBlueprint.Lib.N8_2Arc
