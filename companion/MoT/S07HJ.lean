import MoT.S07HH
import MoT.S07HI

/-! # S07H, file J: for each pair of points the mean, and the product of the means plus the kernel, are martingales -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07H

open InteractingSLE.Ito

abbrev Qa : St →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ)))
abbrev Qb : St →L[ℝ] ℂ := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))).comp
  (ContinuousLinearMap.fst ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ)))
abbrev Da : St →L[ℝ] ℂ := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℝ × ℝ × ℝ))).comp
  (ContinuousLinearMap.snd ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ)))
abbrev Db : St →L[ℝ] ℂ := ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℝ × ℝ × ℝ))).comp
  (ContinuousLinearMap.snd ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {γ r : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {u₀ v₀ : Ω → ℝ}
  {c : ℝ → Ω → ℝ}

namespace Drive

variable (H : Drive γ r 𝓕 P B u₀ v₀ c)
include H

theorem pt_driver {z : ℂ} (hz : z ∈ D) (ω : Ω) (t : ℝ≥0) :
    pt' z (lq (uu γ r B u₀ c ω) t z 0) (alp r u₀ c t ω + γ * B t ω) = xr (uu γ r B u₀ c ω) t z := by
  rw [← fl_cis (H.contU ω) hz t.coe_nonneg, xr]
  simp only [dri, Real.toNNReal_coe]
  rfl

theorem pt_force {z : ℂ} (hz : z ∈ D) (ω : Ω) (t : ℝ≥0) :
    pt' z (lq (uu γ r B u₀ c ω) t z 0) (bet v₀ c t ω) = fl (uu γ r B u₀ c ω) t z * cis (-bet v₀ c t ω) :=
  (fl_cis (H.contU ω) hz t.coe_nonneg _).symm

theorem obs_a {z z' : ℂ} (hz : z ∈ D) (ω : Ω) (t : ℝ≥0) :
    obs γ r z Qa Da (state γ r B u₀ v₀ c z z' t ω, B t ω) = mmR γ r (uu γ r B u₀ c ω) (bet v₀ c t ω) t z := by
  rw [mmR, ← H.pt_driver hz ω t, ← H.pt_force hz ω t]; rfl

theorem obs_b {z z' : ℂ} (hz' : z' ∈ D) (ω : Ω) (t : ℝ≥0) :
    obs γ r z' Qb Db (state γ r B u₀ v₀ c z z' t ω, B t ω) = mmR γ r (uu γ r B u₀ c ω) (bet v₀ c t ω) t z' := by
  rw [mmR, ← H.pt_driver hz' ω t, ← H.pt_force hz' ω t]; rfl

theorem cov_ab {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (ω : Ω) (t : ℝ≥0) :
    cov z z' (state γ r B u₀ v₀ c z z' t ω, B t ω) = nnR (uu γ r B u₀ c ω) t z z' := by
  rw [nnR, fl_star (H.contU ω) hz hz' t.coe_nonneg]; rfl

theorem reg_state {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (ω : Ω) (t : ℝ≥0) :
    (state γ r B u₀ v₀ c z z' t ω, B t ω) ∈ reg z z' :=
  cpt'_subset hz hz' _ (H.norm_state_le (max_lt (mem_D.1 hz) (mem_D.1 hz')) (le_max_left _ _) (le_max_right _ _) ω le_rfl le_rfl)

theorem force_ratio {z : ℂ} (hz : z ∈ D) (ω : Ω) (t : ℝ≥0) :
    pt' z (lq (uu γ r B u₀ c ω) t z 0) (bet v₀ c t ω) =
      xr (uu γ r B u₀ c ω) t z / cis (bet v₀ c t ω - dri γ r B u₀ c t ω) := by
  have hne : cis (bet v₀ c t ω - dri γ r B u₀ c t ω) ≠ 0 := Complex.exp_ne_zero _
  rw [H.pt_force hz, eq_div_iff hne, xr, mul_assoc]
  congr 1
  simp only [cis]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem gens (hγ : γ ≠ 0) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) :
    ∀ᵐ ω ∂P, ∀ᵐ s : ℝ, 0 < s →
      itoGen (obs γ r z Qa Da) (state γ r B u₀ v₀ c z z' s.toNNReal ω, B s.toNNReal ω) (vel γ r B u₀ c z z' s ω) = 0 ∧
      itoGen (fun q => obs γ r z Qa Da q * obs γ r z' Qb Db q + cov z z' q)
        (state γ r B u₀ v₀ c z z' s.toNNReal ω, B s.toNNReal ω) (vel γ r B u₀ c z z' s ω) = 0 := by
  filter_upwards [H.rel] with ω hω
  filter_upwards [hω] with s hs h0
  obtain ⟨h1, h2⟩ := hs h0
  lift s to ℝ≥0 using h0.le
  simp only [Real.toNNReal_coe]
  have hR := H.reg_state hz hz' ω s
  have g1 : itoGen (obs γ r z Qa Da) (state γ r B u₀ v₀ c z z' s ω, B s ω) (vel γ r B u₀ c z z' s ω) = 0 :=
    gen_obs hγ hR.1 (H.pt_driver hz ω s) (H.force_ratio hz ω s) (Lib.norm_cis _) h1 h2 rfl rfl rfl rfl rfl
  have g2 : itoGen (obs γ r z' Qb Db) (state γ r B u₀ v₀ c z z' s ω, B s ω) (vel γ r B u₀ c z z' s ω) = 0 :=
    gen_obs hγ hR.2 (H.pt_driver hz' ω s) (H.force_ratio hz' ω s) (Lib.norm_cis _) h1 h2 rfl rfl rfl rfl rfl
  exact ⟨g1, gen_prod hγ rfl rfl hR.1 hR.2 (H.pt_driver hz ω s) (H.pt_driver hz' ω s) g1 g2 rfl rfl rfl rfl⟩

/-- **The mean at one point is a martingale.** -/
theorem mart_one (hγ : γ ≠ 0) {ρ : ℝ} (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) (L : ℝ≥0) :
    Martingale (fun t ω => mmR γ r (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) z) 𝓕 P := by
  have hzD := mem_D.2 (hz.trans_lt hρ)
  have h := H.martingale_state hρ hz hz (Φ := obs γ r z Qa Da) (fun p hp => (contDiffAt_obs hp.1).contDiffWithinAt)
    ((H.gens hγ hzD hzD).mono fun ω h => h.mono fun s h h0 => (h h0).1) (L := L) (K := Km γ r ρ L)
    (fun ω t ht => by
      rw [H.obs_a hzD]; exact abs_mmR_le (H.contU ω) hρ hz _ t.coe_nonneg (NNReal.coe_le_coe.2 ht))
  simpa only [H.obs_a hzD] using h

/-- **The product of the means plus the kernel is a martingale.** -/
theorem mart_two (hγ : γ ≠ 0) {ρ : ℝ} (hρ : ρ < 1) {z z' : ℂ} (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) (L : ℝ≥0) :
    Martingale (fun t ω => mmR γ r (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) z *
      mmR γ r (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) z' + nnR (uu γ r B u₀ c ω) (min t L : ℝ≥0) z z') 𝓕 P := by
  have hzD := mem_D.2 (hz.trans_lt hρ)
  have hzD' := mem_D.2 (hz'.trans_lt hρ)
  have h := H.martingale_state hρ hz hz' (Φ := fun q => obs γ r z Qa Da q * obs γ r z' Qb Db q + cov z z' q)
    (fun p hp => (((contDiffAt_obs hp.1).mul (contDiffAt_obs hp.2)).add (contDiffAt_cov hp.1 hp.2)).contDiffWithinAt)
    ((H.gens hγ hzD hzD').mono fun ω h => h.mono fun s h h0 => (h h0).2) (L := L) (K := Km γ r ρ L * Km γ r ρ L + Kn ρ L)
    (fun ω t ht => by
      simp only [H.obs_a hzD, H.obs_b hzD', H.cov_ab hzD hzD']
      have ht' : (t : ℝ) ≤ L := NNReal.coe_le_coe.2 ht
      have a1 := abs_mmR_le (H.contU ω) (γ := γ) (r := r) hρ hz (bet v₀ c t ω) t.coe_nonneg ht'
      have a2 := abs_mmR_le (H.contU ω) (γ := γ) (r := r) hρ hz' (bet v₀ c t ω) t.coe_nonneg ht'
      have a3 := abs_nnR_le (H.contU ω) hρ hz hz' t.coe_nonneg ht'
      refine (abs_add_le _ _).trans (add_le_add ?_ a3)
      rw [abs_mul]
      exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1))
  simpa only [H.obs_a hzD, H.obs_b hzD', H.cov_ab hzD hzD'] using h

end Drive

end MoT.S07H
