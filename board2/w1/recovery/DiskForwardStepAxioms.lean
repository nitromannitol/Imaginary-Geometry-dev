import IGBlueprint.Lib.RadialFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

variable {W : Angle} {T : ℝ≥0}

/-- Uniform local forward existence on a smaller disk, by the same
Picard–Lindelöf estimates as the reverse radial flow. -/
theorem radial_step_exists_forward (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {ρ₀ : ℝ} (hρ1 : ρ₀ < 1) :
    ∃ h > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h → ∀ ζ : ℂ, ‖ζ‖ ≤ ρ₀ →
      ∃ y : ℝ → ℂ, y a = ζ ∧ SolOn W a b y := by
  obtain ⟨ρ₁, hρ₁e⟩ : ∃ ρ₁ : ℝ, ρ₁ = (1 + ρ₀) / 2 := ⟨_, rfl⟩
  obtain ⟨arad, harade⟩ : ∃ r : ℝ, r = (1 - ρ₀) / 2 := ⟨_, rfl⟩
  have hρ₁ : ρ₁ < 1 := by rw [hρ₁e]; linarith
  have harad : 0 < arad := by rw [harade]; linarith
  have hsum : ρ₀ + arad = ρ₁ := by rw [hρ₁e, harade]; ring
  obtain ⟨Lv, hLve⟩ : ∃ L : ℝ, L = 2 / (1 - ρ₁) := ⟨_, rfl⟩
  have hLv : 0 < Lv := by rw [hLve]; exact div_pos two_pos (by linarith)
  refine ⟨arad / Lv, div_pos harad hLv, ?_⟩
  intro a b ha hab hb hba ζ hζ
  have hsub : Icc a b ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc ha hb
  have hball : ∀ x ∈ closedBall ζ arad, ‖x‖ ≤ ρ₁ := fun x hx => by
    have := norm_sub_norm_le x ζ
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith
  have hne : ∀ t : ℝ, ∀ x ∈ closedBall ζ arad, (1 : ℂ) - x * cis (-W t.toNNReal) ≠ 0 := by
    intro t x hx h
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_cis, mul_one] at this
    linarith [hball x hx]
  have hcis : ContinuousOn (fun t : ℝ => cis (-W t.toNNReal)) (Icc a b) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hW.mono hsub).neg).mul continuousOn_const)
  have hPL : IsPicardLindelof (radField W) (tmin := a) (tmax := b) ⟨a, le_rfl, hab⟩ ζ
      ⟨arad, harad.le⟩ 0 ⟨Lv, hLv.le⟩ (Real.toNNReal (1 + 2 / ((1 - ρ₁) * (1 - ρ₁)))) :=
    { lipschitzOnWith := fun t _ =>
        (radQ_field_lipschitz (cis (-W t.toNNReal)) (norm_cis _) hρ₁).mono
          (fun x hx => mem_closedBall_zero_iff.2 (hball x hx))
      continuousOn := fun x hx => by
        show ContinuousOn (fun t : ℝ => x * ((1 + x * cis (-W t.toNNReal)) /
          (1 - x * cis (-W t.toNNReal)))) (Icc a b)
        exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hcis)).div
          (continuousOn_const.sub (continuousOn_const.mul hcis)) (fun t _ => hne t x hx))
      norm_le := fun t _ x hx => by
        show ‖x * ((1 + x * cis (-W t.toNNReal)) / (1 - x * cis (-W t.toNNReal)))‖ ≤ Lv
        rw [norm_mul, norm_div]
        have h1 : ‖x‖ ≤ 1 := (hball x hx).trans hρ₁.le
        have h2 : ‖1 + x * cis (-W t.toNNReal)‖ ≤ 2 := by
          calc ‖1 + x * cis (-W t.toNNReal)‖ ≤ ‖(1 : ℂ)‖ + ‖x * cis (-W t.toNNReal)‖ :=
                norm_add_le _ _
            _ ≤ 2 := by rw [norm_one, norm_mul, norm_cis, mul_one]; linarith
        have h3 : 1 - ρ₁ ≤ ‖1 - x * cis (-W t.toNNReal)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (x * cis (-W t.toNNReal))
          rw [norm_one, norm_mul, norm_cis, mul_one] at this
          linarith [hball x hx]
        have hq := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) h2 (by linarith) h3
        rw [hLve]
        calc ‖x‖ * (‖1 + x * cis (-W t.toNNReal)‖ / ‖1 - x * cis (-W t.toNNReal)‖)
            ≤ 1 * (2 / (1 - ρ₁)) :=
              mul_le_mul h1 hq (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
          _ = 2 / (1 - ρ₁) := one_mul _
      mul_max_le := by
        show Lv * max (b - a) (a - a) ≤ arad - 0
        rw [sub_self, max_eq_left (by linarith : (0 : ℝ) ≤ b - a), sub_zero]
        calc Lv * (b - a) ≤ Lv * (arad / Lv) := mul_le_mul_of_nonneg_left hba hLv.le
          _ = arad := by field_simp }
  obtain ⟨α, hα0, hαball, hαder⟩ := pl_exists_mem hPL (mem_closedBall_self (NNReal.coe_nonneg _))
  refine ⟨α, hα0, fun r hr => ⟨?_, hαder r hr⟩⟩
  have := hball _ (hαball r)
  show α r ∈ Metric.ball (0 : ℂ) 1
  exact mem_ball_zero_iff.2 (by linarith)


/-- A point cannot cease to survive at a finite time while its earlier
images all stay in a fixed smaller closed disk. -/
theorem radialDomain_of_bounded_before (hW : Continuous W) {z : ℂ} (hz : z∈D)
    {ρ : ℝ} (hρ : ρ<1) (hBefore : ∀ s<T,z∈radialDomain W s ∧ ‖radialMap W s z‖≤ρ) :
    z∈radialDomain W T := by
  have hcont : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  by_cases hT : T=0
  · subst T
    have hn : ‖z‖<1 := mem_ball_zero_iff.1 hz
    obtain ⟨h,hh,hstep⟩ := radial_step_exists_forward hcont hn
    obtain ⟨y,hy,hs⟩ := hstep 0 0 le_rfl le_rfl (by simp) (by simpa using hh.le) z le_rfl
    exact ⟨y,hy,fun u hu => (hs u hu).1,fun u hu => (hs u hu).2⟩
  have hT0 : 0<(T:ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hT
  obtain ⟨h,hh,hstep⟩ := radial_step_exists_forward hcont hρ
  obtain ⟨v,hv,hvT⟩ := exists_between (show max 0 ((T:ℝ)-h)<(T:ℝ) from max_lt hT0 (by linarith))
  let s : ℝ≥0 := v.toNNReal
  have hv0 : 0≤v := (le_max_left _ _).trans hv.le
  have hs : (s:ℝ)=v := Real.coe_toNNReal _ hv0
  have hsT : s<T := by exact_mod_cast (show (s:ℝ)<(T:ℝ) by rwa [hs])
  have hlen : (T:ℝ)-(s:ℝ)≤h := by rw [hs];linarith [le_max_right (0:ℝ) ((T:ℝ)-h)]
  obtain ⟨hzs,hns⟩ := hBefore s hsT
  obtain ⟨y,hy⟩ := hzs
  have hY : radialMap W s z=y s := radialMap_eq hy
  obtain ⟨Y,hY0,hYsol⟩ := hstep s T s.2 (by exact_mod_cast hsT.le) le_rfl hlen (y s) (hY ▸ hns)
  refine ⟨fun u => if u≤(s:ℝ) then y u else Y u,?_,?_,?_⟩
  · change (if (0:ℝ)≤(s:ℝ) then y 0 else Y 0)=z
    rw [if_pos (show (0:ℝ)≤(s:ℝ) from s.2),hy.1]
  · intro u hu
    change (if u≤(s:ℝ) then y u else Y u)∈D
    by_cases hus : u≤(s:ℝ)
    · rw [if_pos hus]
      exact hy.2.1 ⟨hu.1,hus⟩
    · rw [if_neg hus]
      exact (hYsol u ⟨(not_le.1 hus).le,hu.2⟩).1
  · intro u hu
    apply hasDerivWithinAt_glue hu s.2 (by exact_mod_cast hsT.le)
    · intro hus
      change HasDerivWithinAt y (radField W u (if u≤(s:ℝ) then y u else Y u)) (Icc 0 (s:ℝ)) u
      have h := hy.2.2 u ⟨hu.1,hus⟩
      refine h.congr_deriv ?_
      have he : (if u≤(s:ℝ) then y u else Y u)=y u := if_pos hus
      exact congrArg (radField W u) he.symm
    · intro hus
      have he : (if u≤(s:ℝ) then y u else Y u)=Y u := by
        by_cases hh : u≤(s:ℝ)
        · rw [if_pos hh,le_antisymm hh hus,hY0]
        · rw [if_neg hh]
      change HasDerivWithinAt Y (radField W u (if u≤(s:ℝ) then y u else Y u)) (Icc (s:ℝ) (T:ℝ)) u
      simpa only [radField,he] using (hYsol u ⟨hus,hu.2⟩).2
    · exact hY0.symm

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.radial_step_exists_forward
#print axioms IGBlueprint.Lib.N21_1Pair.radialDomain_of_bounded_before
