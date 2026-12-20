import IGBlueprint.Lib.N4_6Flare

/-! A compact curve in the closed half-plane whose real visits lie strictly
inside a prescribed base interval fits in a flared cap over that same base.
The flare and the vertical scale can both be chosen among positive rationals. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex

namespace IGBlueprint.Lib.N4_6FlaredCover

open IGBlueprint IGBlueprint.Lib.N4_6Flare
open QuantumZipper (Hbar)

/-- Every compact set in the closed half-plane with real contacts strictly
between the chosen base ends lies in the flared image of the closed upper
half-ball, with strict radius clearance. -/
theorem exists_flared_cover {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ Hbar)
    {c ρ : ℝ} (hρ : 0 < ρ) (hbase : ∀ z ∈ K, z.im = 0 → |z.re-c| < ρ) :
    ∃ (m h : ℚ) (hm : 0 ≤ (m : ℝ)) (hh : 0 < (h : ℝ)),
      K ⊆ flareHomeo c (m : ℝ) (h : ℝ) hm hh '' (ball (0 : ℂ) ρ ∩ Hbar) := by
  obtain ⟨M₀,hM₀⟩ := hK.isBounded.exists_norm_le
  let M := max M₀ 0 + |c| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMre (z : ℂ) (hz : z ∈ K) : |z.re-c| ≤ M := by
    have he := abs_sub z.re c
    have hre := abs_re_le_norm z
    dsimp [M]
    linarith [hM₀ z hz,le_max_left M₀ 0]
  have hMim (z : ℂ) (hz : z ∈ K) : z.im ≤ M := by
    have him := (le_abs_self z.im).trans (abs_im_le_norm z)
    dsimp [M]
    linarith [hM₀ z hz,le_max_left M₀ 0, abs_nonneg c]
  let B := K ∩ {z : ℂ | ρ ≤ |z.re-c| + z.im}
  have hBc : IsCompact B := hK.inter_right (isClosed_le continuous_const
    ((continuous_re.sub continuous_const).abs.add continuous_im))
  have hBpos (z : ℂ) (hz : z ∈ B) : 0 < z.im := by
    have hnon : 0 ≤ z.im := hKH hz.1
    rcases hnon.eq_or_lt with he | hp
    · have hb := hbase z hz.1 he.symm
      have hh := hz.2
      change ρ ≤ |z.re-c| + z.im at hh
      linarith
    · exact hp
  have hδ : ∃ δ > 0, ∀ z ∈ B, δ ≤ z.im := by
    rcases B.eq_empty_or_nonempty with hE | hne
    · exact ⟨1,zero_lt_one,fun z hz => (hE ▸ hz).elim⟩
    · obtain ⟨z,hz,hmin⟩ := hBc.exists_isMinOn hne continuous_im.continuousOn
      exact ⟨z.im,hBpos z hz,fun w hw => isMinOn_iff.1 hmin w hw⟩
  obtain ⟨δ,hδ,hδB⟩ := hδ
  obtain ⟨h,hh₀,hh₁⟩ := exists_rat_btwn (lt_add_one (max 1 (4*M/ρ)))
  have hhreal : 0 < (h : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hh₀.le)
  have hhone : 1 ≤ (h : ℝ) := (le_max_left _ _).trans hh₀.le
  have hhim : M/(h : ℝ) < ρ/4 := by
    apply (div_lt_iff₀ hhreal).2
    have hh' := (le_max_right (1 : ℝ) (4*M/ρ)).trans_lt hh₀
    have hh'' := (div_lt_iff₀ hρ).1 hh'
    nlinarith
  let T := 4*M*(h : ℝ)/(ρ*δ)
  obtain ⟨m,hm₀,hm₁⟩ := exists_rat_btwn (lt_add_one T)
  have hT : 0 < T := by dsimp [T]; positivity
  have hmreal : 0 ≤ (m : ℝ) := (hT.trans hm₀).le
  refine ⟨m,h,hmreal,hhreal,?_⟩
  let F := flareHomeo c (m : ℝ) (h : ℝ) hmreal hhreal
  intro z hz
  have hz0 : 0 ≤ z.im := hKH hz
  let Y := z.im/(h : ℝ)
  let D := 1+(m : ℝ)*|Y|
  have hY : 0 ≤ Y := div_nonneg hz0 hhreal.le
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hmreal (abs_nonneg Y))
  have hYz : Y ≤ z.im := (div_le_iff₀ hhreal).2 (by nlinarith)
  have hYM : Y < ρ/4 := ((div_le_div_iff_of_pos_right hhreal).2 (hMim z hz)).trans_lt hhim
  have hnorm : ‖F.symm z‖ ≤ |z.re-c|/D + Y := by
    change ‖(((z.re-c)/D : ℝ) : ℂ) + ((Y : ℝ) : ℂ)*I‖ ≤ _
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos hD,abs_of_nonneg hY]
  have hr : |z.re-c|/D + Y < ρ := by
    by_cases hzB : z ∈ B
    · have hδY : δ/(h : ℝ) ≤ Y := (div_le_div_iff_of_pos_right hhreal).2 (hδB z hzB)
      have hmD : (4*M)/ρ < (m : ℝ)*Y := by
        have hm' := (div_lt_iff₀ (mul_pos hρ hδ)).1 hm₀
        have hmul' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hhreal).1 hδY) hmreal
        have hp : 0 < ρ*(h : ℝ) := mul_pos hρ hhreal
        apply (div_lt_iff₀ hρ).2
        apply (mul_lt_mul_iff_right₀ hhreal).1
        nlinarith [mul_le_mul_of_nonneg_left hmul' hρ.le]
      have hsmall : M/D < ρ/4 := by
        apply (div_lt_iff₀ hD).2
        have he := (div_lt_iff₀ hρ).1 hmD
        dsimp [D]
        rw [abs_of_nonneg hY]
        nlinarith
      have hsmall' := ((div_le_div_iff_of_pos_right hD).2 (hMre z hz)).trans_lt hsmall
      linarith
    · have hnear : |z.re-c|+z.im < ρ := lt_of_not_ge fun he => hzB ⟨hz,he⟩
      have hhor : |z.re-c|/D ≤ |z.re-c| := (div_le_iff₀ hD).2 (by nlinarith [abs_nonneg (z.re-c)])
      linarith
  refine ⟨F.symm z,⟨mem_ball_zero_iff.2 (hnorm.trans_lt hr),?_⟩,F.apply_symm_apply z⟩
  change 0 ≤ ((((z.re-c)/D : ℝ) : ℂ) + ((Y : ℝ) : ℂ)*I).im
  simpa using hY

end IGBlueprint.Lib.N4_6FlaredCover
