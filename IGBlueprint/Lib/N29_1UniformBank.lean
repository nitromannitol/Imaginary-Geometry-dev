import IGBlueprint.Lib.N29_1OpeningClearance

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Every anchoring annulus in the prescribed finite family is uniformly
separated in angle from the driver, regardless of the rotation or force mark. -/
theorem opening_uniform_clearance :
    ∃ ε > 0, ε < π ∧ ∀ (a : OpeningCode) (w v ρ u : ℝ),
      |u| ∈ Icc (3*radius a/2) (2*radius a) →
      ∃ x ∈ Icc ε (fullTurn-ε),
        (PlaneTurn.before w v ρ (target a) (radius a) (anchor a)).f (u : ℂ) = cis (w+x) := by
  let B := fun a : OpeningCode => {u : ℝ | |u| ∈ Icc (3*radius a/2) (2*radius a)}
  let o := fun a : OpeningCode => PlaneTurn.before 0 0 0 (target a) (radius a) (anchor a)
  have hR (a : OpeningCode) : 0 < radius a := (opening_parameters a).1
  have hZ (a : OpeningCode) : 0 < (target a).im := by linarith [(opening_parameters a).2.1,hR a]
  have hB (a : OpeningCode) : IsCompact (B a) := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage continuous_abs)
    intro u hu
    have hu' : |u| ≤ 2*radius a := hu.2
    exact abs_le.1 hu'
  have hBn (a : OpeningCode) : (B a).Nonempty :=
    ⟨anchor a, (Ioo_subset_Icc_self (opening_parameters a).2.2)⟩
  have hcont (a : OpeningCode) : Continuous fun u : ℝ => ‖(o a).f (u : ℂ)-1‖ := by
    apply Continuous.norm
    apply Continuous.sub _ continuous_const
    unfold Opening.f
    apply (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).div
      (Complex.continuous_ofReal.sub continuous_const)
    intro u h
    have hh := congrArg Complex.im h
    simp [o,PlaneTurn.before] at hh
    linarith [hZ a]
  have hpos (a : OpeningCode) (u : ℝ) (hu : u ∈ B a) : 0 < ‖(o a).f (u : ℂ)-1‖ := by
    have hu0 : u ≠ 0 := by
      intro hc
      have h := hu.1
      rw [hc,abs_zero] at h
      linarith [hR a]
    apply norm_pos_iff.2
    intro h
    have hh : (o a).f (u : ℂ) = cis 0 := by
      rw [sub_eq_zero.mp h]
      simp [cis]
    exact opening_f_ne_driver (w := 0) (v := 0) (ρ := 0) (R := radius a)
      (x := anchor a) (hZ a) hu0 hh
  have hmin (a : OpeningCode) : ∃ m > 0, ∀ u ∈ B a, m ≤ ‖(o a).f (u : ℂ)-1‖ := by
    obtain ⟨u,hu,h⟩ := (hB a).exists_isMinOn (hBn a) (hcont a).continuousOn
    exact ⟨_,hpos a u hu,fun v hv => h hv⟩
  choose m hm hmb using hmin
  obtain ⟨a₀,-,ha₀⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  let ε := min (m a₀) (π/2)
  have hε : 0 < ε := lt_min (hm a₀) (by positivity)
  refine ⟨ε,hε,lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),fun a w v ρ u hu => ?_⟩
  have hu' : u ∈ Ioo (-(3*radius a)) (3*radius a) := by
    have hh := abs_le.1 hu.2
    exact ⟨by linarith [hh.1,hR a],by linarith [hh.2,hR a]⟩
  have h0 := opening_real_arguments 0 0 0 (target a) (radius a) (anchor a)
    (hR a) (opening_parameters a).2.1 u hu'
  let θ := ((o a).lift (u : ℂ)).im
  let x := toIcoMod Real.two_pi_pos 0 θ
  have hx : x ∈ Ico 0 fullTurn := by simpa [x,fullTurn] using toIcoMod_mem_Ico' Real.two_pi_pos θ
  have hxθ : cis x = cis θ := by
    unfold x
    rw [← self_sub_toIcoDiv_zsmul]
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-toIcoDiv Real.two_pi_pos 0 θ,?_⟩
    push_cast
    ring
  have hfx : (o a).f (u : ℂ) = cis x := h0.2.1.trans hxθ.symm
  have hdist : m a₀ ≤ ‖cis x-1‖ := by
    rw [← hfx]
    exact (ha₀ a (Finset.mem_univ _)).trans (hmb a u hu)
  have hc0 : cis 0 = 1 := by simp [cis]
  have hc1 : cis fullTurn = 1 := by
    have h := N21_2.cis_int 1
    simpa [fullTurn] using h
  have hl := norm_cis_sub_cis_le x 0
  have hr := norm_cis_sub_cis_le x fullTurn
  rw [hc0,sub_zero,abs_of_nonneg hx.1] at hl
  rw [hc1,abs_of_neg (sub_neg.2 hx.2),neg_sub] at hr
  have hεle : ε ≤ m a₀ := min_le_left _ _
  refine ⟨x,⟨hεle.trans (hdist.trans hl),by linarith [hεle.trans (hdist.trans hr)]⟩,?_⟩
  have he : (PlaneTurn.before w v ρ (target a) (radius a) (anchor a)).f (u : ℂ) =
      cis w*(o a).f (u : ℂ) := by
    simp only [o,PlaneTurn.f_apply,cis,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    ring
  rw [he,hfx,N21_2.cis_add]

end IGBlueprint.Lib.N29_1
