import IGBlueprint.Lib.N80_3FinCfdHrm
import IGBlueprint.Lib.N79_2DiskCM
import IGBlueprint.Lib.N21_3Var
import IGBlueprint.Lib.N26_1FinPlate
import InteractingSLE.GFF.LocalSets.BoundaryVanishing

/-!
# The harmonic part of the disk field in a window which contains a ring: a tail bound uniform in the window

The disk field is the field of the window `W` plus an independent harmonic function. On a circle inside the ring this function is bounded by
a constant, up to small probability; the constant depends on the radii and on the probability, not on `W` (`harm_tail`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open IGBlueprint LQGMetric InteractingSLE.GFF

theorem dWin_coe : ((dWin : Window) : Set ℂ) = ball (0 : ℂ) 1 := N21_1Pair.points_diskWin

theorem le_dWin {W : Window} (h : points W ⊆ ball 0 1) : W ≤ dWin := fun z hz => by
  change z ∈ (dWin : Set ℂ); rw [dWin_coe]; exact h hz

/-- The variance of a bump of fixed radius is bounded on a smaller disk. -/
theorem bump_var {t δ : ℝ} (ht : t < 1) (hδ : 0 < δ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ (x : ℂ) (hB : closedBall x δ ⊆ (dWin : Set ℂ)),
    closedBall x δ ⊆ closedBall 0 t → greenCov (points dWin) (bumpTest x hδ hB : Test dWin) (bumpTest x hδ hB : Test dWin) ≤ V := by
  have hadm : ZBAdmissible dWin := N21_1Pair.diskWin_admissible
  obtain ⟨χ, hχ, hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := dWin) (isCompact_closedBall (0 : ℂ) t)
    (by rw [dWin_coe]; exact closedBall_subset_ball ht)
  set c := √(QuantumZipper.zeroGFFTestCov dWin χ χ) with hc
  refine ⟨(expNegInvGlue 1 * c) ^ 2, sq_nonneg _, fun x hB hx => ?_⟩
  have h1 := N21_3.norm_zbRiesz_leV hadm (g := bumpTest x hδ hB) (χ := χ) (fun x => (hχ x).1) (expNegInvGlue.nonneg 1) fun y => by
    rw [coe_bumpTest, abs_of_nonneg (bumpFun_nonneg _ _ _)]
    by_cases hy : y ∈ closedBall x δ
    · rw [hχ1 (hx hy), Pi.one_apply, mul_one]; exact bumpFun_le _ _ _
    · rw [bumpFun_eq_zero hδ (not_le.1 hy).le]
      exact mul_nonneg (expNegInvGlue.nonneg 1) (hχ y).1
  have h2 : greenCov (points dWin) (bumpTest x hδ hB : Test dWin) (bumpTest x hδ hB : Test dWin) =
      ‖zbRiesz dWin (bumpTest x hδ hB)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; exact zeroGFFTestCov_eq_inner hadm _ _
  rw [h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Exponential moments of the harmonic part at a point, uniform in the window. -/
theorem harm_exp {t δ : ℝ} (ht : t < 1) (hδ : 0 < δ) : ∃ M : ℝ, 0 < M ∧ ∀ (W : Window), points W ⊆ ball 0 1 →
    ∀ (P : Measure (Fld dWin)) [IsProbabilityMeasure P] (hU : Fld dWin → Fld dWin), IsZeroBoundaryGFF dWin id P →
    IsMarkovDecomposition W dWin id hU P → ∀ (S : Set (Fld dWin)) (G : Fld dWin × ℂ → ℝ), P Sᶜ = 0 →
    (∀ ω ∈ S, ∃ g, IsHarmRep W (restrictDist W (id ω - hU ω)) g) →
    (∀ ω ∈ S, ∀ g, IsHarmRep W (restrictDist W (id ω - hU ω)) g → ∀ y ∈ (W : Set ℂ), G (ω, y) = g y) →
    ∀ x : ℂ, closedBall x δ ⊆ closedBall 0 t → closedBall x δ ⊆ points W → ∀ l : ℝ, l ^ 2 = 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * G (ω, x))) ∂P ≤ ENNReal.ofReal M := by
  obtain ⟨V, hV0, hV⟩ := bump_var ht hδ
  refine ⟨Real.exp ((δ ^ 2 * bumpMass)⁻¹ ^ 2 * V / 2), Real.exp_pos _, ?_⟩
  intro W hW P _ hU hh hd S G hS hrep hG x hx hxW l hl
  have hle := le_dWin hW
  have hxD : closedBall x δ ⊆ (dWin : Set ℂ) := hxW.trans hle
  have hm0 : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  set ρ : Test dWin := bumpTest x hδ hxD with hρ
  have h1 := lintegral_exp_sub_markov hh hd ρ ((tsupport_bumpFun_subset hδ).trans hxW) (l / (δ ^ 2 * bumpMass))
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (l * G (ω, x))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l / (δ ^ 2 * bumpMass) * (id ω ρ - hU ω ρ))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hS] with ω hω
    obtain ⟨g, hg⟩ := hrep ω hω
    rw [hG ω hω g hg x (hxW (mem_closedBall_self hδ.le))]
    have h3 : (id ω - hU ω) ρ = g x * (δ ^ 2 * bumpMass) := apply_bumpTest_of_isHarmRep hle hg hδ hxW
    have h4 : id ω ρ - hU ω ρ = g x * (δ ^ 2 * bumpMass) := h3
    have hb := bumpMass_pos.ne'
    rw [h4]
    congr 2
    field_simp
  rw [h2, h1]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h5 := hV x hxD hx
  have h6 : 0 ≤ greenCov (points W) ρ ρ := N26_1Fin.greenCov_nonneg N21_1Pair.diskWin_admissible hle ρ
  have h7 : (l / (δ ^ 2 * bumpMass)) ^ 2 = (δ ^ 2 * bumpMass)⁻¹ ^ 2 := by rw [div_pow, hl, one_div, inv_pow]
  rw [h7]
  have h8 : QuantumZipper.zeroGFFTestCov dWin ρ ρ - QuantumZipper.zeroGFFTestCov W ρ ρ ≤ V := by
    have h5' : QuantumZipper.zeroGFFTestCov dWin ρ ρ ≤ V := h5
    have h6' : 0 ≤ QuantumZipper.zeroGFFTestCov W ρ ρ := h6
    linarith
  have h9 : (0 : ℝ) ≤ (δ ^ 2 * bumpMass)⁻¹ ^ 2 := sq_nonneg _
  have h10 := mul_le_mul_of_nonneg_left h8 h9
  linarith

/-- **The tail bound.** On the circle of radius `s` the harmonic part is at most `N` up to probability `p`, for every window which contains the ring. -/
theorem harm_tail {r s : ℝ} (hrs : r < s) (hs1 : s < 1) {p : ℝ≥0∞} (hp : 0 < p) : ∃ N : ℝ, 0 < N ∧ ∀ (W : Window),
    points W ⊆ ball 0 1 → ring r ⊆ points W →
    ∀ (P : Measure (Fld dWin)) [IsProbabilityMeasure P] (hU : Fld dWin → Fld dWin), IsZeroBoundaryGFF dWin id P →
    IsMarkovDecomposition W dWin id hU P → ∃ E : Set (Fld dWin), MeasurableSet E ∧ P Eᶜ ≤ p ∧
      ∀ ω ∈ E, ∀ g, IsHarmRep W (restrictDist W (id ω - hU ω)) g → ∀ z : ℂ, ‖z‖ = s → |g z| ≤ N := by
  wlog hpt : p ≠ ⊤ generalizing p
  · obtain ⟨N, hN, h⟩ := this one_pos ENNReal.one_ne_top
    refine ⟨N, hN, fun W h1 h2 P _ hU h3 h4 => ?_⟩
    obtain ⟨E, hE, -, h5⟩ := h W h1 h2 P hU h3 h4
    exact ⟨E, hE, by rw [not_not.1 hpt]; exact le_top, h5⟩
  set δ := min (s - r) (1 - s) / 3 with hδd
  have hδ : 0 < δ := div_pos (lt_min (by linarith) (by linarith)) three_pos
  have hδ1 : 3 * δ ≤ s - r := by have := min_le_left (s - r) (1 - s); rw [hδd]; linarith
  have hδ2 : 3 * δ ≤ 1 - s := by have := min_le_right (s - r) (1 - s); rw [hδd]; linarith
  obtain ⟨M, hM, hexp⟩ := harm_exp (t := s + 2 * δ) (by linarith) hδ
  set A : Set ℂ := {z | s - δ ≤ ‖z‖ ∧ ‖z‖ ≤ s + δ} with hA
  have hAm : MeasurableSet A := (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hAv : volume A ≠ ⊤ := ((measure_mono (fun z hz => mem_closedBall_zero_iff.2 hz.2 : A ⊆ closedBall 0 (s + δ))).trans_lt
    measure_closedBall_lt_top).ne
  have hnear : ∀ {x y : ℂ}, y ∈ closedBall x δ → |‖y‖ - ‖x‖| ≤ δ := fun {x y} hy =>
    (abs_norm_sub_norm_le y x).trans (by rwa [mem_closedBall, dist_eq_norm] at hy)
  have hm0 : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  set C : ℝ≥0∞ := 2 * ENNReal.ofReal M * volume A with hC
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hAv
  set Λ : ℝ≥0∞ := (C + 1) / p with hΛ
  have hΛt : Λ ≠ ⊤ := (ENNReal.div_lt_top (ENNReal.add_ne_top.2 ⟨hCt, ENNReal.one_ne_top⟩) hp.ne').ne
  have hΛ0 : Λ ≠ 0 := (ENNReal.div_pos (by simp) hpt).ne'
  set B : ℝ := (ENNReal.ofReal (expNegInvGlue 1) * Λ).toReal with hB
  refine ⟨max 1 (Real.log (B / (δ ^ 2 * bumpMass))), lt_max_of_lt_left one_pos, ?_⟩
  intro W hW hrW P _ hU hh hd
  have hle := le_dWin hW
  have hYm : Measurable fun ω : Fld dWin => id ω - hU ω := measurable_distOn_iff.2 fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hd.isZBGFFExtOn.measurable)
  obtain ⟨S, G, hSm, hPS, hGm, hrep, hG⟩ := exists_measurable_harmonic_version hle hYm hd.ae_harmonic
  have hbW : ∀ x ∈ A, closedBall x δ ⊆ closedBall 0 (s + 2 * δ) ∧ closedBall x δ ⊆ points W := fun x hx => by
    refine ⟨fun y hy => ?_, fun y hy => hrW ?_⟩
    · have := abs_le.1 (hnear hy); exact mem_closedBall_zero_iff.2 (by linarith [hx.2])
    · have := abs_le.1 (hnear hy); exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm : ∀ l : ℝ, Measurable fun q : Fld dWin × ℂ => ENNReal.ofReal (Real.exp (l * G q)) := fun l =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hGm))
  set J : ℝ → Fld dWin → ℝ≥0∞ := fun l ω => ∫⁻ y in A, ENNReal.ofReal (Real.exp (l * G (ω, y))) with hJ
  have hJm : ∀ l, Measurable (J l) := fun l => (hm l).lintegral_prod_right'
  have hJi : ∀ l : ℝ, l ^ 2 = 1 → ∫⁻ ω, J l ω ∂P ≤ ENNReal.ofReal M * volume A := fun l hl => by
    rw [hJ, lintegral_lintegral_swap (hm l).aemeasurable, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y hy =>
      hexp W hW P hU hh hd S G hPS hrep hG y (hbW y hy).1 (hbW y hy).2 l hl
  set T : Set (Fld dWin) := {ω | Λ ≤ J 1 ω + J (-1) ω} with hT
  have hTm : MeasurableSet T := measurableSet_le measurable_const ((hJm 1).add (hJm (-1)))
  have hTp : P T ≤ p := by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := P) ((hJm 1).add (hJm (-1))).aemeasurable Λ
    have h2 : ∫⁻ ω, (J 1 + J (-1)) ω ∂P ≤ C := by
      simp only [Pi.add_apply]
      rw [lintegral_add_left (hJm 1), hC, two_mul, add_mul]
      exact add_le_add (hJi 1 (by norm_num)) (hJi (-1) (by norm_num))
    have h3 : Λ * P T ≤ C + 1 := h1.trans (h2.trans le_self_add)
    have h4 : P T ≤ (C + 1) / Λ := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hΛ0) (Or.inl hΛt), mul_comm]; exact h3
    refine h4.trans (ENNReal.div_le_of_le_mul ?_)
    rw [hΛ, ENNReal.mul_div_cancel hp.ne' hpt]
  refine ⟨S ∩ Tᶜ, hSm.inter hTm.compl, ?_, ?_⟩
  · rw [compl_inter, compl_compl]
    exact (measure_union_le _ _).trans (by rw [hPS, zero_add]; exact hTp)
  · rintro ω ⟨hω, hωT⟩ g hg z hz
    have hzA : z ∈ A := ⟨by linarith, by linarith⟩
    have hballA : closedBall z δ ⊆ A := fun y hy => by
      have := abs_le.1 (hnear hy); exact ⟨by linarith, by linarith⟩
    have hAW : A ⊆ (W : Set ℂ) := fun y hy => (hbW y hy).2 (mem_closedBall_self hδ.le)
    have hωT' : J 1 ω + J (-1) ω < Λ := not_le.1 hωT
    have key : ∀ l : ℝ, J l ω ≤ Λ → Real.exp (l * g z) ≤ B / (δ ^ 2 * bumpMass) := fun l hl => by
      have h1 := ofReal_exp_mul_le_lintegral_of_harmonic W.isOpen hg.1 hδ (hbW z hzA).2 l hballA
      have h2 : ∫⁻ y in A, ENNReal.ofReal (Real.exp (l * g y)) = J l ω := by
        refine setLIntegral_congr_fun hAm fun y hy => ?_
        rw [hG ω hω g hg y (hAW hy)]
      rw [h2] at h1
      have h3 : ENNReal.ofReal (Real.exp (l * g z) * (δ ^ 2 * bumpMass)) ≤ ENNReal.ofReal (expNegInvGlue 1) * Λ :=
        h1.trans (by gcongr)
      have h4 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛt)).1 h3
      rwa [le_div_iff₀ hm0]
    have h1 := key 1 (le_self_add.trans hωT'.le)
    have h2 := key (-1) (le_add_self.trans hωT'.le)
    have hpos : 0 < B / (δ ^ 2 * bumpMass) := (Real.exp_pos _).trans_le h1
    rw [← Real.le_log_iff_exp_le hpos] at h1 h2
    refine (abs_le.2 ⟨by linarith, by linarith⟩ : |g z| ≤ Real.log (B / (δ ^ 2 * bumpMass))).trans (le_max_right _ _)

end IGBlueprint.Lib.N80_3Fin.Cfd
