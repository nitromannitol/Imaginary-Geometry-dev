import IGBlueprint.Lib.N34_5FinPinDefs
import IGBlueprint.Lib.N25_1FinIso
import IGBlueprint.Lib.RadSewB

/-!
# Node 34.5, step `PinStep`: short radial transitions

`flowPiece`: for a short time and a driver which stays near `w₀`, the inverse radial map is close to the identity off the point
`cis w₀`, also in the sense of Lipschitz functions, and maps the circle to the circle there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib

variable {W : Angle}

/-- The difference of the radial field at two points off the driving point. -/
theorem field_sub {c a b : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (ha : ρ ≤ ‖1 - a * c‖) (hb : ρ ≤ ‖1 - b * c‖) :
    ‖a * radQ (a * c) - b * radQ (b * c)‖ ≤ (1 + 2 / (ρ * ρ)) * ‖a - b‖ := by
  have hp0 : (1 : ℂ) - a * c ≠ 0 := fun h => by rw [h, norm_zero] at ha; linarith
  have hq0 : (1 : ℂ) - b * c ≠ 0 := fun h => by rw [h, norm_zero] at hb; linarith
  have key : a * radQ (a * c) - b * radQ (b * c) = (a - b) * (2 / ((1 - a * c) * (1 - b * c)) - 1) := by
    unfold radQ
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hp0 hq0, div_sub_one (mul_ne_zero hp0 hq0), mul_div_assoc']
    congr 1
    ring
  rw [key, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖2 / ((1 - a * c) * (1 - b * c)) - 1‖ ≤ ‖2 / ((1 - a * c) * (1 - b * c))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 / (‖1 - a * c‖ * ‖1 - b * c‖) + 1 := by simp
    _ ≤ 2 / (ρ * ρ) + 1 := by
        have := div_le_div_of_nonneg_left (zero_le_two (α := ℝ)) (mul_pos hρ hρ) (mul_le_mul ha hb hρ.le (norm_nonneg _))
        linarith
    _ = 1 + 2 / (ρ * ρ) := by ring

theorem one_sub_cis (a : ℂ) (x : ℝ) : ‖1 - a * cis (-x)‖ = ‖a - cis x‖ := by
  have h : (1 : ℂ) - a * cis (-x) = -(a - cis x) * cis (-x) := by
    have := N29_1.cis_neg_mul_cis x
    linear_combination (-1 : ℂ) * this
  rw [h, norm_mul, norm_neg, norm_cis, mul_one]

/-- A solution which ends off the driving point stays off it. -/
theorem stay {T : ℝ} {y : ℝ → ℂ} (hy : SolOn W 0 T y) {w₀ ε : ℝ} (hε : 0 < ε)
    (hW : ∀ r ∈ Icc 0 T, |W r.toNNReal - w₀| ≤ ε / 4) (hTε : 8 / ε * T < ε / 4) (hend : ε ≤ ‖y T - cis w₀‖) :
    ∀ r ∈ Icc 0 T, ε / 2 ≤ ‖y r - cis w₀‖ ∧ ‖y r - y T‖ ≤ 8 / ε * T := by
  have hc : ContinuousOn y (Icc 0 T) := fun r hr => (hy r hr).2.continuousWithinAt
  -- the estimate as long as the solution stays off the point
  have hest : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc r T, ε / 2 ≤ ‖y s - cis w₀‖) → ‖y r - y T‖ ≤ 8 / ε * T := by
    intro r hr hs
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := y) (a := r) (b := T)
      (f' := fun s => radField W s (y s)) (C := 8 / ε)
      (fun s hs' => (hy s ⟨hr.1.trans hs'.1, hs'.2⟩).2.mono (Icc_subset_Icc_left hr.1))
      (fun s hs' => by
        have hs1 : s ∈ Icc 0 T := ⟨hr.1.trans hs'.1, hs'.2.le⟩
        have h2 := N29_1.norm_radField_le W s (κ := ε / 4) (N29_1.norm_lt_one_of_mem_D (hy s hs1).1) (by linarith) (by
          have h3 := hs s ⟨hs'.1, hs'.2.le⟩
          have h4 := (N25_1Fin.norm_cis_sub_le (W s.toNNReal) w₀).trans (hW s hs1)
          have h5 : ‖y s - cis w₀‖ ≤ ‖cis (W s.toNNReal) - y s‖ + ‖cis (W s.toNNReal) - cis w₀‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub (y s) (cis (W s.toNNReal)) (cis w₀)
            rwa [norm_sub_rev (y s) (cis (W s.toNNReal))] at this
          linarith)
        refine h2.trans (le_of_eq ?_)
        field_simp; norm_num) T ⟨hr.2, le_rfl⟩
    rw [norm_sub_rev]
    refine h1.trans ?_
    have : 0 < 8 / ε := by positivity
    nlinarith [hr.1]
  have hall : ∀ r ∈ Icc 0 T, ε / 2 ≤ ‖y r - cis w₀‖ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hlt⟩ := hcon
    have hf : ContinuousOn (fun s => ‖y s - cis w₀‖) (Icc r T) := (hc.mono (Icc_subset_Icc_left hr.1)).sub continuousOn_const |>.norm
    -- the last time at which the distance is `ε / 2`
    set A := {s ∈ Icc r T | ‖y s - cis w₀‖ ≤ ε / 2} with hA
    have hAc : IsCompact A := by
      have h1 : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact isCompact_Icc.of_isClosed_subset h1 fun s hs => hs.1
    obtain ⟨m, hm⟩ := hAc.exists_isGreatest ⟨r, ⟨le_rfl, hr.2⟩, hlt.le⟩
    have hm0 : m ∈ Icc 0 T := ⟨hr.1.trans hm.1.1.1, hm.1.1.2⟩
    have hafter : ∀ s ∈ Icc m T, ε / 2 ≤ ‖y s - cis w₀‖ := by
      intro s hs
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]
        by_contra h1
        push Not at h1
        obtain ⟨s', hs', he⟩ := intermediate_value_Icc (hm.1.1.2) (hf.mono (Icc_subset_Icc_left hm.1.1.1))
          (show ε / 2 ∈ Icc _ _ from ⟨h1.le, by linarith⟩)
        have h2 := hm.2 ⟨⟨hm.1.1.1.trans hs'.1, hs'.2⟩, le_of_eq he⟩
        have h3 : s' = m := le_antisymm h2 hs'.1
        rw [h3] at he
        exact h1.ne he
      · by_contra h1
        push Not at h1
        exact absurd (hm.2 ⟨⟨hm.1.1.1.trans hs.1, hs.2⟩, h1.le⟩) (not_le.2 h)
    have h1 := hest m hm0 hafter
    have h2 : ‖y T - cis w₀‖ ≤ ‖y T - y m‖ + ‖y m - cis w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev] at h2
    rw [norm_sub_rev (cis w₀), norm_sub_rev (y T) (y m)] at h2
    linarith [hm.1.2]
  exact fun r hr => ⟨hall r hr, hest r hr fun s hs => hall s ⟨hr.1.trans hs.1, hs.2⟩⟩

/-- A function whose derivative is bounded by itself, on a short interval. -/
theorem back {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ φ' : ℝ → E} {C T : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt φ (φ' r) (Icc 0 T) r) (hb : ∀ r ∈ Icc 0 T, ‖φ' r‖ ≤ C * ‖φ r‖) (h : C * T ≤ 1 / 2) :
    ‖φ 0 - φ T‖ ≤ 2 * (C * T) * ‖φ T‖ := by
  have hc : ContinuousOn φ (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT⟩ hc.norm
  have hest : ∀ r ∈ Icc 0 T, ‖φ r - φ T‖ ≤ C * T * ‖φ m‖ := by
    intro r hr
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := r) (b := T) (f' := φ') (C := C * ‖φ m‖)
      (fun s hs => (hd s ⟨hr.1.trans hs.1, hs.2⟩).mono (Icc_subset_Icc_left hr.1))
      (fun s hs => (hb s ⟨hr.1.trans hs.1, hs.2.le⟩).trans
        (mul_le_mul_of_nonneg_left (hmax ⟨hr.1.trans hs.1, hs.2.le⟩) hC)) T ⟨hr.2, le_rfl⟩
    rw [norm_sub_rev]
    refine h1.trans ?_
    have : 0 ≤ C * ‖φ m‖ := by positivity
    nlinarith [hr.1]
  have h1 := hest m hm
  have h2 : ‖φ m‖ ≤ ‖φ m - φ T‖ + ‖φ T‖ := by simpa using norm_add_le (φ m - φ T) (φ T)
  have h3 : ‖φ m‖ ≤ 2 * ‖φ T‖ := by nlinarith [norm_nonneg (φ m)]
  refine (hest 0 ⟨le_rfl, hT⟩).trans ?_
  have : 0 ≤ C * T := by positivity
  nlinarith

/-- The three estimates in the open disk. -/
theorem inner_est {ε : ℝ} (hε : 0 < ε) {w₀ : ℝ} {T : ℝ≥0} (hWc : Continuous W) (hW : ∀ r ≤ T, |W r - w₀| ≤ ε / 4)
    (hT1 : 8 / ε * T < ε / 4) (hT2 : (1 + 32 / (ε * ε)) * T ≤ 1 / 2) :
    (∀ z ∈ D, ε ≤ ‖z - cis w₀‖ → ‖radialInv W T z - z‖ ≤ 8 / ε * T) ∧
    (∀ z ∈ D, ∀ z' ∈ D, ε ≤ ‖z - cis w₀‖ → ε ≤ ‖z' - cis w₀‖ →
      ‖(radialInv W T z - radialInv W T z') - (z - z')‖ ≤ 2 * ((1 + 32 / (ε * ε)) * T) * ‖z - z'‖) ∧
    ∀ z ∈ D, ε ≤ ‖z - cis w₀‖ → 1 - ‖radialInv W T z‖ ^ 2 ≤ 2 * (1 - ‖z‖ ^ 2) := by
  have hc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (hWc.comp continuous_real_toNNReal).continuousOn
  have hW' : ∀ r ∈ Icc 0 (T : ℝ), |W r.toNNReal - w₀| ≤ ε / 4 := fun r hr =>
    hW _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hsol : ∀ z ∈ D, ε ≤ ‖z - cis w₀‖ → ∃ y, y T = z ∧ SolOn W 0 T y ∧ radialInv W T z = y 0 ∧
      (∀ r ∈ Icc 0 (T : ℝ), ε / 4 ≤ ‖1 - y r * cis (-W r.toNNReal)‖) ∧ ‖y 0 - z‖ ≤ 8 / ε * T := by
    intro z hz hd
    obtain ⟨y, hyT, hy⟩ := backward_exists hc hz
    have h1 := stay hy hε hW' hT1 (by rw [hyT]; exact hd)
    refine ⟨y, hyT, hy, radialInv_eq_of_solOn hc hz hy hyT, fun r hr => ?_, ?_⟩
    · rw [one_sub_cis]
      have h2 := (h1 r hr).1
      have h3 := (N25_1Fin.norm_cis_sub_le (W r.toNNReal) w₀).trans (hW' r hr)
      have h4 := norm_sub_le_norm_sub_add_norm_sub (y r) (cis (W r.toNNReal)) (cis w₀)
      linarith
    · have := (h1 0 ⟨le_rfl, hT0⟩).2
      rwa [hyT] at this
  refine ⟨fun z hz hd => ?_, fun z hz z' hz' hd hd' => ?_, fun z hz hd => ?_⟩
  · obtain ⟨y, -, -, h1, -, h2⟩ := hsol z hz hd
    rw [h1]; exact h2
  · obtain ⟨y, h1, h2, h3, h4, -⟩ := hsol z hz hd
    obtain ⟨y', h1', h2', h3', h4', -⟩ := hsol z' hz' hd'
    have h5 := back (φ := fun r => y r - y' r) (φ' := fun r => radField W r (y r) - radField W r (y' r))
      (C := 1 + 32 / (ε * ε)) hT0 (by positivity) (fun r hr => (h2 r hr).2.sub (h2' r hr).2) (fun r hr => by
        have := field_sub (by linarith) (h4 r hr) (h4' r hr)
        refine this.trans (le_of_eq ?_)
        congr 2
        field_simp; norm_num) hT2
    simp only [h1, h1'] at h5
    rw [h3, h3']; exact h5
  · obtain ⟨y, h1, h2, h3, h4, -⟩ := hsol z hz hd
    have h6 : ∀ r ∈ Icc 0 (T : ℝ), ‖y r‖ < 1 := fun r hr => N29_1.norm_lt_one_of_mem_D (h2 r hr).1
    have h5 := back (φ := fun r => 1 - ‖y r‖ ^ 2) (φ' := fun r => -(2 * inner ℝ (y r) (radField W r (y r))))
      (C := 1 + 32 / (ε * ε)) hT0 (by positivity) (fun r hr =>
        (h2 r hr).2.norm_sq.const_sub 1) (fun r hr => by
        have h7 := h6 r hr
        have h8 : inner ℝ (y r) (radField W r (y r)) =
            ‖y r‖ ^ 2 * ((1 - ‖y r‖ ^ 2) / ‖1 - y r * cis (-W r.toNNReal)‖ ^ 2) := by
          rw [Complex.inner]
          unfold radField
          rw [mul_right_comm, Complex.mul_conj, Complex.re_ofReal_mul, N29_1.radQ_re, norm_mul, norm_cis, mul_one,
            Complex.normSq_eq_norm_sq]
        have h9 : 0 ≤ 1 - ‖y r‖ ^ 2 := by nlinarith [norm_nonneg (y r)]
        have h10 : (1 - ‖y r‖ ^ 2) / ‖1 - y r * cis (-W r.toNNReal)‖ ^ 2 ≤ (1 - ‖y r‖ ^ 2) / (ε / 4) ^ 2 :=
          div_le_div_of_nonneg_left h9 (by positivity) (pow_le_pow_left₀ (by positivity) (h4 r hr) 2)
        have h11 : 0 ≤ (1 - ‖y r‖ ^ 2) / ‖1 - y r * cis (-W r.toNNReal)‖ ^ 2 := by positivity
        rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h9, h8, abs_of_nonneg (by positivity)]
        have h12 : ‖y r‖ ^ 2 * ((1 - ‖y r‖ ^ 2) / ‖1 - y r * cis (-W r.toNNReal)‖ ^ 2) ≤
            1 * ((1 - ‖y r‖ ^ 2) / (ε / 4) ^ 2) :=
          mul_le_mul (by nlinarith [norm_nonneg (y r)]) h10 h11 zero_le_one
        have h13 : 2 * (1 * ((1 - ‖y r‖ ^ 2) / (ε / 4) ^ 2)) = 32 / (ε * ε) * (1 - ‖y r‖ ^ 2) := by
          field_simp; ring
        nlinarith) hT2
    simp only [h1] at h5
    rw [h3]
    have h7 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, N29_1.norm_lt_one_of_mem_D hz]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h7] at h5
    have h8 := (abs_le.1 h5).2
    nlinarith

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem cl_D {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by
  rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball 0 one_ne_zero, mem_closedBall_zero_iff]

/-- A map with a Lipschitz bound near a boundary point has a limit there. -/
theorem exists_lim {g : ℂ → ℂ} {S : Set ℂ} {K : ℝ} (hg : ∀ z ∈ S, ∀ z' ∈ S, ‖g z - g z'‖ ≤ K * ‖z - z'‖) {z : ℂ}
    (hz : z ∈ closure S) : ∃ y, Tendsto g (𝓝[S] z) (𝓝 y) := by
  have hne : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h1 : UniformContinuousOn g S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun a ha b hb => ?_).uniformContinuousOn
    rw [dist_eq_norm, dist_eq_norm]
    exact (hg a ha b hb).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))
  have h2 : Cauchy (map g (𝓝[S] z)) := (cauchy_nhds.mono' hne inf_le_left).map_of_le h1 inf_le_right
  exact CompleteSpace.complete h2

/-- **Short radial transitions.** -/
theorem flowPiece : FlowPiece := by
  intro w₀ ε η hε hη
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ : ∃ δ > 0, δ ≤ ε / 4 ∧ 8 / ε * δ < ε / 4 ∧ (1 + 32 / (ε * ε)) * δ ≤ min (1 / 2) (η / 2) ∧
      8 / ε * δ ≤ η := by
    have hA : (0 : ℝ) < 8 / ε := by positivity
    have hB : (0 : ℝ) < 1 + 32 / (ε * ε) := by positivity
    refine ⟨min (min (ε / 4) (ε / 8 / (8 / ε))) (min (min (1 / 2) (η / 2) / (1 + 32 / (ε * ε))) (η / (8 / ε))),
      by positivity, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ((min_le_left (min (ε / 4) (ε / 8 / (8 / ε)))
        (min (min (1 / 2) (η / 2) / (1 + 32 / (ε * ε))) (η / (8 / ε)))).trans (min_le_right _ _)) hA.le
      rw [mul_div_cancel₀ _ hA.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_left ((min_le_right (min (ε / 4) (ε / 8 / (8 / ε)))
        (min (min (1 / 2) (η / 2) / (1 + 32 / (ε * ε))) (η / (8 / ε)))).trans (min_le_left _ _)) hB.le
      rwa [mul_div_cancel₀ _ hB.ne'] at this
    · have := mul_le_mul_of_nonneg_left ((min_le_right (min (ε / 4) (ε / 8 / (8 / ε)))
        (min (min (1 / 2) (η / 2) / (1 + 32 / (ε * ε))) (η / (8 / ε)))).trans (min_le_right _ _)) hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at this
  refine ⟨δ, hδ, fun W T hWc hT hW => ?_⟩
  have hA : (0 : ℝ) < 8 / ε := by positivity
  have hB : (0 : ℝ) < 1 + 32 / (ε * ε) := by positivity
  have t1 : 8 / ε * T ≤ 8 / ε * δ := mul_le_mul_of_nonneg_left hT hA.le
  have t2 : (1 + 32 / (ε * ε)) * T ≤ (1 + 32 / (ε * ε)) * δ := mul_le_mul_of_nonneg_left hT hB.le
  obtain ⟨e1, e2, e3⟩ := inner_est hε hWc (fun r hr => (hW r hr).trans h1) (t1.trans_lt h2)
    (t2.trans (h3.trans (min_le_left _ _)))
  have hc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (hWc.comp continuous_real_toNNReal).continuousOn
  have hη2 : 2 * ((1 + 32 / (ε * ε)) * T) ≤ η := by linarith [t2.trans (h3.trans (min_le_right _ _))]
  set g := radialInv W T with hg
  set O : Set ℂ := {z | ε < ‖z - cis w₀‖} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  -- the limits from the open disk
  have hnh : ∀ z ∈ O, 𝓝[D ∩ O] z = 𝓝[D] z := fun z hz => nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hz))
  have hcl : ∀ z ∈ O, ‖z‖ ≤ 1 → (𝓝[D] z).NeBot := fun z _ h => mem_closure_iff_nhdsWithin_neBot.1 (cl_D.2 h)
  have hL : ∀ z ∈ D ∩ O, ∀ z' ∈ D ∩ O, ‖g z - g z'‖ ≤ (1 + η) * ‖z - z'‖ := by
    rintro z ⟨hz, hd⟩ z' ⟨hz', hd'⟩
    have h5 := e2 z hz z' hz' (le_of_lt hd) (le_of_lt hd')
    have h6 : ‖g z - g z'‖ ≤ ‖(g z - g z') - (z - z')‖ + ‖z - z'‖ := by
      simpa using norm_add_le ((g z - g z') - (z - z')) (z - z')
    nlinarith [mul_le_mul_of_nonneg_right hη2 (norm_nonneg (z - z'))]
  have hlim : ∀ z ∈ O, ‖z‖ ≤ 1 → Tendsto g (𝓝[D] z) (𝓝 (g z)) := by
    intro z hz hz1
    have hne := hcl z hz hz1
    obtain ⟨y, hy⟩ := exists_lim (g := g) hL (z := z) (by
      rw [mem_closure_iff_nhdsWithin_neBot, hnh z hz]; exact hne)
    rw [hnh z hz] at hy
    by_cases hzD : z ∈ D
    · have h5 : Tendsto g (pure z) (𝓝 y) := hy.mono_left (pure_le_nhdsWithin hzD)
      rwa [tendsto_nhds_unique (tendsto_pure_nhds g z) h5]
    · rwa [hg, RadSew.radialInv_eq_limit hWc (cl_D.2 hz1) hzD hy]
  have hev : ∀ z ∈ O, ∀ᶠ y in 𝓝[D] z, y ∈ D ∧ ε ≤ ‖y - cis w₀‖ := fun z hz => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hz)] with y h5 h6
    exact ⟨h5, le_of_lt h6⟩
  have hid : ∀ z : ℂ, Tendsto (fun y : ℂ => y) (𝓝[D] z) (𝓝 z) := fun z => tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨radialInv_zero hc, fun z hz => ?_, fun z hz hd => ?_, fun z z' hz hz' hd hd' => ?_, fun z hz hd => ?_⟩
  · exact RadSew.radialInv_mem_D hWc hz
  · have := hcl z hd hz
    refine le_of_tendsto ((hlim z hd hz).sub (hid z)).norm ?_
    filter_upwards [hev z hd] with y hy
    exact (e1 y hy.1 hy.2).trans (t1.trans h4)
  · have := hcl z hd hz
    have := hcl z' hd' hz'
    have l1 := (hlim z hd hz).comp (tendsto_fst (f := 𝓝[D] z) (g := 𝓝[D] z'))
    have l2 := (hlim z' hd' hz').comp (tendsto_snd (f := 𝓝[D] z) (g := 𝓝[D] z'))
    have m1 := (hid z).comp (tendsto_fst (f := 𝓝[D] z) (g := 𝓝[D] z'))
    have m2 := (hid z').comp (tendsto_snd (f := 𝓝[D] z) (g := 𝓝[D] z'))
    refine le_of_tendsto_of_tendsto ((l1.sub l2).sub (m1.sub m2)).norm ((m1.sub m2).norm.const_mul η) ?_
    filter_upwards [(hev z hd).prod_inl (𝓝[D] z'), (hev z' hd').prod_inr (𝓝[D] z)] with p h5 h6
    exact (e2 _ h5.1 _ h6.1 h5.2 h6.2).trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))
  · have := hcl z hd hz.le
    have h5 : ‖g z‖ ≤ 1 := by
      refine le_of_tendsto (hlim z hd hz.le).norm ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (mem_D.1 (RadSew.radialInv_mem_D hWc hy)).le
    have h6 : 1 - ‖g z‖ ^ 2 ≤ 2 * (1 - ‖z‖ ^ 2) := by
      refine le_of_tendsto_of_tendsto (((hlim z hd hz.le).norm.pow 2).const_sub 1)
        ((((hid z).norm.pow 2).const_sub 1).const_mul 2) ?_
      filter_upwards [hev z hd] with y hy using e3 y hy.1 hy.2
    rw [hz] at h6
    nlinarith [norm_nonneg (g z)]

end IGBlueprint.Lib.N34_5Fin.Pin
