import IGBlueprint.Lib.N39_2FinMeas
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N26_3FinStop
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Node 39.2: the fork of the plane at a random seed

`pf_tr_law`: the fork from `z` has the law of the moved fork from `z₀`. `ae_tst_plane`: the test reads the fork of the plane.
`near_plane`: if `PointStep` holds, the fork from a uniform seed is within `t` of `y` with probability at most `C t^(3/4)`,
uniformly in `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

theorem hk2 : flowing 2 := ⟨by norm_num, by norm_num⟩

variable {F : WPField (sd 2).r → PlaneRay} {a : Fin 2 → ℝ} {T : ℝ}

theorem r_pos : 0 < (sd 2).r := N21_2.seed_r_pos (good hk2)

/-- The fork from `z` is the moved fork from `z₀` of the moved field. -/
theorem pf_move (z z₀ : ℂ) (g : PlaneField) :
    pf F a T z g = trF (z - z₀) (pf F a T z₀ (nf (sd 2).r (z - z₀) 0 g).rep) := by
  funext i
  change ((F (nf _ z _ g)).prefixTo T).map (translate z) =
    (((F (nf _ z₀ _ (nf _ (z - z₀) 0 g).rep)).prefixTo T).map (translate z₀)).map (translate (z - z₀))
  rw [nf_nf r_pos, map_tr_tr, add_sub_cancel]

theorem ae_moved (z : ℂ) {Q : PlaneField → Prop} (h : ∀ᵐ g ∂plaw (sd 2), Q g) :
    ∀ᵐ g ∂plaw (sd 2), Q (nf (sd 2).r z 0 g).rep := by
  have h1 := law_rep_nf (good hk2) z 0
  rw [← h1] at h
  exact ae_of_ae_map ((N21_2.measurable_rep r_pos).comp (measurable_nf _ _ _)).aemeasurable h

/-- Positive probability does not depend on the seed. -/
theorem pf_pos {G : Set Fork} (z z₀ : ℂ) (h : 0 < plaw (sd 2) {g | pf F a T z₀ g ∈ G}) :
    0 < plaw (sd 2) {g | trF (z₀ - z) (pf F a T z g) ∈ G} := by
  rw [pos_iff_ne_zero] at h ⊢
  intro h0
  refine h ?_
  have h1 : ∀ᵐ g ∂plaw (sd 2), ¬ trF (z₀ - z) (pf F a T z g) ∈ G := by
    rw [ae_iff]; simpa using h0
  have h2 := ae_moved (z₀ - z) h1
  rw [ae_iff] at h2
  simp only [not_not] at h2
  refine measure_mono_null (fun g hg => ?_) h2
  rw [mem_ofPred_eq, pf_move z₀ z g] at hg
  exact hg

variable {ob : ℂ × Patch → Option Fork}

theorem ae_union (hF : PlaneVersion (sd 2) F) (z : ℂ) : ∀ᵐ g ∂plaw (sd 2),
    IsCompact (pf F a T z g).union ∧ ∀ v ∈ (pf F a T z g).union, v = z ∨ ∃ i, ∃ s ≤ T, v = ln F (a i) z g s := by
  filter_upwards [ae_ray hk2 hF (a 0) z, ae_ray hk2 hF (a 1) z] with g h0 h1
  have hc : ∀ e : PlaneRay, Nice e → IsCompact (e.trace T) := fun e he => N26_3Fin.compact_trace he.full.st T
  have e0 := trace_front ((h0.full.can.2 T).1) z
  have e1 := trace_front ((h1.full.can.2 T).1) z
  refine ⟨?_, ?_⟩
  · refine IsCompact.union ?_ ?_
    · change IsCompact ((((ray F (a 0) z g).prefixTo T).map (translate z)).finiteTrace)
      rw [finiteTrace_tr, N26_1Fin.finiteTrace_prefix ((h0.full.can.2 T).1)]
      exact (hc _ h0).image (by fun_prop)
    · change IsCompact ((((ray F (a 1) z g).prefixTo T).map (translate z)).finiteTrace)
      rw [finiteTrace_tr, N26_1Fin.finiteTrace_prefix ((h1.full.can.2 T).1)]
      exact (hc _ h1).image (by fun_prop)
  · rintro v (hv | hv)
    · change v ∈ (((ray F (a 0) z g).prefixTo T).map (translate z)).finiteTrace at hv
      rw [e0] at hv
      rcases hv with rfl | ⟨s, hs, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨0, s, hs, rfl⟩
    · change v ∈ (((ray F (a 1) z g).prefixTo T).map (translate z)).finiteTrace at hv
      rw [e1] at hv
      rcases hv with rfl | ⟨s, hs, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨1, s, hs, rfl⟩

/-- **The test reads the fork of the plane.** -/
theorem ae_tst_plane (h : Reads a T ob) (hF : PlaneVersion (sd 2) F) {W : Window} (hW : (points W)ᶜ.Nonempty) (z : ℂ) :
    ∀ᵐ g ∂plaw (sd 2), tst ob W z g = if (pf F a T z g).union ⊆ points W then some (pf F a T z g) else none := by
  filter_upwards [ae_all_iff.2 fun n => h.plane F hF z (AnnularTrial.buffered W n), ae_union (a := a) (T := T) hF z] with g h1 h2
  exact tst_eq h2.1 hW h1

/-- Near a point: the ray comes near, not only its seed. -/
theorem ae_near (hF : PlaneVersion (sd 2) F) (z y : ℂ) (t : ℝ) : ∀ᵐ g ∂plaw (sd 2),
    (∃ v ∈ (pf F a T z g).union, ‖y - v‖ < t) → ∃ i, ∃ s, ‖ln F (a i) z g s - y‖ < t := by
  filter_upwards [ae_ray hk2 hF (a 0) z, ae_union (a := a) (T := T) hF z] with g h0 h1
  rintro ⟨v, hv, hvt⟩
  rcases h1.2 v hv with rfl | ⟨i, s, -, rfl⟩
  · have h3 : Tendsto (ln F (a 0) v g) atBot (𝓝 v) := by
      have := ((h0.full.can.2 0).1.1).add_const v
      rwa [zero_add] at this
    have h4 : ∀ᶠ s in atBot, ‖ln F (a 0) v g s - y‖ < t := by
      refine (((h3.sub_const y).norm).eventually_lt_const ?_)
      rwa [norm_sub_rev]
    exact ⟨0, h4.exists⟩
  · exact ⟨i, s, by rwa [norm_sub_rev]⟩

/-! ### The integral over the seed -/

/-- The kernel of the one-point bound. -/
def ker34 (v : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖v‖ ^ (-(3 / 4) : ℝ))

theorem ker34_fin : ∫⁻ v in ball (0 : ℂ) 1, ker34 v < ∞ := by
  have h : IntegrableOn (fun v : ℂ => ‖v‖ ^ (-(3 / 4) : ℝ)) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3 / 4) (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; norm_num) (ae_of_all _ fun v => ?_)
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul]
  have h2 := h.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => by positivity)] at h2
  exact h2

theorem ker34_le (z₀ y : ℂ) (ρ : ℝ) :
    ∫⁻ z in ball z₀ ρ, ker34 (y - z) ≤ (∫⁻ v in ball (0 : ℂ) 1, ker34 v) + volume (ball z₀ ρ) := by
  have h1 : ∀ z, ker34 (y - z) ≤ (ball (0 : ℂ) 1).indicator ker34 (y - z) + 1 := fun z => by
    by_cases hz : y - z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]; exact le_self_add
    · refine le_trans ?_ le_add_self
      rw [mem_ball_zero_iff, not_lt] at hz
      exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num))
  have hm : Measurable ker34 := (measurable_norm.pow_const _).ennreal_ofReal
  calc ∫⁻ z in ball z₀ ρ, ker34 (y - z) ≤ ∫⁻ z in ball z₀ ρ, ((ball (0 : ℂ) 1).indicator ker34 (y - z) + 1) :=
        lintegral_mono h1
    _ = (∫⁻ z in ball z₀ ρ, (ball (0 : ℂ) 1).indicator ker34 (y - z)) + volume (ball z₀ ρ) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, one_mul]
    _ ≤ (∫⁻ z, (ball (0 : ℂ) 1).indicator ker34 (y - z)) + volume (ball z₀ ρ) := by
        gcongr; exact Measure.restrict_le_self
    _ = _ := by
        rw [lintegral_sub_left_eq_self (μ := volume) (f := (ball (0 : ℂ) 1).indicator ker34) y,
          lintegral_indicator measurableSet_ball]

/-- The law of the seed. -/
def sig (z₀ : ℂ) (ρ : ℝ) : Measure ℂ := normalize (volume.restrict (ball z₀ ρ))

theorem sig_prob (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsProbabilityMeasure (sig z₀ ρ) := by
  refine ⟨?_⟩
  change ((volume.restrict (ball z₀ ρ)) univ)⁻¹ • (volume.restrict (ball z₀ ρ)) univ = 1
  rw [Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne

theorem sig_mem (z₀ : ℂ) (ρ : ℝ) : ∀ᵐ z ∂sig z₀ ρ, z ∈ ball z₀ ρ :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

theorem sig_ne (z₀ y : ℂ) (ρ : ℝ) : ∀ᵐ z ∂sig z₀ ρ, y ≠ z := by
  refine Measure.ae_smul_measure (ae_restrict_of_ae ?_) _
  have h : ∀ᵐ z : ℂ, z ≠ y := by rw [ae_iff]; simp
  exact h.mono fun z hz h => hz h.symm

/-- **The one-point bound for the fork at a random seed.** -/
theorem near_plane (hP : PointStep) (hF : PlaneVersion (sd 2) F) (a : Fin 2 → ℝ) (T : ℝ) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℂ) (t : ℝ), 0 < t →
      ∫⁻ z, plaw (sd 2) {g | ∃ v ∈ (pf F a T z g).union, ‖y - v‖ < t} ∂sig z₀ ρ ≤ ENNReal.ofReal (C * t ^ (3 / 4 : ℝ)) := by
  choose C hC0 hC using hP F hF
  set M : ℝ≥0∞ := (volume (ball z₀ ρ))⁻¹ * ((∫⁻ v in ball (0 : ℂ) 1, ker34 v) + volume (ball z₀ ρ)) with hM
  have hMf : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (measure_ball_pos _ _ hρ).ne')
    (ENNReal.add_ne_top.2 ⟨ker34_fin.ne, measure_ball_lt_top.ne⟩)
  have hC1 : 0 < C (a 0) + C (a 1) := add_pos (hC0 _) (hC0 _)
  refine ⟨(C (a 0) + C (a 1)) * (M.toReal + 1), mul_pos hC1 (by positivity), fun y t ht => ?_⟩
  have h1 : ∀ᵐ z ∂sig z₀ ρ, plaw (sd 2) {g | ∃ v ∈ (pf F a T z g).union, ‖y - v‖ < t} ≤
      ENNReal.ofReal ((C (a 0) + C (a 1)) * t ^ (3 / 4 : ℝ)) * ker34 (y - z) := by
    filter_upwards [sig_ne z₀ y ρ] with z hz
    have hn : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have h2 : plaw (sd 2) {g | ∃ v ∈ (pf F a T z g).union, ‖y - v‖ < t} ≤
        plaw (sd 2) (⋃ i : Fin 2, {g | ∃ s, ‖ln F (a i) z g s - y‖ < t}) := by
      refine measure_mono_ae ?_
      filter_upwards [ae_near (a := a) (T := T) hF z y t] with g hg h
      exact mem_iUnion.2 (hg h)
    refine h2.trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype, Fin.sum_univ_two]
    refine (add_le_add (hC _ z y t hz ht) (hC _ z y t hz ht)).trans ?_
    rw [← ENNReal.ofReal_add (by have := hC0 (a 0); positivity) (by have := hC0 (a 1); positivity), ker34,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.div_rpow ht.le hn.le, Real.rpow_neg hn.le]
    ring
  refine (lintegral_mono_ae h1).trans ?_
  have hm : Measurable fun z => ker34 (y - z) :=
    ((measurable_norm.pow_const _).ennreal_ofReal).comp (measurable_const.sub measurable_id)
  rw [lintegral_const_mul _ hm]
  have h3 : ∫⁻ z, ker34 (y - z) ∂sig z₀ ρ ≤ M := by
    change ∫⁻ z, ker34 (y - z) ∂((volume.restrict (ball z₀ ρ)) univ)⁻¹ • volume.restrict (ball z₀ ρ) ≤ M
    rw [lintegral_smul_measure, Measure.restrict_apply_univ, smul_eq_mul]
    exact mul_le_mul_right (ker34_le z₀ y ρ) _
  calc _ ≤ ENNReal.ofReal ((C (a 0) + C (a 1)) * t ^ (3 / 4 : ℝ)) * ENNReal.ofReal (M.toReal + 1) := by
        gcongr
        refine h3.trans ?_
        rw [← ENNReal.ofReal_toReal hMf, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end IGBlueprint.Lib.N39_2Fin
