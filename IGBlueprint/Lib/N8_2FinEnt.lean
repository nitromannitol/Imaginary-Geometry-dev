import IGBlueprint.Lib.N8_2FinNear
import IGBlueprint.S08Data

/-!
# Node 8.2: entrance from two nearly merged marks

`phi_ray_tendsto`: the mean of a Lipschitz functional of the driver from the state `ρ j • y`, `y`
interior, tends to its mean from two adjacent seeds as `ρ j → 0`. The first clause of node 8.1
(as a hypothesis) compares `ρ j • y` with a typical state. `phi_axis_tendsto`: the same from the
states `(e j, 0)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

variable {K α β : ℝ} {y : ℝ × ℝ} {F G : Pth → ℝ} {S S' : ℝ≥0} {C L C' L' : ℝ}

/-- The first clause of node 8.1 at the parameter `K`. -/
def StageJoin (K : ℝ) : Prop :=
  ∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits K w v →
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages K w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => Align (ε n) p.1 p.2)

theorem position_U (s : Side) (i : ℕ) : position (U α β y) s i =
    if i = 0 then (match s with | .left => -y.1 | .right => y.2) else 0 := by
  rcases i with _ | i <;> cases s <;> simp [position, U, Word.atSide, Side.select]

theorem moving_U (hα : -2 < α) (hβ : -2 < β) (h1 : 0 < y.1) (h2 : 0 < y.2) {z : ℕ → ℝ × ℝ}
    (hz1 : ∀ n, 0 < (z n).1) (hz2 : ∀ n, 0 < (z n).2) (hz : Tendsto z atTop (𝓝 y)) :
    Moving (U α β y) (fun n => U α β (z n)) ∧ AllowedSplits K (U α β y) (fun n => U α β (z n)) := by
  refine ⟨⟨N5_2.ready_of_legal (legal_U hα hβ h1.le h2.le),
    fun n => N5_2.ready_of_legal (legal_U hα hβ (hz1 n).le (hz2 n).le), ?_, ?_, ?_⟩, ?_⟩
  · intro n s; cases s <;> simp [U, Word.atSide, Side.select]
  · intro n s i
    rw [position_U, position_U]
    split_ifs
    · cases s
      · simp [h1.ne', (hz1 n).ne']
      · simp [h2.ne', (hz2 n).ne']
    · simp
  · intro s i
    simp only [position_U]
    split_ifs
    · cases s
      · exact ((continuous_fst.tendsto y).comp hz).neg
      · exact (continuous_snd.tendsto y).comp hz
    · exact tendsto_const_nhds
  · rintro x ⟨hx, s, i, j, hi, hj, n, hn⟩
    exfalso
    rw [position_U] at hi hj
    have hi0 : i = 0 := by
      by_contra h; rw [if_neg h] at hi; exact hx hi.symm
    have hj0 : j = 0 := by
      by_contra h; rw [if_neg h] at hj; exact hx hj.symm
    rw [hi0, hj0] at hn
    exact hn rfl

theorem imap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {g : X → Y}
    (hg : Measurable g) {f : Y → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂μ.map g = ∫ x, f (g x) ∂μ :=
  integral_map hg.aemeasurable hf.aestronglyMeasurable

theorem phi_scaled (hK : 0 < K) (hF : Measurable F) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {ρ : ℝ}
    (hρ : 0 < ρ) : phi K α β F (ρ * y.1, ρ * y.2) =
      ∫ a, F (N61_1.sdil (tf ρ) a).W ∂stageLaw K (U α β y) := by
  rw [phi_eq F hF, ← map_sdil_tf (α := α) (β := β) hK h1 h2 hρ]
  exact imap (N61_1.measurable_sdil (tf_ne hρ)) (f := fun a => F a.W) (hF.comp measurable_drvOf)

theorem continuous_sdil_W {ρ : ℝ} {a : Stage} (h : Continuous a.W) :
    Continuous (N61_1.sdil (tf ρ) a).W :=
  continuous_const.mul (h.comp (continuous_const.mul continuous_id))

/-- Means of small functionals from the origin are small. -/
theorem phi_small (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ≥0, 0 < h ∧ h ≤ 1 ∧ phi K α β (oA T h) (0, 0) < η ∧ phi K α β (oB T h) (0, 0) < η := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  haveI := isProb_stage hK.1 hl.1
  set h : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1) with hh
  have hh0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh0' : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hh0)
  have hA : Tendsto (fun n => phi K α β (oA T (h n)) (0, 0)) atTop (𝓝 0) := by
    simp only [phi_eq _ measurable_oA]
    have := tendsto_integral_of_dominated_convergence (μ := stageLaw K (U α β (0, 0)))
      (F := fun n a => oA T (h n) a.W) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_oA.comp measurable_drvOf).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg oA_nonneg]; exact oA_le_one)
      (by filter_upwards [ae_cont hK hl] with a ha using oA_tendsto ha.1 hh0')
    simpa using this
  have hB : Tendsto (fun n => phi K α β (oB T (h n)) (0, 0)) atTop (𝓝 0) := by
    simp only [phi_eq _ measurable_oB]
    have := tendsto_integral_of_dominated_convergence (μ := stageLaw K (U α β (0, 0)))
      (F := fun n a => oB T (h n) a.W) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_oB.comp measurable_drvOf).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg oB_nonneg]; exact oB_le_one)
      (by filter_upwards [ae_cont hK hl] with a ha using oB_tendsto ha.1 hh0)
    simpa using this
  obtain ⟨n, hn1, hn2⟩ := ((hA.eventually (gt_mem_nhds hη)).and
    (hB.eventually (gt_mem_nhds hη))).exists
  refine ⟨h n, by simp only [hh]; positivity, ?_, hn1, hn2⟩
  simp only [hh]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left zero_le) zero_le

/-- Comparison of the means from `ρ y` and `ρ z` through a joining of the stages. -/
theorem compare_join (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : LipF F S C L)
    (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) {ρ : ℝ} (hρ : 0 < ρ)
    {J : Measure (Stage × Stage)}
    (hJ : Coupling J (stageLaw K (U α β y)) (stageLaw K (U α β z))) {ε : ℝ} {h : ℝ≥0}
    (hε2 : ε ≤ 1 / 2) (he1 : 2 * ε ≤ h) (he2 : 3 * ε * S ≤ h) (hh : h ≤ 1) :
    |phi K α β F (ρ * y.1, ρ * y.2) - phi K α β F (ρ * z.1, ρ * z.2)| ≤
      2 * C * J.real {p | ¬ Align ε p.1 p.2} +
      L * (phi K α β (oA (3 * S) h) (ρ * z.1, ρ * z.2) +
        phi K α β (oB (3 * S) h) (ρ * z.1, ρ * z.2)) := by
  have hl := legal_U (y := y) hα hβ h1 h2
  have hlz := legal_U (y := z) hα hβ hz1 hz2
  haveI := isProb_stage hK.1 hl.1
  haveI := isProb_stage hK.1 hlz.1
  haveI : IsProbabilityMeasure J := by
    have : IsProbabilityMeasure (J.map Prod.fst) := by rw [hJ.1]; infer_instance
    exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  have hsm := N61_1.measurable_sdil (tf_ne hρ)
  have hWm : Measurable fun a : Stage => (N61_1.sdil (tf ρ) a).W := measurable_drvOf.comp hsm
  have tr1 : ∀ {H : Pth → ℝ}, Measurable H → phi K α β H (ρ * y.1, ρ * y.2) =
      ∫ p, H (N61_1.sdil (tf ρ) p.1).W ∂J := fun {H} hH => by
    rw [phi_scaled hK.1 hH h1 h2 hρ, ← hJ.1]
    exact imap measurable_fst (f := fun a => H (N61_1.sdil (tf ρ) a).W) (hH.comp hWm)
  have tr2 : ∀ {H : Pth → ℝ}, Measurable H → phi K α β H (ρ * z.1, ρ * z.2) =
      ∫ p, H (N61_1.sdil (tf ρ) p.2).W ∂J := fun {H} hH => by
    rw [phi_scaled hK.1 hH hz1 hz2 hρ, ← hJ.2]
    exact imap measurable_snd (f := fun a => H (N61_1.sdil (tf ρ) a).W) (hH.comp hWm)
  have hC := hF.C_nonneg
  set N := toMeasurable J {p | ¬ Align ε p.1 p.2} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNr : J.real N = J.real {p | ¬ Align ε p.1 p.2} := by
    simp only [Measure.real, hN, measure_toMeasurable]
  have hi : ∀ {H : Pth → ℝ} {c : ℝ} {g : Stage × Stage → Stage}, Measurable H → (∀ x, |H x| ≤ c) →
      Measurable g → Integrable (fun p => H (N61_1.sdil (tf ρ) (g p)).W) J :=
    fun hH hc hg => Integrable.of_bound (hH.comp (hWm.comp hg)).aestronglyMeasurable _
      (ae_of_all _ fun p => hc _)
  have hA1 : ∀ x, |oA (3 * S) h x| ≤ 1 := fun x => by
    rw [abs_of_nonneg oA_nonneg]; exact oA_le_one
  have hB1 : ∀ x, |oB (3 * S) h x| ≤ 1 := fun x => by
    rw [abs_of_nonneg oB_nonneg]; exact oB_le_one
  have hiA := hi (g := Prod.snd) (H := oA (3 * S) h) measurable_oA hA1 measurable_snd
  have hiB := hi (g := Prod.snd) (H := oB (3 * S) h) measurable_oB hB1 measurable_snd
  rw [tr1 hF.meas, tr2 hF.meas, tr2 measurable_oA, tr2 measurable_oB,
    ← integral_sub (hi hF.meas hF.bdd measurable_fst) (hi hF.meas hF.bdd measurable_snd)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hNi : Integrable (N.indicator fun _ => 2 * C) J := (integrable_const _).indicator hNm
  have hrhs : ∫ p, (N.indicator (fun _ => 2 * C) p + L * (oA (3 * S) h (N61_1.sdil (tf ρ) p.2).W +
      oB (3 * S) h (N61_1.sdil (tf ρ) p.2).W)) ∂J =
      2 * C * J.real {p | ¬ Align ε p.1 p.2} +
      L * (∫ p, oA (3 * S) h (N61_1.sdil (tf ρ) p.2).W ∂J +
        ∫ p, oB (3 * S) h (N61_1.sdil (tf ρ) p.2).W ∂J) := by
    have e1 := integral_add hNi ((hiA.add hiB).const_mul L)
    have e2 := integral_add hiA hiB
    simp only [Pi.add_apply] at e1
    rw [e1, integral_const_mul, e2, integral_indicator hNm, setIntegral_const, smul_eq_mul, hNr,
      mul_comm (J.real _)]
  rw [← hrhs]
  have ha1 : ∀ᵐ p ∂J, Continuous p.1.W ∧ p.1.life = ⊤ := by
    have h : ∀ᵐ a ∂(J.map Prod.fst), Continuous a.W ∧ a.life = ⊤ := by
      rw [hJ.1]
      filter_upwards [ae_cW hK hl] with a ha using ⟨ha.2.1.1, ha.1⟩
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have ha2 : ∀ᵐ p ∂J, Continuous p.2.W := by
    have h : ∀ᵐ a ∂(J.map Prod.snd), Continuous a.W := by
      rw [hJ.2]
      filter_upwards [ae_cW hK hlz] with a ha using ha.2.1.1
    exact ae_of_ae_map measurable_snd.aemeasurable h
  refine integral_mono_ae ((hi hF.meas hF.bdd measurable_fst).sub
    (hi hF.meas hF.bdd measurable_snd)).abs (hNi.add ((hiA.add hiB).const_mul L)) ?_
  filter_upwards [ha1, ha2] with p hp1 hp2
  have hc1 := continuous_sdil_W (ρ := ρ) hp1.1
  have hc2 := continuous_sdil_W (ρ := ρ) hp2
  have hnn : 0 ≤ L * (oA (3 * S) h (N61_1.sdil (tf ρ) p.2).W +
      oB (3 * S) h (N61_1.sdil (tf ρ) p.2).W) :=
    mul_nonneg hF.nn (add_nonneg oA_nonneg oB_nonneg)
  by_cases hpN : p ∈ N
  · simp only [indicator_of_mem hpN]
    refine le_trans ?_ (le_add_of_nonneg_right hnn)
    refine (abs_sub _ _).trans ?_
    linarith [hF.bdd (N61_1.sdil (tf ρ) p.1).W, hF.bdd (N61_1.sdil (tf ρ) p.2).W]
  · simp only [indicator_of_notMem hpN, zero_add]
    have hal : Align ε p.1 p.2 := by
      by_contra h; exact hpN (subset_toMeasurable _ _ h)
    obtain ⟨d, hd, hdε, -, hdW⟩ := hal
    refine (hF.lip _ _ hc1 hc2).trans (mul_le_mul_of_nonneg_left ?_ hF.nn)
    refine dS_dilate hc2 hd hdε hε2 he1 he2 fun u => ?_
    have h3 := (hdW (tf ρ * u) (by rw [hp1.2]; exact le_top)).2
    show (√(tf ρ : ℝ))⁻¹ * p.2.W (tf ρ * (d ^ 2 * u)) = d * ((√(tf ρ : ℝ))⁻¹ * p.1.W (tf ρ * u))
    rw [mul_left_comm (tf ρ), h3]; ring

end IGBlueprint.Lib.N8_2Fin
