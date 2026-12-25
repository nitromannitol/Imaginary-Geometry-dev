import MoT.S06P6Def
import MoT.S03F1D
import MoT.S03F5E
import MoT.S06O3A

/-!
# P7, part B: the error `eq:outerr` far from the cut; laws on the strip from their restrictions to `x > -l`; two facts on integrals
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P7

open Anc6 Sk06 S06P6

/-! ## The error -/

theorem coefSize_le {K : Fld quantumStrip} (hK : GoodModes K) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ,
    coefSize (coefs (slide (-x) K)) ≤ ENNReal.ofReal (C₀ * (2 + |x|) ^ 3) := by
  obtain ⟨C₀, h⟩ := hK.growth
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  set j := ⌊-x⌋
  have hu : -x ∈ Icc (j : ℝ) (j + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have h1 : coefSize (coefs (slide (-x) K)) ≤ modeSize K j := by
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) le_add_self
    refine ENNReal.div_le_div_right ?_ _
    unfold coefs
    rw [S06O3.mode_slide', zero_add]
    exact le_iSup₂ (f := fun y (_ : y ∈ Icc (j : ℝ) (j + 1)) => ‖mode (n + 1) K y‖ₑ) (-x) hu
  refine (h1.trans (h j)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h7 : |(j : ℝ)| ≤ 1 + |x| := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, neg_abs_le x, le_abs_self x]
  calc C₀ * (1 + |(j : ℝ)|) ^ 3 ≤ max C₀ 0 * (1 + |(j : ℝ)|) ^ 3 := by gcongr; exact le_max_left _ _
    _ ≤ _ := by gcongr max C₀ 0 * ?_ ^ 3; linarith

theorem outErr_le_one (C : ℝ) (A : ℝ≥0∞) (u : ℝ) : outErr C A u ≤ 1 := by
  unfold outErr; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- "`D → ∞` and `A ≤ C₀' (1 + |u_ε|)³`. Thus the error tends to zero." -/
theorem err_small {K : Fld quantumStrip} (hK : GoodModes K) {C : ℝ} (hC : 0 < C) (l : ℝ) :
    Tendsto (fun x : ℝ => outErr C (coefSize (coefs (slide (-x) K))) (x - l)) atTop (𝓝 0) := by
  obtain ⟨C₀, h0, h⟩ := coefSize_le hK
  have h1 : Tendsto (fun x : ℝ => C * (Real.exp (-(x - l)) * Real.exp (-(x - l))) +
      C₀ * C * Real.exp (l + 2) * ((x + 2) ^ 3 * Real.exp (-(x + 2)))) atTop (𝓝 0) := by
    have a : Tendsto (fun x : ℝ => Real.exp (-(x - l))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-l) tendsto_id)
    have b : Tendsto (fun x : ℝ => (x + 2) ^ 3 * Real.exp (-(x + 2))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
    simpa using ((a.mul a).const_mul C).add (b.const_mul (C₀ * C * Real.exp (l + 2)))
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (l + 1), eventually_ge_atTop 0] with x hx hx0
  unfold outErr
  rw [ite_eq_right (by linarith)]
  refine (min_le_right _ _).trans ?_
  calc _ ≤ ENNReal.ofReal (C * Real.exp (-2 * (x - l))) + ENNReal.ofReal (C₀ * (2 + |x|) ^ 3) * ENNReal.ofReal (C * Real.exp (-(x - l))) := by
        gcongr; exact h x
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), abs_of_nonneg hx0]
        congr 1
        have e1 : Real.exp (-2 * (x - l)) = Real.exp (-(x - l)) * Real.exp (-(x - l)) := by rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-(x - l)) = Real.exp (l + 2) * Real.exp (-(x + 2)) := by rw [← Real.exp_add]; congr 1; ring
        rw [e1]
        nth_rewrite 3 [e2]
        ring

/-! ## Bounded substrips -/

theorem isOpen_far (l : ℝ) : IsOpen {z : ℂ | z ∈ stripArea ∧ -l < z.re} := by
  have h1 : IsOpen stripArea := by rw [← S03F5.points_strip]; exact quantumStrip.isOpen
  exact h1.inter (isOpen_lt continuous_const Complex.continuous_re)

theorem mem_far {l : ℝ} {z : ℂ} : z ∈ points (farStrip l) ↔ z ∈ stripArea ∧ -l < z.re := by
  show z ∈ interior _ ↔ _
  rw [(isOpen_far l).interior_eq]; rfl

theorem far_sub (l : ℝ) : farStrip l ≤ quantumStrip := by
  show points (farStrip l) ⊆ points quantumStrip
  intro z hz
  rw [S03F5.points_strip]; exact (mem_far.1 hz).1

/-- A test on the strip is a test on `x > -l` for large `l`. -/
theorem exists_far (φ : Test quantumStrip) : ∃ l : ℕ, ∃ ψ : Test (farStrip l), ∀ g : Fld quantumStrip, restrictField (farStrip l) g ψ = g φ := by
  obtain ⟨M, hM⟩ := (φ.hasCompactSupport.isCompact.image Complex.continuous_re).bddBelow
  obtain ⟨l, hl⟩ := exists_nat_gt (-M)
  have hs : tsupport φ ⊆ points (farStrip l) := fun z hz => mem_far.2
    ⟨by have := φ.tsupport_subset hz; rwa [← S03F5.points_strip], by have := hM (mem_image_of_mem _ hz); linarith⟩
  refine ⟨l, ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩, fun g => ?_⟩
  rw [Lib.N2_3R.restrictField_apply (far_sub l)]
  exact congrArg g (S06O2.test_ext fun z => S03F1.asTest_apply (far_sub l) _ z)

/-- "On bounded substrips and then on the entire open strip by a monotone class." -/
theorem ext_far {μ ν : Measure (Fld quantumStrip)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ l : ℕ, μ.map (restrictField (farStrip l)) = ν.map (restrictField (farStrip l))) : μ = ν := by
  refine S03F1.fld_law_ext fun φ => ?_
  obtain ⟨l, ψ, hψ⟩ := exists_far φ
  have e : ∀ ρ : Measure (Fld quantumStrip), ∫ g, cis (g φ) ∂ρ = ∫ g, cis (g ψ) ∂ρ.map (restrictField (farStrip l)) := fun ρ => by
    have h1 := integral_map (μ := ρ) (f := fun g : Fld (farStrip l) => cis (g ψ)) (Lib.N2_3R.measurable_restrictField (far_sub l)).aemeasurable
      (S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval ψ)).aestronglyMeasurable
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun g => by simp only [hψ])
  rw [e, e, h]

/-! ## Integrals of functions which need not be measurable -/

section Lower

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem tsum_lintegral_le (f : ℕ → X → ℝ≥0∞) : ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  choose g hg hgf he using fun i => exists_measurable_le_lintegral_eq μ (f i)
  calc _ = ∑' i, ∫⁻ x, g i x ∂μ := tsum_congr he
    _ = ∫⁻ x, ∑' i, g i x ∂μ := (lintegral_tsum fun i => (hg i).aemeasurable).symm
    _ ≤ _ := lintegral_mono fun x => ENNReal.tsum_le_tsum fun i => hgf i x

theorem tendsto_lower [IsFiniteMeasure μ] {f : ℕ → X → ℝ≥0∞} (h1 : ∀ n, ∀ᵐ x ∂μ, f n x ≤ 1)
    (h0 : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 0) := by
  choose g hg hgf he using fun n => exists_measurable_le_lintegral_eq μ (f n)
  simp only [he]
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := g) (f := fun _ => 0) (fun _ => 1) hg
    (fun n => (h1 n).mono fun x hx => (hgf n x).trans hx) (by simp) (h0.mono fun x hx =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => bot_le) fun n => hgf n x)
  simpa using h

end Lower

end MoT.S06P7
