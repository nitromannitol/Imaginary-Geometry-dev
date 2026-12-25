import MoT.S03F5F
import MoT.S06O3A

/-!
# O3, part C: the harmonic continuation as a series, measurability of the past and of its functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O3

open Anc6
open S03F5 (bdC bdC_sum points_right)

/-! ## The series -/

/-- `∑_{n ≥ 1} c_n e^{-n x} cos (n y)`, with the index shifted by one. -/
def ser (c : ℕ → ℝ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, c n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)

theorem ser_term_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n : ℕ, |c n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2)
    {δ : ℝ} {z : ℂ} (hz : δ ≤ z.re) (n : ℕ) :
    ‖c n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)‖ ≤ bdC B δ n := by
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  unfold S03F5.bdC
  rw [abs_mul, Real.abs_exp, ← mul_assoc]
  refine mul_le_mul (hc n) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem ser_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n : ℕ, |c n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) : ‖ser c z‖ ≤ ∑' n, bdC B δ n :=
  tsum_of_norm_bounded (bdC_sum B hδ).hasSum fun n => ser_term_le hB hc hz n

theorem ser_cont {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n : ℕ, |c n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2) :
    ContinuousOn (ser c) {z | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have h : ContinuousOn (ser c) {w : ℂ | z.re / 2 < w.re} :=
    continuousOn_tsum (fun n => by fun_prop) (bdC_sum B (half_pos hz'))
      fun n w hw => ser_term_le hB hc (le_of_lt hw) n
  exact (h.continuousAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show z.re / 2 < z.re by linarith))).continuousWithinAt

theorem ser_loc {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n : ℕ, |c n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2) :
    LocallyIntegrableOn (ser c) (points rightStrip) :=
  ((ser_cont hB hc).mono (by rw [points_right]; exact fun z hz => hz.2)).locallyIntegrableOn
    rightStrip.2.measurableSet

theorem lin_loc (a d : ℝ) : LocallyIntegrableOn (fun z : ℂ => a + d * z.re) (points rightStrip) :=
  (by fun_prop : Continuous fun z : ℂ => a + d * z.re).locallyIntegrable.locallyIntegrableOn _

/-- A test on the right half-strip stays away from the cut. -/
theorem test_away (φ : Test rightStrip) : ∃ δ > 0, ∀ z, φ z ≠ 0 → δ ≤ z.re := by
  by_cases he : (tsupport (φ : ℂ → ℝ)).Nonempty
  · obtain ⟨z₀, h0, hm⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn he Complex.continuous_re.continuousOn
    have h1 : z₀ ∈ points rightStrip := φ.tsupport_subset h0
    rw [points_right] at h1
    exact ⟨z₀.re, h1.2, fun z hz => hm (subset_tsupport _ hz)⟩
  · exact ⟨1, one_pos, fun z hz => absurd ⟨z, subset_tsupport _ hz⟩ he⟩

/-! ## Measurability -/

theorem measurable_tsum' {X : Type} [MeasurableSpace X] {f : ℕ → X → ℝ} (h : ∀ n, Measurable (f n)) :
    Measurable fun x => ∑' n, f n x := by
  have e : (fun x => ∑' n, f n x) = fun x => ∫ n, f n x ∂(Measure.count : Measure ℕ) := by
    funext x
    by_cases hs : Summable fun n => f n x
    · have hi : Integrable (fun n => f n x) (Measure.count : Measure ℕ) := integrable_count_iff.2 hs.norm
      rw [integral_countable hi]; simp
    · have hn : ¬ Integrable (fun n => f n x) (Measure.count : Measure ℕ) := fun hi => by
        have h1 : Summable fun n => ‖f n x‖ := integrable_count_iff.1 hi
        exact hs (summable_norm_iff.1 h1)
      rw [tsum_eq_zero_of_not_summable hs, integral_undef hn]
  rw [e]
  have hm : Measurable (Function.uncurry fun (x : X) (n : ℕ) => f n x) :=
    measurable_from_prod_countable_left h
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_slide' : Measurable fun p : Fld quantumStrip × ℝ => slide p.2 p.1 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have h1 : ∀ H : Fld quantumStrip, Continuous fun x : ℝ => H (shiftTest φ x) := fun H => by
    simp only [← slide_apply]; exact continuous_slide' H φ
  have h2 : ∀ x : ℝ, Measurable fun H : Fld quantumStrip => H (shiftTest φ x) := fun x =>
    S06O2.measurable_pairing _
  have h3 : Measurable fun p : ℝ × Fld quantumStrip => p.2 (shiftTest φ p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (x : ℝ) (H : Fld quantumStrip) => H (shiftTest φ x)) h1 h2
  have e : (fun p : Fld quantumStrip × ℝ => slide p.2 p.1 φ) = fun p => p.1 (shiftTest φ p.2) :=
    funext fun p => slide_apply p.2 p.1 φ
  rw [e]
  exact h3.comp measurable_swap

theorem measurable_past' : Measurable fun p : Fld quantumStrip × ℝ => past p.1 p.2 :=
  (Lib.N2_3R.measurable_restrictField left_le).comp measurable_slide'

theorem measurable_rule' (n : ℕ) : Measurable (rule n) :=
  (StronglyMeasurable.limUnder fun k => StronglyMeasurable.limUnder fun l =>
    (Lib.N2_3R.measurable_fld_iff.1 measurable_id (cutTest n k l)).stronglyMeasurable).measurable

theorem measurable_pastDecay' : Measurable fun p : Fld leftStrip × ℂ => pastDecay p.1 p.2 :=
  measurable_tsum' fun n => by
    have h1 : Measurable fun z : ℂ => Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) := by fun_prop
    have h2 : Measurable fun z : ℂ => Real.cos (((n + 1 : ℕ) : ℝ) * z.im) := by fun_prop
    exact (((measurable_rule' (n + 1)).comp measurable_fst).mul (h1.comp measurable_snd)).mul (h2.comp measurable_snd)

theorem slow_loc {g : Fld leftStrip} (hg : Slow g) (d : ℝ) :
    LocallyIntegrableOn (pastKnown d g) (points rightStrip) := by
  obtain ⟨C, hC⟩ := hg
  exact (lin_loc (rule 0 g) d).add (ser_loc (c := fun n => rule (n + 1) g) (Nat.cast_nonneg C) hC)

theorem measurableSet_slow : MeasurableSet {g : Fld leftStrip | Slow g} := by
  have e : {g : Fld leftStrip | Slow g} =
      ⋃ C : ℕ, ⋂ n : ℕ, {g | |rule (n + 1) g| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2} := by
    ext g; simp only [Slow, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n =>
    measurableSet_le (measurable_rule' (n + 1)).abs measurable_const

theorem measurable_pastField' (d : ℝ) : Measurable (pastField d) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun g => pastField d g φ) = fun g => if Slow g then ∫ z, pastKnown d g z * φ z else 0 := by
    funext g
    unfold pastField
    split_ifs with hg
    · exact Lib.N25_2.regular_apply (slow_loc hg d) φ
    · rfl
  rw [e]
  refine Measurable.ite measurableSet_slow ?_ measurable_const
  have h : Measurable fun p : Fld leftStrip × ℂ => pastKnown d p.1 p.2 * φ p.2 := by
    refine Measurable.mul (Measurable.add (Measurable.add ((measurable_rule' 0).comp measurable_fst) ?_)
      measurable_pastDecay') (φ.continuous.measurable.comp measurable_snd)
    exact measurable_const.mul (Complex.measurable_re.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end MoT.S06O3
