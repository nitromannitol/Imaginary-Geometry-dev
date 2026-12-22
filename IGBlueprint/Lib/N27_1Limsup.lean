import IGBlueprint.Lib.N27_1Hyp

/-! Node 27.1 (board draft, igc-c2), step B3 (first half): the limsup bound. If every trial
succeeds with probability at least `c` under a finite measure, then infinitely many trials
succeed with probability at least `c`. The 0–1 upgrade to probability one is a separate step. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem le_measure_limsup {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ≥0∞} (hc : ∀ n, c ≤ P (E n)) :
    c ≤ P (limsup E atTop) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  let s : ℕ → Set Ω := fun n => ⋃ i, ⋃ (_ : i ≥ n), E i
  show c ≤ P (⋂ n, s n)
  have hanti : Antitone s := by
    intro m n hmn x hx
    simp only [s, mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i, le_trans hmn hi, hx⟩
  have hmeas : ∀ n, NullMeasurableSet (s n) P := fun n =>
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hE i).nullMeasurableSet
  rw [hanti.measure_iInter hmeas ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => (hc n).trans (measure_mono ?_)
  intro x hx
  simp only [s, mem_iUnion]
  exact ⟨n, le_rfl, hx⟩

/-- Positive-probability form: under a probability measure, a uniform lower bound for the trial
events gives a positive event of infinitely many successes. -/
theorem positive_frequently {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ≥0∞} (hc0 : 0 < c)
    (hc : ∀ n, c ≤ P (E n)) : Positive P (limsup E atTop) :=
  ⟨limsup E atTop, MeasurableSet.measurableSet_limsup hE, subset_rfl, hc0.trans_le (le_measure_limsup hE hc)⟩

/-- B3, second half, for a fixed receiver: under independent coordinates (the conditional form of
`IndependentOver`), trials on distinct coordinates `j n` with a uniform lower bound succeed
infinitely often almost surely (second Borel–Cantelli lemma). -/
theorem measure_limsup_coord_eq_one' {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) {j : ℕ → ℕ} (hj : Function.Injective j)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    (hsum : ∑' n, ν ((fun z : ℕ → X => z (j n)) ⁻¹' A n) = ∞) :
    ν (limsup (fun n => (fun z : ℕ → X => z (j n)) ⁻¹' A n) atTop) = 1 := by
  have hEm : ∀ n, MeasurableSet ((fun z : ℕ → X => z (j n)) ⁻¹' A n) := fun n =>
    measurable_pi_apply (j n) (hA n)
  have hpre := hind.precomp hj
  have hset : iIndepSet (fun n => (fun z : ℕ → X => z (j n)) ⁻¹' A n) ν := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro S
    exact hpre.measure_inter_preimage_eq_mul S (sets := A) (fun i _ => hA i)
  exact measure_limsup_eq_one hEm hset hsum

theorem measure_limsup_coord_eq_one {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) {j : ℕ → ℕ} (hj : Function.Injective j)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, c ≤ ν ((fun z : ℕ → X => z (j n)) ⁻¹' A n)) :
    ν (limsup (fun n => (fun z : ℕ → X => z (j n)) ⁻¹' A n) atTop) = 1 :=
  measure_limsup_coord_eq_one' hind hj hA
    (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hc0).symm.le.trans (ENNReal.tsum_le_tsum hc)))

/-- **Step 1 of the paper's 0–1 argument.** If the success probabilities `p n ≤ 1` have mean at
least `c > 0`, then their sum diverges with probability at least `c/2`. A reverse Markov bound gives
`P(p n ≥ c/2) ≥ c/2`, the limsup bound applies, and on the limsup event the sum diverges. Together with
a 0–1 law for `{∑ p n = ∞}` this gives the S-b link. -/
theorem half_le_measure_tsum_eq_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable (p n))
    (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂P) :
    c / 2 ≤ P {ω | ∑' n, p n ω = ∞} := by
  have hcfin : c ≠ ∞ := by
    have h1 : ∫⁻ ω, p 0 ω ∂P ≤ 1 := by
      calc ∫⁻ ω, p 0 ω ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono (hp1 0)
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((hc 0).trans h1)
  set E : ℕ → Set Ω := fun n => {ω | c / 2 ≤ p n ω} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le measurable_const (hpm n)
  have hEn : ∀ n, c / 2 ≤ P (E n) := fun n => by
    have hpt : ∀ ω, p n ω ≤ (E n).indicator 1 ω + c / 2 := fun ω => by
      by_cases hω : ω ∈ E n
      · rw [indicator_of_mem hω, Pi.one_apply]
        exact (hp1 n ω).trans le_self_add
      · rw [indicator_of_notMem hω, zero_add]
        have h' : ¬ c / 2 ≤ p n ω := hω
        exact (not_le.1 h').le
    have hint : ∫⁻ ω, p n ω ∂P ≤ P (E n) + c / 2 := by
      calc ∫⁻ ω, p n ω ∂P ≤ ∫⁻ ω, ((E n).indicator 1 ω + c / 2) ∂P := lintegral_mono hpt
        _ = P (E n) + c / 2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (hEm n),
            lintegral_const, measure_univ, mul_one]
    have h2 : c / 2 + c / 2 ≤ P (E n) + c / 2 := by
      rw [ENNReal.add_halves]
      exact (hc n).trans hint
    exact ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hcfin two_ne_zero) h2
  refine (le_measure_limsup hEm hEn).trans (measure_mono fun ω hω => ?_)
  rw [Filter.mem_limsup_iff_frequently_mem] at hω
  show ∑' n, p n ω = ∞
  by_contra hne
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have hpos : (0 : ℝ≥0∞) < c / 2 := ENNReal.div_pos hc0 ENNReal.ofNat_ne_top
  obtain ⟨n, hn1, hn2⟩ := (hω.and_eventually (ht.eventually (gt_mem_nhds hpos))).exists
  have hn1' : c / 2 ≤ p n ω := hn1
  exact absurd hn1' (not_le.2 hn2)

/-- **The S-b link from its two analytic inputs.**
- (L1) every trial succeeds with probability at least `c > 0`, i.e. `∫ p n ≥ c`;
- (L2) the divergence event satisfies a 0–1 law.
Then almost surely the conditional success probabilities have divergent sum. -/
theorem ae_tsum_eq_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable (p n)) (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂P)
    (h01 : P {ω | ∑' n, p n ω = ∞} = 0 ∨ P {ω | ∑' n, p n ω = ∞} = 1) :
    ∀ᵐ ω ∂P, ∑' n, p n ω = ∞ := by
  have hS : MeasurableSet {ω | ∑' n, p n ω = ∞} :=
    (Measurable.ennreal_tsum hpm) (measurableSet_singleton ∞)
  have hhalf := half_le_measure_tsum_eq_top hpm hp1 hc0 hc
  rcases h01 with h0 | h1
  · rw [h0] at hhalf
    exact absurd (le_zero_iff.1 hhalf) (ENNReal.div_pos hc0 ENNReal.ofNat_ne_top).ne'
  · exact (ae_iff_measure_eq hS.nullMeasurableSet).2 (by rw [h1, measure_univ])

end IGBlueprint.Lib.N27_1
