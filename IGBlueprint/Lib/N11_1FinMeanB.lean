import IGBlueprint.Lib.N11_1FinMean

/-! # Node 11.1: the conditional mean at the end of the record -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinRec

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N11_1FinHit IGBlueprint.Lib.N11_1FinMar
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N4_1Diff hiding ev_of_good

theorem late_diag {G : Set Curve} (hup : Upward G) {O K : Set ℂ} (hO : Off G O) (hOo : IsOpen O)
    (hOH : O ⊆ QuantumZipper.H) (hKp : IsPreconnected K) (hKO : K ⊆ O) (hKn : K.Nonempty)
    {a : Stage} (ha : Reg a) {I : ℝ≥0 → ℝ} {M : ℕ → ℝ} {A : ℝ} (hM : Tendsto M atTop (𝓝 A))
    (h : ∀ n, ∃ s : ℕ → ℝ≥0, Late K a (stopN G n a : ℝ≥0∞) s ∧
      Tendsto (fun j => I (s j)) atTop (𝓝 (M n))) :
    ∃ s : ℕ → ℝ≥0, Late K a (stop G a) s ∧ Tendsto (fun j => I (s j)) atTop (𝓝 A) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let t : ℕ → ℝ≥0 := fun i => (e i : ℝ).toNNReal
  let Q : ℕ → ℝ≥0 → Prop := fun n u => (u : ℝ≥0∞) ≤ (stopN G n a : ℝ≥0∞) ∧
    (u : ℝ≥0∞) < a.life ∧ Disjoint K (a.toDrive.hull u)
  have hstep : ∀ n, ∃ v : ℝ≥0, ((v : ℝ≥0∞) ≤ (stopN G n a : ℝ≥0∞) ∧ (v : ℝ≥0∞) < a.life ∧
      Disjoint K (a.toDrive.hull v)) ∧ |I v - M n| < 1 / ((n : ℝ) + 1) ∧
      (∀ i ≤ n, Q n (t i) → t i ≤ v) ∧ (Q n (stopN G n a) → stopN G n a ≤ v) := by
    intro n
    obtain ⟨s, hs, hsI⟩ := h n
    have h1 : ∀ᶠ j in atTop, |I (s j) - M n| < 1 / ((n : ℝ) + 1) := by
      have := (Metric.tendsto_atTop.1 hsI) (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨N, hN⟩ := this
      filter_upwards [eventually_ge_atTop N] with j hj
      exact hN j hj
    have h2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n + 1), Q n (t i) → t i ≤ s j := by
      refine (Filter.eventually_all_finset _).2 fun i _ => ?_
      by_cases hq : Q n (t i)
      · exact (hs.late _ hq.1 hq.2.1 hq.2.2).mono fun j hj _ => hj
      · exact Eventually.of_forall fun j hj => absurd hj hq
    have h3 : ∀ᶠ j in atTop, Q n (stopN G n a) → stopN G n a ≤ s j := by
      by_cases hq : Q n (stopN G n a)
      · exact (hs.late _ hq.1 hq.2.1 hq.2.2).mono fun j hj _ => hj
      · exact Eventually.of_forall fun j hj => absurd hj hq
    obtain ⟨j, h4, h5, h6⟩ := (h1.and (h2.and h3)).exists
    exact ⟨s j, ⟨hs.le j, hs.lt j, hs.off j⟩, h4,
      fun i hi => h5 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)), h6⟩
  choose v hv1 hv2 hv3 hv4 using hstep
  refine ⟨v, ⟨fun j => (hv1 j).1.trans (stopN_le G j a), fun j => (hv1 j).2.1,
    fun j => (hv1 j).2.2, fun u hu hul huK => ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := hKn
    rcases hu.lt_or_eq with hlt | heq
    · obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
      obtain ⟨x, hx1, hx2, hx3⟩ := exists_gt_notMem_hull (ENNReal.coe_lt_coe.1 hr1)
        (hOH (hKO hz)) (Set.disjoint_left.1 huK hz)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hx1)
      obtain ⟨i, hi⟩ := he q
      have ht1 : u ≤ t i := by
        show u ≤ (e i : ℝ).toNNReal
        rw [hi]; exact NNReal.le_toNNReal_of_coe_le hq1.le
      have ht2 : t i ≤ x := by
        show (e i : ℝ).toNNReal ≤ x
        rw [hi]; exact Real.toNNReal_le_iff_le_coe.2 hq2.le
      have ht3 : (t i : ℝ≥0∞) < stop G a :=
        (ENNReal.coe_le_coe.2 (ht2.trans hx2.le)).trans_lt hr2
      have ht4 : (t i : ℝ≥0∞) < a.life := ht3.trans_le (stop_le_life G a)
      have ht5 : Disjoint K (a.toDrive.hull (t i)) :=
        disj ha.gen hKp ht4 (fun y hy => ⟨hOH (hKO hy), fun h =>
          Set.disjoint_left.1 (hO.track hOo hOH hup ha ht3.le) (hKO hy) h⟩) hz
          fun h => hx3 (hull_mono ht2 h)
      filter_upwards [eventually_ge_atTop i, eventually_ge_atTop ⌈(t i : ℝ)⌉₊] with n hn hn'
      refine ht1.trans (hv3 n i hn ⟨?_, ht4, ht5⟩)
      rw [coe_stopN]
      refine le_min ht3.le ?_
      have : (t i : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn')
      exact_mod_cast this
    · filter_upwards [eventually_ge_atTop ⌈(u : ℝ)⌉₊] with n hn'
      have h1 : stopN G n a = u := by
        refine ENNReal.coe_injective ?_
        rw [coe_stopN, ← heq]
        refine min_eq_left ?_
        have : (u : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn')
        exact_mod_cast this
      have h2 := hv4 n
      rw [h1] at h2
      exact h2 ⟨by rw [h1], hul, huK⟩
  · have h1 : Tendsto (fun n => I (v n) - M n) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hv2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.add hM
    simpa using h2

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

/-- The tested active mean. -/
def tested (k : ℝ) (w : Word) (a : Stage) (φ : HTest) (t : ℝ≥0) : ℝ :=
  ∫ z, activeMean k w a t z * φ z

/-- `m` is a value of the conditional mean of `φ` at the end of the record. -/
def EndMean (k : ℝ) (w : Word) (G : Set Curve) (K : Set ℂ) (a : Stage) (φ : HTest) (m : ℝ) : Prop :=
  ∃ s : ℕ → ℝ≥0, Late K a (stop G a) s ∧ Tendsto (fun j => tested k w a φ (s j)) atTop (𝓝 m)

theorem ae_endMean (hk : 0 < k) (hw : w.ready) (hG : Good k w P F X β) {G : Set Curve}
    (hup : Upward G) {O K : Set ℂ} (hO : Off G O) (hOo : IsOpen O) (hOH : O ⊆ QuantumZipper.H)
    (hK : IsCompact K) (hKp : IsPreconnected K) (hKO : K ⊆ O) (hKn : K.Nonempty) {φ : HTest}
    (hφ : tsupport φ ⊆ K) {M : ℕ → Ω → ℝ} {A : Ω → ℝ}
    (hM : ∀ n, MeanAt (ev_of_good hG) (fun ω => stopN G n (X ω)) (stops hk hw hG hup n) φ (M n))
    (hA : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (A ω))) :
    ∀ᵐ ω ∂P, EndMean k w G K (X ω) φ (A ω) := by
  have h1 := ae_all_iff.2 fun n => exists_late hk hw hG hup hO hOo hOH hK hKp hKO hKn hφ n (hM n)
  filter_upwards [h1, hA, ae_reg hk hw hG] with ω h2 h3 h4
  exact late_diag hup hO hOo hOH hKp hKO hKn h4 h3 h2

end IGBlueprint.Lib.N11_1FinRec
