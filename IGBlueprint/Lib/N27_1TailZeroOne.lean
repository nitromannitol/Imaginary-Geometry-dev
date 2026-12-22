import IGBlueprint.Lib.N27_1Limsup
import Mathlib.Probability.Independence.ZeroOne

/-! Node 27.1 (board draft, igc-c2): **Part B, the equivalence route: the abstract steps.**

better/27.1 step 6, for boundary caps: under the half-plane reference law `Q` the success
probabilities `p n` have means at least `c > 0` (scaling and step 3), and `Σ p n = ∞` is a tail
event of the late field restrictions. The tail is trivial, because each finite list of generating
coordinates is eventually independent of the late restrictions (zero Gaussian pairing). So
`Σ p n = ∞` holds `Q`-a.s. (`Limsup.ae_tsum_eq_top`), and it transfers to every law `μ ≪ Q` of
the actual collar field (step 4, equivalence).

* `indep_tail`: a directed family `m i`, each member independent of some `T n`, is independent of
  `⨅ n, T n`.
* `measure_tail_zero_or_one`: if moreover `⨅ n, T n ≤ ⨆ i, m i`, the tail is trivial.
* `measurableSet_tail_tsum`: for antitone `T` and `T n`-measurable `p n ≤ 1`, the event
  `Σ p n = ∞` is tail measurable.
* `ae_tsum_eq_top_of_tail`: the reference statement, `Q`-a.s. `Σ p n = ∞`.
* `ae_tsum_eq_top_of_ac`: the transfer to `μ ≪ Q`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

namespace TailZeroOne

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- **Eventual independence of a directed generating family from a decreasing family passes to
the tail.** -/
theorem indep_tail {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hind : ∀ i, ∃ n, Indep (m i) (T n) μ) :
    Indep (⨆ i, m i) (⨅ n, T n) μ := by
  have hle : (⨅ n, T n) ≤ mΩ := (iInf_le _ 0).trans (hT 0)
  refine indep_iSup_of_directed_le (fun i => ?_) hmle hle hm
  obtain ⟨n, hn⟩ := hind i
  exact indep_of_indep_of_le_right hn (iInf_le _ n)

/-- **The tail of a decreasing family is trivial** when it is generated inside a directed family
whose members are eventually independent of it. -/
theorem measure_tail_zero_or_one {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hind : ∀ i, ∃ n, Indep (m i) (T n) μ)
    (hgen : (⨅ n, T n) ≤ ⨆ i, m i) {t : Set Ω} (ht : MeasurableSet[⨅ n, T n] t) :
    μ t = 0 ∨ μ t = 1 := by
  have h := indep_tail hm hmle hT hind
  have h' : Indep (⨅ n, T n) (⨅ n, T n) μ := indep_of_indep_of_le_left h hgen
  exact measure_eq_zero_or_one_of_indep_self h' ht

/-- **The tail is trivial when it is generated up to null sets** inside a directed family whose
members are eventually independent of it. -/
theorem measure_tail_zero_or_one_ae {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hind : ∀ i, ∃ n, Indep (m i) (T n) μ)
    {t : Set Ω} (ht : MeasurableSet[⨅ n, T n] t)
    (hgen : ∃ t', MeasurableSet[⨆ i, m i] t' ∧ t' =ᵐ[μ] t) :
    μ t = 0 ∨ μ t = 1 := by
  obtain ⟨t', ht', he⟩ := hgen
  have h := indep_tail hm hmle hT hind
  have hle : (⨅ n, T n) ≤ mΩ := (iInf_le _ 0).trans (hT 0)
  have hsup : (⨆ i, m i) ≤ mΩ := iSup_le hmle
  have hI : IndepSet t' t μ := h.indepSet_of_measurableSet ht' ht
  have htm : MeasurableSet t := hle t ht
  have ht'm : MeasurableSet t' := hsup t' ht'
  rw [indepSet_iff_measure_inter_eq_mul ht'm htm μ] at hI
  have h1 : μ (t' ∩ t) = μ t := by
    rw [measure_congr (he.inter (ae_eq_refl t)), inter_self]
  have h2 : μ t' = μ t := measure_congr he
  rw [h1, h2] at hI
  have hself : IndepSet t t μ := by
    rw [indepSet_iff_measure_inter_eq_mul htm htm μ, inter_self]
    exact hI
  exact measure_eq_zero_or_one_of_indepSet_self hself

/-- A sum of terms at most `1` diverges iff each of its tails diverges. -/
theorem tsum_eq_top_iff_tail {p : ℕ → ℝ≥0∞} (hp1 : ∀ n, p n ≤ 1) (N : ℕ) :
    ∑' n, p n = ∞ ↔ ∑' n, p (n + N) = ∞ := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := p) (k := N)]
  have hfin : ∑ i ∈ Finset.range N, p i ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 i)
  constructor
  · intro h
    rcases ENNReal.add_eq_top.1 h with h' | h'
    · exact absurd h' hfin
    · exact h'
  · intro h
    rw [h, add_top]

/-- **The divergence event is a tail event.** -/
theorem measurableSet_tail_tsum {T : ℕ → MeasurableSpace Ω} (hT : Antitone T)
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable[T n] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1) :
    MeasurableSet[⨅ n, T n] {ω | ∑' n, p n ω = ∞} := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro N
  have e : {ω | ∑' n, p n ω = ∞} = {ω | ∑' n, p (n + N) ω = ∞} := by
    ext ω
    exact tsum_eq_top_iff_tail (fun n => hp1 n ω) N
  rw [e]
  have hm : ∀ n, Measurable[T N] (p (n + N)) := fun n =>
    (hpm (n + N)).mono (hT (Nat.le_add_left N n)) le_rfl
  exact (Measurable.ennreal_tsum hm) (measurableSet_singleton ∞)

/-- **The reference statement**: under `Q`, with means at least `c > 0` and a trivial tail, the
sum of the success probabilities diverges almost surely. -/
theorem ae_tsum_eq_top_of_tail {Q : Measure Ω} [IsProbabilityMeasure Q] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hTa : Antitone T)
    (hind : ∀ i, ∃ n, Indep (m i) (T n) Q) (hgen : (⨅ n, T n) ≤ ⨆ i, m i)
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable[T n] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂Q) :
    ∀ᵐ ω ∂Q, ∑' n, p n ω = ∞ :=
  IGBlueprint.Lib.N27_1.ae_tsum_eq_top (fun n => (hpm n).mono (hT n) le_rfl) hp1 hc0 hc
    (measure_tail_zero_or_one hm hmle hT hind hgen (measurableSet_tail_tsum hTa hpm hp1))

/-- **The transfer**: every law absolutely continuous with respect to the reference inherits the
almost sure divergence. -/
theorem ae_tsum_eq_top_of_ac {Q μ : Measure Ω} [IsProbabilityMeasure Q] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hTa : Antitone T)
    (hind : ∀ i, ∃ n, Indep (m i) (T n) Q) (hgen : (⨅ n, T n) ≤ ⨆ i, m i)
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable[T n] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂Q) (hac : μ ≪ Q) :
    ∀ᵐ ω ∂μ, ∑' n, p n ω = ∞ :=
  hac.ae_le (ae_tsum_eq_top_of_tail hm hmle hT hTa hind hgen hpm hp1 hc0 hc)

/-- **The reference statement with generation up to null sets.** -/
theorem ae_tsum_eq_top_of_tail_ae {Q : Measure Ω} [IsProbabilityMeasure Q] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hTa : Antitone T)
    (hind : ∀ i, ∃ n, Indep (m i) (T n) Q)
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable[T n] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1)
    (hgen : ∃ t', MeasurableSet[⨆ i, m i] t' ∧ t' =ᵐ[Q] {ω | ∑' n, p n ω = ∞})
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂Q) :
    ∀ᵐ ω ∂Q, ∑' n, p n ω = ∞ :=
  IGBlueprint.Lib.N27_1.ae_tsum_eq_top (fun n => (hpm n).mono (hT n) le_rfl) hp1 hc0 hc
    (measure_tail_zero_or_one_ae hm hmle hT hind (measurableSet_tail_tsum hTa hpm hp1) hgen)

/-- **The transfer with generation up to null sets.** -/
theorem ae_tsum_eq_top_of_ac_ae {Q μ : Measure Ω} [IsProbabilityMeasure Q] {ι : Type}
    {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mΩ)
    {T : ℕ → MeasurableSpace Ω} (hT : ∀ n, T n ≤ mΩ) (hTa : Antitone T)
    (hind : ∀ i, ∃ n, Indep (m i) (T n) Q)
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable[T n] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1)
    (hgen : ∃ t', MeasurableSet[⨆ i, m i] t' ∧ t' =ᵐ[Q] {ω | ∑' n, p n ω = ∞})
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂Q) (hac : μ ≪ Q) :
    ∀ᵐ ω ∂μ, ∑' n, p n ω = ∞ :=
  hac.ae_le (ae_tsum_eq_top_of_tail_ae hm hmle hT hTa hind hpm hp1 hgen hc0 hc)

end TailZeroOne

end IGBlueprint.Lib.N27_1
