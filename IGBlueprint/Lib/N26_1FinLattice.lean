import IGBlueprint.Lib.N26_1FinBase

/-!
# Node 26.1: the discrete Gaussian law from its ratios

A probability on `ℤ × Fld U` whose masses satisfy `p (j + n) = p j · exp(-r B_j n - r² c n² / 2)` and
whose field is `G j` on the label `j`, with `G (j + n) = G j + n r u`, is the law in `BankLaw`
(`bank_of_weights`). The variance parameter `c` is positive, since `ℤ` carries no finite geometric
law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint

theorem tsum_geometric (r B : ℝ) : ∑' n : ℤ, ENNReal.ofReal (discreteGaussian r B 0 n) = ⊤ := by
  have h0 : ∀ n : ℤ, discreteGaussian r B 0 n = Real.exp (-r * B * n) := fun n => by
    unfold discreteGaussian; congr 1; ring
  obtain ⟨σ, hσ, h1⟩ : ∃ σ : ℕ → ℤ, Function.Injective σ ∧ ∀ n, 0 ≤ -r * B * (σ n : ℝ) := by
    rcases le_total 0 (-r * B) with h | h
    · exact ⟨fun n => n, Nat.cast_injective, fun n => by push_cast; positivity⟩
    · refine ⟨fun n => -(n : ℤ), fun a b hab => by simpa using hab, fun n => ?_⟩
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  refine top_le_iff.1 (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hσ _))
  have h2 : ∑' _ : ℕ, (1 : ℝ≥0∞) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [← h2]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [h0, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (h1 n))

theorem mass_union {U : Window} (ν : Measure (ℤ × Fld U)) (i : ℤ) :
    ν univ = ∑' n : ℤ, ν {y | y.1 = i + n} := by
  have h1 : (univ : Set (ℤ × Fld U)) = ⋃ n : ℤ, {y | y.1 = i + n} := by
    refine (eq_univ_of_forall fun y => mem_iUnion.2 ⟨y.1 - i, ?_⟩).symm
    show y.1 = i + (y.1 - i); ring
  rw [h1, measure_iUnion]
  · intro a b hab
    refine disjoint_left.2 fun y hy hy' => hab ?_
    have e1 : y.1 = i + a := hy
    have e2 : y.1 = i + b := hy'
    omega
  · exact fun n => measurable_fst (measurableSet_singleton _)

/-- **The bank law from the ratios of its masses.** -/
theorem bank_of_weights {U : Window} {r : ℝ} {m g : ℂ → ℝ} {K : Set ℂ} {ν : Measure (ℤ × Fld U)}
    [IsProbabilityMeasure ν] (hc0 : 0 ≤ capacity U K) (hQ : plateQ U K g = capacity U K)
    {G : ℤ → Fld U} {w : ℤ → ℤ → ℝ} (h1 : ∀ᵐ y ∂ν, y.2 = G y.1)
    (h2 : ∀ n : ℤ, ∀ᵐ y ∂ν, G (y.1 + n) = G y.1 + (n * r) • plateU U K g)
    (h3 : ∀ j n : ℤ, ν {y | y.1 = j + n} = ν {y | y.1 = j} * ENNReal.ofReal (w n j))
    (h4 : ∀ n : ℤ, ∀ᵐ y ∂ν, w n y.1 = discreteGaussian r (plateB m g (G y.1)) (capacity U K) n) :
    BankLaw r m g K ν := by
  set c := capacity U K with hc
  -- a charged label
  have hat : ∀ {q : ℤ → Prop}, (∀ᵐ y ∂ν, q y.1) → ∀ j, ν {y | y.1 = j} ≠ 0 → q j := by
    intro q hq j hj
    by_contra hn
    refine hj (measure_mono_null ?_ (ae_iff.1 hq))
    rintro y rfl
    exact hn
  have hex : ∃ j, ν {y | y.1 = j} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h5 := mass_union ν 0
    rw [measure_univ] at h5
    have : ∑' n : ℤ, ν {y | y.1 = 0 + n} = 0 := ENNReal.tsum_eq_zero.2 fun n => hcon _
    rw [this] at h5
    exact one_ne_zero h5
  obtain ⟨j₀, hj₀⟩ := hex
  have hstep : ∀ j, ν {y | y.1 = j} ≠ 0 → ∀ n : ℤ, ν {y | y.1 = j + n} =
      ν {y | y.1 = j} * ENNReal.ofReal (discreteGaussian r (plateB m g (G j)) c n) := by
    intro j hj n
    rw [h3 j n, hat (q := fun j => w n j = discreteGaussian r (plateB m g (G j)) c n) (h4 n) j hj]
  have hpos : ∀ j, ν {y | y.1 = j} ≠ 0 := fun j => by
    have h5 := hstep j₀ hj₀ (j - j₀)
    rw [show j₀ + (j - j₀) = j by ring] at h5
    rw [h5]
    exact mul_ne_zero hj₀ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsum : ∀ i, ν {y | y.1 = i} *
      ∑' n : ℤ, ENNReal.ofReal (discreteGaussian r (plateB m g (G i)) c n) = 1 := fun i => by
    rw [← ENNReal.tsum_mul_left, ← measure_univ (μ := ν), mass_union ν i]
    exact tsum_congr fun n => (hstep i (hpos i) n).symm
  refine ⟨lt_of_le_of_ne hc0 fun h0 => ?_, hQ, fun i => ⟨G i, ?_, fun j => (hpos j).bot_lt, ?_⟩⟩
  · have h5 := hsum j₀
    rw [show c = 0 from h0.symm, tsum_geometric, ENNReal.mul_top hj₀] at h5
    exact ENNReal.top_ne_one h5
  · filter_upwards [h1] with y hy
    have h5 := hat (q := fun j => G (j + (y.1 - i)) = G j + (((y.1 - i : ℤ) : ℝ) * r) •
      plateU U K g) (h2 (y.1 - i)) i (hpos i)
    rw [show i + (y.1 - i) = y.1 by ring] at h5
    rw [hy, h5, mul_comm]
  · have hm : Measurable fun y : ℤ × Fld U => y.1 - i :=
      (measurable_of_countable fun j : ℤ => j - i).comp measurable_fst
    refine ⟨hm.aemeasurable, ?_⟩
    refine Measure.ext_of_singleton fun n => ?_
    rw [Measure.map_apply hm (measurableSet_singleton n)]
    have e1 : (fun y : ℤ × Fld U => y.1 - i) ⁻¹' {n} = {y | y.1 = i + n} := by
      ext y
      show y.1 - i = n ↔ y.1 = i + n
      omega
    have e2 : weight Measure.count (discreteGaussian r (plateB m g (G i)) c) univ =
        ∑' n : ℤ, ENNReal.ofReal (discreteGaussian r (plateB m g (G i)) c n) := by
      unfold weight
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    have e3 : weight Measure.count (discreteGaussian r (plateB m g (G i)) c) {n} =
        ENNReal.ofReal (discreteGaussian r (plateB m g (G i)) c n) := by
      unfold weight
      rw [withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
        Measure.count_singleton, mul_one]
    unfold discreteLaw normalize
    rw [e1, hstep i (hpos i) n, Measure.smul_apply, e2, e3, smul_eq_mul]
    congr 1
    exact ENNReal.eq_inv_of_mul_eq_one_left (hsum i)

end IGBlueprint.Lib.N26_1Fin
