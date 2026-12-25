import InteractingSLE.Spec.Sec6.Prop65DDSProd
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Sets of Brownian paths

The events on paths used for the clock of `PrintedR4AEndClock`, and the law of a Brownian path.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace IGBlueprint.PrintedIV.EndClock


/-! ### A Brownian motion on a fixed space -/

/-- The law of the path of a Brownian motion does not depend on the space. -/
theorem map_path_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {β₁ : ℝ≥0 → Ω₁ → ℝ}
    {β₂ : ℝ≥0 → Ω₂ → ℝ} (h₁ : IsPreBrownianReal β₁ P₁) (h₂ : IsPreBrownianReal β₂ P₂)
    (m₁ : ∀ t, Measurable (β₁ t)) (m₂ : ∀ t, Measurable (β₂ t)) :
    P₁.map (fun ω t => β₁ t ω) = P₂.map (fun ω t => β₂ t ω) := by
  have a₁ : AEMeasurable (fun ω t => β₁ t ω) P₁ := (Measurable.of_eval m₁).aemeasurable
  have a₂ : AEMeasurable (fun ω t => β₂ t ω) P₂ := (Measurable.of_eval m₂).aemeasurable
  have e : ∀ I : Finset ℝ≥0, P₁.map (fun ω => I.restrict (β₁ · ω))
      = P₂.map (fun ω => I.restrict (β₂ · ω)) := fun I =>
    (h₁.hasLaw I).map_eq.trans (h₂.hasLaw I).map_eq.symm
  have l₁ := isProjectiveLimit_map a₁
  rw [show (fun I : Finset ℝ≥0 => P₁.map (fun ω => I.restrict (β₁ · ω)))
    = fun I => P₂.map (fun ω => I.restrict (β₂ · ω)) from funext e] at l₁
  exact l₁.unique (isProjectiveLimit_map a₂)

/-- Some pair of rational times closer than `δ`, before `R`, where the path moves more than `ε`. -/
def Osc (R δ ε : ℝ) : Set (ℝ≥0 → ℝ) :=
  {x | ∃ q q' : ℚ≥0, ((q : ℝ≥0) : ℝ) < R ∧ ((q' : ℝ≥0) : ℝ) < R ∧
    |((q : ℝ≥0) : ℝ) - ((q' : ℝ≥0) : ℝ)| < δ ∧ ε < |x q - x q'|}

theorem measurableSet_Osc (R δ ε : ℝ) : MeasurableSet (Osc R δ ε) := by
  have e : Osc R δ ε = ⋃ q : ℚ≥0, ⋃ q' : ℚ≥0, {x : ℝ≥0 → ℝ | ((q : ℝ≥0) : ℝ) < R ∧
      ((q' : ℝ≥0) : ℝ) < R ∧ |((q : ℝ≥0) : ℝ) - ((q' : ℝ≥0) : ℝ)| < δ ∧ ε < |x q - x q'|} := by
    ext x
    simp [Osc]
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun q' => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ?_))
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _).sub
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _)))

/-- The path stays within `ε` of the line of slope `-v` at the rational times up to `1`. -/
def Tube (v ε : ℝ) : Set (ℝ≥0 → ℝ) :=
  {x | ∀ q : ℚ≥0, (q : ℝ≥0) ≤ 1 → |x q + v * ((q : ℝ≥0) : ℝ)| < ε}

theorem measurableSet_Tube (v ε : ℝ) : MeasurableSet (Tube v ε) := by
  have e : Tube v ε = ⋂ q : ℚ≥0, {x : ℝ≥0 → ℝ | (q : ℝ≥0) ≤ 1 →
      |x q + v * ((q : ℝ≥0) : ℝ)| < ε} := by
    ext x
    simp [Tube]
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ≥0) ≤ 1
  · simp only [hq, forall_const]
    exact measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_pi_apply _).add_const _)) measurable_const
  · simp [hq]

/-- A Brownian motion with all the pointwise properties. -/
theorem exists_brownian : ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
    (B : ℝ≥0 → Ω₀ → ℝ), IsProbabilityMeasure P₀ ∧ (∀ t, Measurable (B t)) ∧
      (∀ ω, Continuous (B · ω)) ∧ IsBrownianReal B P₀ := by
  obtain ⟨Ω₀, m₀, P₀, B₀, hP₀, hB₀⟩ := QuantumZipper.brownianMotionExists
  obtain ⟨B, hBm, hBc, -, hB, -⟩ := QuantumZipper.RS.exists_good_version0 hB₀
  exact ⟨Ω₀, m₀, P₀, B, hP₀, hBm, hBc, hB⟩

theorem tendsto_Osc {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B : ℝ≥0 → Ω₀ → ℝ} (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => P₀ ((fun ω t => B t ω) ⁻¹' Osc R (1 / (m + 1)) ε)) atTop (𝓝 0) := by
  set A : ℕ → Set Ω₀ := fun m => (fun ω t => B t ω) ⁻¹' Osc R (1 / (m + 1)) ε with hA
  have hanti : Antitone A := by
    rintro a b hab ω ⟨q, q', h1, h2, h3, h4⟩
    refine ⟨q, q', h1, h2, h3.trans_le ?_, h4⟩
    gcongr
  have hm : ∀ m, MeasurableSet (A m) := fun m =>
    (Measurable.of_eval hBm) (measurableSet_Osc _ _ _)
  have hempty : ⋂ m, A m = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R.toNNReal)).uniformContinuousOn_of_continuous
      (hBc ω).continuousOn
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hd
    obtain ⟨q, q', h1, h2, h3, h4⟩ := mem_iInter.1 hω m
    have mem : ∀ p : ℚ≥0, ((p : ℝ≥0) : ℝ) < R → (p : ℝ≥0) ∈ Icc (0 : ℝ≥0) R.toNNReal :=
      fun p hp => ⟨zero_le, by
        rw [← NNReal.coe_le_coe]; exact hp.le.trans (Real.le_coe_toNNReal R)⟩
    have := hd' _ (mem q h1) _ (mem q' h2) (by
      rw [NNReal.dist_eq]; exact h3.trans hm')
    rw [Real.dist_eq] at this
    exact lt_asymm this h4
  have := tendsto_measure_iInter_atTop (μ := P₀) (fun m => (hm m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at this
  exact this

theorem le_of_rat {g : ℝ≥0 → ℝ} (hg : Continuous g) {c : ℝ}
    (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ 1 → g q ≤ c) {x : ℝ≥0} (hx : x ≤ 1) : g x ≤ c := by
  have hlim : Tendsto (fun m : ℕ => (⌊(x : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ≥0) / ((m : ℝ≥0) + 1)) atTop
      (𝓝 x) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) x.coe_nonneg).comp h1).congr fun m => ?_
    simp only [Function.comp_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one]
  refine le_of_tendsto ((hg.tendsto x).comp hlim) (Eventually.of_forall fun m => ?_)
  have e : (⌊(x : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ≥0) / ((m : ℝ≥0) + 1)
      = (((⌊(x : ℝ) * ((m : ℝ) + 1)⌋₊ : ℚ≥0) / ((m : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) := by
    push_cast
    rfl
  rw [Function.comp_apply, e]
  refine h _ ?_
  rw [← e, div_le_one (by positivity), ← NNReal.coe_le_coe]
  push_cast
  have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast hx
  calc (⌊(x : ℝ) * ((m : ℝ) + 1)⌋₊ : ℝ) ≤ (x : ℝ) * ((m : ℝ) + 1) :=
        Nat.floor_le (by positivity)
    _ ≤ 1 * ((m : ℝ) + 1) := by gcongr
    _ = (m : ℝ) + 1 := one_mul _

theorem denseRange_nnrat_prod :
    DenseRange fun p : ℚ≥0 × ℚ≥0 => ((p.1 : ℝ≥0), (p.2 : ℝ≥0)) := by
  have h1 : DenseRange fun q : ℚ≥0 => (q : ℝ≥0) := by
    refine Metric.denseRange_iff.2 fun x r hr => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (x : ℝ) < x + r by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (x.coe_nonneg.trans_lt hq1).le
    refine ⟨q.toNNRat, ?_⟩
    have ec : ((q.toNNRat : ℝ≥0) : ℝ) = (q : ℝ) := by
      have a1 : ((q.toNNRat : ℝ≥0) : ℝ) = (q.toNNRat : ℝ) := map_nnratCast NNReal.toRealHom _
      rw [a1, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq0]
    rw [NNReal.dist_eq, ec, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  exact h1.prodMap h1

end IGBlueprint.PrintedIV.EndClock
