import InteractingSLE.Spec.Exist.Param12LimitGiry
import LQGMetric.Meas.UM
import MoT.S12NA

/-!
# 12.E3, part B: random measures as points of a standard Borel space, and sections of random sets

`Shl X`: a measure which is finite on balls, written as a sequence of masses and laws on the shells `n ≤ |x| < n + 1`. `dec`, `enc` are Borel.
`meas_sec`: the mass of a random set under a random measure (finite on compacts) is measurable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.S13R3

section
variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {A : Type} [MeasurableSpace A]

/-- **Sections.** The mass of a random set under a random measure which is finite on compact subsets of `U`. -/
theorem meas_sec {U : Set X} (hU : IsOpen U) {m : A → Measure X} (hm : Measurable m) (h : ∀ a, S12N.Loc U (m a)) {S : Set (X × A)}
    (hS : MeasurableSet S) : Measurable fun a => m a {x | (x, a) ∈ S} := by
  obtain ⟨K, hK, hKU, hKe⟩ := S12N.exhaust hU
  have hD : ∀ n, MeasurableSet (disjointed K n) := fun n => MeasurableSet.disjointed (fun i => (hK i).measurableSet) n
  have e : ∀ a, m a {x | (x, a) ∈ S} = ∑' n, (m a).restrict (disjointed K n) {x | (x, a) ∈ S} := by
    intro a
    have hs : MeasurableSet {x | (x, a) ∈ S} := measurable_prodMk_right hS
    have h1 : m a = (m a).restrict U := by
      refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
      exact (h a).1
    conv_lhs => rw [h1, ← hKe, ← iUnion_disjointed]
    rw [Measure.restrict_iUnion (disjoint_disjointed K) hD, Measure.sum_apply _ hs]
  simp only [e]
  refine Measurable.tsum fun n => ?_
  let κ : Kernel A X := ⟨fun a => (m a).restrict (disjointed K n), Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter (hD n))).comp hm⟩
  have hf : ∀ a, IsFiniteMeasure (κ a) := fun a => ⟨by
    show (m a).restrict (disjointed K n) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (disjointed_subset K n)).trans_lt ((h a).2 _ (hK n) (hKU n))⟩
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) (measurable_swap hS) hf

end

/-! ## Codes of measures -/

section
variable (X : Type) [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The code of a measure: for each shell a mass and a law. -/
abbrev Shl : Type := ℕ → ℝ≥0 × ProbabilityMeasure X

theorem std_shl [SecondCountableTopology X] : StandardBorelSpace (Shl X) := by
  have : StandardBorelSpace (ProbabilityMeasure X) := inferInstance
  infer_instance

variable {X}

/-- The shell `n ≤ |x| < n + 1`. -/
def shl (n : ℕ) : Set X := {x | ⌊‖x‖⌋₊ = n}

theorem meas_shl (n : ℕ) : MeasurableSet (shl n : Set X) := (Nat.measurable_floor.comp measurable_norm) (measurableSet_singleton n)

theorem shl_disj : Pairwise (Function.onFun Disjoint (shl : ℕ → Set X)) := fun i j h =>
  disjoint_left.2 fun x (hi : ⌊‖x‖⌋₊ = i) (hj : ⌊‖x‖⌋₊ = j) => h (hi.symm.trans hj)

theorem shl_union : ⋃ n, (shl n : Set X) = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌊‖x‖⌋₊, rfl⟩

theorem shl_sub (n : ℕ) : (shl n : Set X) ⊆ Metric.closedBall 0 (n + 1) := fun x (hx : ⌊‖x‖⌋₊ = n) => by
  rw [mem_closedBall_zero_iff]
  have := Nat.lt_floor_add_one ‖x‖
  rw [hx] at this; exact this.le

/-- The measure with a given code. -/
def dec (m : Shl X) : Measure X := Measure.sum fun n => (m n).1 • ((m n).2 : Measure X).restrict (shl n)

/-- The code of a measure. -/
def enc (μ : Measure X) : Shl X := fun n => ((μ (shl n)).toNNReal,
  if h : IsProbabilityMeasure ((μ (shl n))⁻¹ • μ.restrict (shl n)) then ⟨_, h⟩ else ⟨Measure.dirac 0, inferInstance⟩)

theorem dec_apply (m : Shl X) {s : Set X} (hs : MeasurableSet s) :
    dec m s = ∑' n, ((m n).1 : ℝ≥0∞) * ((m n).2 : Measure X) (s ∩ shl n) := by
  rw [dec, Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  rw [Measure.smul_apply, Measure.restrict_apply hs]; rfl

theorem measurable_dec : Measurable (dec : Shl X → Measure X) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [dec_apply _ hs]
  refine Measurable.tsum fun n => ?_
  have h1 : Measurable fun m : Shl X => m n := measurable_pi_apply n
  exact (measurable_coe_nnreal_ennreal.comp h1.fst).mul
    ((Measure.measurable_coe (hs.inter (meas_shl n))).comp (measurable_subtype_coe.comp h1.snd))

theorem dec_shl (m : Shl X) (n : ℕ) : dec m (shl n) < ⊤ := by
  rw [dec_apply _ (meas_shl n), tsum_eq_single n fun k hk => by
    rw [((shl_disj hk.symm).inter_eq : (shl n : Set X) ∩ shl k = ∅), measure_empty, mul_zero]]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

theorem fin_ball {μ : Measure X} (h : ∀ n, μ (shl n) < ⊤) (N : ℕ) : μ (Metric.closedBall 0 N) < ⊤ := by
  refine (measure_mono (t := ⋃ n ∈ Finset.range (N + 1), shl n) fun x hx => ?_).trans_lt
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun n _ => h n))
  rw [mem_closedBall_zero_iff] at hx
  simp only [mem_iUnion, Finset.mem_range]
  exact ⟨⌊‖x‖⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hx), rfl⟩

/-- A decoded measure is finite on compact sets. -/
theorem loc_dec (m : Shl X) : S12N.Loc univ (dec m) := by
  refine ⟨by simp, fun K hK _ => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge r
  exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hN))).trans_lt (fin_ball (dec_shl m) N)

theorem dec_enc {μ : Measure X} (h : ∀ n, μ (shl n) < ⊤) : dec (enc μ) = μ := by
  have e : ∀ n, (enc μ n).1 • ((enc μ n).2 : Measure X).restrict (shl n) = μ.restrict (shl n) := by
    intro n
    have hc : ((enc μ n).1 : ℝ≥0∞) = μ (shl n) := ENNReal.coe_toNNReal (h n).ne
    show ((enc μ n).1 : ℝ≥0∞) • ((enc μ n).2 : Measure X).restrict (shl n) = _
    rw [hc]
    by_cases h0 : μ (shl n) = 0
    · rw [h0, zero_smul, Measure.restrict_eq_zero.2 h0]
    · have hp : IsProbabilityMeasure ((μ (shl n))⁻¹ • μ.restrict (shl n)) := ⟨by
        rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 (h n).ne]⟩
      have e2 : ((enc μ n).2 : Measure X) = (μ (shl n))⁻¹ • μ.restrict (shl n) := by
        simp [enc, hp]
      rw [e2, Measure.restrict_smul, Measure.restrict_restrict (meas_shl n), inter_self, smul_smul,
        ENNReal.mul_inv_cancel h0 (h n).ne, one_smul]
  rw [dec]
  simp only [e]
  rw [← Measure.restrict_iUnion shl_disj meas_shl, shl_union, Measure.restrict_univ]

theorem measurable_enc : Measurable (enc : Measure X → Shl X) := by
  refine measurable_pi_iff.2 fun n => ?_
  have hc : ∀ s : Set X, MeasurableSet s → Measurable fun μ : Measure X => μ s := fun s hs => Measure.measurable_coe hs
  refine (hc _ (meas_shl n)).ennreal_toNNReal.prodMk ?_
  have h1 : Measurable fun μ : Measure X => (μ (shl n))⁻¹ • μ.restrict (shl n) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact (hc _ (meas_shl n)).inv.mul (hc _ (hs.inter (meas_shl n)))
  have h2 : MeasurableSet {μ : Measure X | IsProbabilityMeasure ((μ (shl n))⁻¹ • μ.restrict (shl n))} := by
    have e : {μ : Measure X | IsProbabilityMeasure ((μ (shl n))⁻¹ • μ.restrict (shl n))} =
        {μ | ((μ (shl n))⁻¹ • μ.restrict (shl n)) univ = 1} := by
      ext μ; exact ⟨fun h => h.1, fun h => ⟨h⟩⟩
    rw [e]; exact ((Measure.measurable_coe MeasurableSet.univ).comp h1) (measurableSet_singleton 1)
  suffices hs : Measurable fun μ : Measure X => (((enc μ n).2 : ProbabilityMeasure X) : Measure X) by
    rintro _ ⟨t, ht, rfl⟩; exact hs ht
  have e : (fun μ : Measure X => (((enc μ n).2 : ProbabilityMeasure X) : Measure X)) = fun μ =>
      if IsProbabilityMeasure ((μ (shl n))⁻¹ • μ.restrict (shl n)) then (μ (shl n))⁻¹ • μ.restrict (shl n) else Measure.dirac 0 := by
    funext μ
    by_cases h : IsProbabilityMeasure ((μ (shl n))⁻¹ • μ.restrict (shl n)) <;> simp [enc, h]
  rw [e]; exact Measurable.ite h2 h1 measurable_const

end

end MoT.S13R3
