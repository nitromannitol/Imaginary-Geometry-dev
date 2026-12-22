import IGBlueprint.Lib.N11_1FinGlue
import IGBlueprint.Lib.N11_1FinRat

/-! # Node 11.1: the density of one comparison and its factors -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinDefs

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff

variable {n : ℕ}

/-! ### Blocks of gates -/

/-- Keep the gates of `I`. -/
def keepI (I : Set (Fin n)) (y : Row n) : Row n := fun i => if i ∈ I then y i else 0

/-- Take the gates of `I` from the first and the others from the second. -/
def joinI (I : Set (Fin n)) (p : Row n × Row n) : Row n := fun i => if i ∈ I then p.1 i else p.2 i

theorem measurable_keepI (I : Set (Fin n)) : Measurable (keepI I) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i ∈ I
  · simpa [keepI, h] using measurable_pi_apply i
  · simp [keepI, h]

theorem measurable_joinI (I : Set (Fin n)) : Measurable (joinI I) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i ∈ I
  · have h1 : Measurable fun p : Row n × Row n => p.1 i := (measurable_pi_apply i).comp measurable_fst
    simpa [joinI, h] using h1
  · have h1 : Measurable fun p : Row n × Row n => p.2 i := (measurable_pi_apply i).comp measurable_snd
    simpa [joinI, h] using h1

theorem isProb_cutI (I : Set (Fin n)) (Q : Measure (Row n)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (cutI I Q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_keepI I).aemeasurable).2 inferInstance

theorem isProb_mix (I : Set (Fin n)) (Q Z : Measure (Row n)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Z] : IsProbabilityMeasure (mix I Q Z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_joinI I).aemeasurable).2 inferInstance

theorem mix_eq (I : Set (Fin n)) (Q Z : Measure (Row n)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Z] : mix I Q Z = ((cutI I Q).prod (cutI Iᶜ Z)).map (joinI I) := by
  show (Q.prod Z).map (joinI I) = ((Q.map (keepI I)).prod (Z.map (keepI Iᶜ))).map (joinI I)
  rw [Measure.map_prod_map _ _ (measurable_keepI I) (measurable_keepI Iᶜ),
    Measure.map_map (measurable_joinI I) ((measurable_keepI I).prodMap (measurable_keepI Iᶜ))]
  congr 1
  funext p i
  by_cases h : i ∈ I <;> simp [joinI, keepI, h]

theorem prod_eq (I : Set (Fin n)) (Q Z : Measure (Row n)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Z] :
    (cutI I Q).prod (cutI Iᶜ Z) = (mix I Q Z).map fun y => (keepI I y, keepI Iᶜ y) := by
  show (Q.map (keepI I)).prod (Z.map (keepI Iᶜ)) = ((Q.prod Z).map (joinI I)).map _
  rw [Measure.map_prod_map _ _ (measurable_keepI I) (measurable_keepI Iᶜ),
    Measure.map_map ((measurable_keepI I).prodMk (measurable_keepI Iᶜ)) (measurable_joinI I)]
  congr 1
  funext p
  refine Prod.ext ?_ ?_ <;> funext i <;> by_cases h : i ∈ I <;> simp [joinI, keepI, h]

/-- The affinity of two mixtures is the product of the affinities of the blocks. -/
theorem af_mix (I : Set (Fin n)) (Q Q' Z Z' : Measure (Row n)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Z] [IsProbabilityMeasure Q'] [IsProbabilityMeasure Z'] :
    af (mix I Q Z) (mix I Q' Z') = af (cutI I Q) (cutI I Q') * af (cutI Iᶜ Z) (cutI Iᶜ Z') := by
  have p1 := isProb_cutI I Q
  have p2 := isProb_cutI I Q'
  have p3 := isProb_cutI Iᶜ Z
  have p4 := isProb_cutI Iᶜ Z'
  unfold af
  rw [← ENNReal.toReal_mul, ← aff_prod]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [prod_eq I Q Z, prod_eq I Q' Z']
    exact aff_map ((measurable_keepI I).prodMk (measurable_keepI Iᶜ))
  · rw [mix_eq I Q Z, mix_eq I Q' Z']
    exact aff_map (measurable_joinI I)

/-! ### One comparison -/

/-- The record `e` with the logarithm `x` of the density: the ratio of two affinities. -/
def Fac (k : ℝ) (C : Comparison n) (e : Curve) (x : ℝ) : Prop :=
  ∃ Q Z : Bool → Measure (Row n), (∀ t, Ended k (C.A t) e (Q t)) ∧
    (∀ t, Ended k (C.A t) (Curve.const (pt 0)) (Z t)) ∧
    af (Z true) (Q false) = Real.exp (x / 2) * af (Z false) (Q true)

/-- The remaining statements about the two experiments. -/
structure Parts : Prop where
  start : Start
  one : PhaseOne
  step : Step
  fin : Finish
  cap : CapDensity
  read : Readout

theorem exists_ratio (H : Parts) {k δ B : ℝ} {N : ℕ} (hk : ordinary k) (hδ : 0 < δ)
    {C : Comparison n} (hC : C.valid N B δ) : ∃ (g : Curve → ℝ) (ok : Set Curve),
      logDensity (C.law k true) (C.law k false) g ∧ MeasurableSet ok ∧
      (∀ᵐ c ∂C.law k false, c ∈ ok) ∧ ∀ c ∈ ok, Fac k C c (g c) := by
  obtain ⟨D, hD, h1, h2⟩ := exchange H.start H.one H.step H.fin H.cap H.read hk hδ hC
  have hv := hC.2.2.2.1
  obtain ⟨-, -, b0, Q0, i0, d0, f0⟩ := H.read k δ B n N hk hδ (C.A false) C.S (hv false) hC.1
  obtain ⟨-, -, b1, Q1, i1, d1, f1⟩ := H.read k δ B n N hk hδ (C.A true) C.S (hv true) hC.1
  have fin : ∀ t, IsFiniteMeasure ((C.A t).records k C.S) := fun t => by
    have := N11_1FinDefs.isProb_coupled hk.1 (hv t).1.1.1
    have : IsProbabilityMeasure (chordal k (C.A t).d.w) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (hv t).1.1.1
    unfold Partition.records
    infer_instance
  have f' := fin false
  have f'' := fin true
  rw [d0, d1] at h2
  obtain ⟨r1, r2, r3⟩ := ratio hD h2
  set r : Curve → ℝ≥0∞ := fun e => ∫⁻ y, D y ∂Q0 e with hr
  have hac : (C.A true).records k C.S ≪ (C.A false).records k C.S := by
    rw [r2]; exact withDensity_absolutelyContinuous _ _
  have hac' : (C.A false).records k C.S ≪ (C.A true).records k C.S := by
    rw [r2]
    exact withDensity_absolutelyContinuous' r1.aemeasurable (r3.mono fun e he => he.1)
  have hall : ∀ᵐ e ∂(C.A false).records k C.S, Fac k C e (Real.log (r e).toReal) := by
    filter_upwards [r3, f0, hac'.ae_le f1] with e he hf0 hf1
    refine ⟨fun t => cond t (Q1 e) (Q0 e), fun t => cond t (initial k (C.A true))
      (initial k (C.A false)), fun t => by cases t <;> assumption,
      fun t => by cases t <;> assumption, ?_⟩
    have h0 : (r e).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.2 ⟨he.1, he.2.1⟩
    have h3 := aff_tilt hD h0 h1 (by rw [ENNReal.coe_toNNReal he.2.1]; exact he.2.2)
    show af (initial k (C.A true)) (Q0 e) = _ * af (initial k (C.A false)) (Q1 e)
    unfold af
    rw [h3, ENNReal.toReal_mul]
    congr 1
    have h4 : 0 < (r e).toReal := ENNReal.toReal_pos he.1 he.2.1
    rw [ENNReal.coe_toReal, Real.coe_sqrt, Real.exp_half, Real.exp_log h4]
    rfl
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_measurable_superset_of_null hall
  have hle : C.law k false ≪ (C.A false).records k C.S := Measure.restrict_le_self.absolutelyContinuous
  refine ⟨fun e => Real.log (r e).toReal, sᶜ, ⟨Real.measurable_log.comp r1.ennreal_toReal,
    ⟨hac.restrict _, hac'.restrict _⟩, ?_⟩, hs2.compl, ?_, fun c hc => ?_⟩
  · unfold Comparison.law weight
    rw [r2, restrict_withDensity hC.2.1]
    refine withDensity_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [r3] with e he
    show r e = ENNReal.ofReal (Real.exp (Real.log (r e).toReal))
    rw [Real.exp_log (ENNReal.toReal_pos he.1 he.2.1), ENNReal.ofReal_toReal he.2.1]
  · exact hle.ae_le (measure_eq_zero_iff_ae_notMem.1 hs3)
  · by_contra h
    exact hc (hs1 h)

end IGBlueprint.Lib.N11_1FinDefs
