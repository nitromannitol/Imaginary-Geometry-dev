import IGBlueprint.Lib.N21_1KernelBorel
import IGBlueprint.Lib.N21_1PartsRead

/-!
# The radial law is a Borel function of the variance, the drift and the word

`N21_1KernelBorel.main` gives this in the word at a fixed `(q, μ)`. Here the two numbers vary too.
A solution for `(q, μ)` with noise `B` is a solution for `(1, 0)` with noise `√q B + q μ t`
(`codeSolves_absorb`), so the Borel test for the solutions follows from the one at `(1, 0)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RepDisk

open InteractingSLE.Sec2.Assembly (dyad enc)
open InteractingSLE.Exist.Param12 (wienerCode measurableSet_eq_measure measurable_prod_const
  measurable_coe_map measurableSet_ae_mem_section)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_1KernelBorel

/-- Variance and drift moved into the noise code. -/
def absorb (x : ℝ × ℝ) (c : RadialExperimentCode) : RadialExperimentCode :=
  (enc fun t : ℝ≥0 => Real.sqrt x.1 * decodeAngle c.1 t + x.1*x.2*t, c.2)

theorem codeSolves_absorb (x : ℝ × ℝ) (a : CircleWord) (c : RadialExperimentCode) :
    codeSolves x.1 x.2 a c ↔ codeSolves 1 0 a (absorb x c) := by
  have hc : Continuous fun t : ℝ≥0 => Real.sqrt x.1 * decodeAngle c.1 t + x.1*x.2*t :=
    ((continuous_decodeAngle c.1).const_mul _).add (NNReal.continuous_coe.const_mul _)
  rw [codeSolves_iff, codeSolves_iff]
  simp only [absorb, decodeAngle_enc hc, Radial.solves, Real.sqrt_one, one_mul, mul_zero, zero_mul,
    add_zero, add_assoc]

theorem measurable_absorb :
    Measurable fun p : (ℝ × ℝ) × RadialExperimentCode => absorb p.1 p.2 := by
  refine Measurable.prodMk ?_ measurable_snd.snd
  refine measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k => ?_
  have hd : Measurable fun p : (ℝ × ℝ) × RadialExperimentCode => decodeAngle p.2.1 (dyad n k) :=
    measurable_decodeAngle_eval.comp (measurable_snd.fst.prodMk measurable_const)
  exact ((Real.continuous_sqrt.measurable.comp measurable_fst.fst).mul hd).add
    ((measurable_fst.fst.mul measurable_fst.snd).mul_const _)

variable {N : ℕ}

theorem measurableSet_good :
    MeasurableSet {p : (ParamWord N × (ℝ × ℝ)) × RadialExperimentCode |
      goodPair p.1.2.1 p.1.2.2 (paramWord N p.1.1) p.2} := by
  have hs : MeasurableSet {p : (ParamWord N × (ℝ × ℝ)) × RadialExperimentCode |
      codeSolves p.1.2.1 p.1.2.2 (paramWord N p.1.1) p.2} := by
    simp only [codeSolves_absorb]
    exact measurableSet_setOfPred.2 ((measurable_param_codeSolves 1 0).comp
      (measurable_fst.fst.prodMk (measurable_absorb.comp (measurable_fst.snd.prodMk measurable_snd))))
  exact hs.inter
    ((measurableSet_eq_fun ((measurable_pi_apply 0).comp
      (measurable_decodeAngle.comp measurable_snd.fst)) measurable_const).inter
    ((measurableSet_eq_fun (IGBlueprint.Lib.OneStrong.measurable_enc.comp
      (measurable_decodeAngle.comp measurable_snd.fst)) measurable_snd.fst).inter
    (measurableSet_eq_fun (measurable_encodeRadial.comp
      (measurable_decodeRadial.comp measurable_snd.snd)) measurable_snd.snd)))

/-- The test is a Borel condition on the word, the two numbers and the law together. -/
theorem measurableSet_radCode :
    MeasurableSet {p : (ParamWord N × (ℝ × ℝ)) × ProbabilityMeasure RadialExperimentCode |
      IsRadCode p.1.2.1 p.1.2.2 (paramWord N p.1.1) (p.2 : Measure RadialExperimentCode)} := by
  have h1 := measurableSet_ae_mem_section (measurableSet_good (N := N))
  have h2 : MeasurableSet {p : (ParamWord N × (ℝ × ℝ)) × ProbabilityMeasure RadialExperimentCode |
      (p.2 : Measure RadialExperimentCode).map Prod.fst = wienerCode} :=
    measurableSet_eq_measure ((measurable_coe_map measurable_fst).comp measurable_snd)
      measurable_const fun p => inferInstance
  refine h1.inter (h2.inter (measurableSet_setOfPred.2 (Measurable.forall fun n =>
    Measurable.forall fun k => Measurable.forall fun n' => Measurable.forall fun k' =>
      Measurable.forall fun _ => measurableSet_setOfPred.1 ?_)))
  exact measurableSet_eq_measure
    ((measurable_coe_map ((measurable_stopPair _).prodMk
      ((measurable_pairNoise _).sub (measurable_pairNoise _)))).comp measurable_snd)
    ((measurable_prod_const _).comp ((measurable_coe_map (measurable_stopPair _)).comp measurable_snd))
    fun p => inferInstance

/-- On live words of length `N` the radial law pulls Borel sets back to Borel sets. -/
theorem measurableSet_radial_preimage' {A : Set (Measure Radial)} (hA : MeasurableSet A) :
    MeasurableSet {u : ParamWord N × (ℝ × ℝ) | (0 < u.2.1 ∧ live (paramWord N u.1)) ∧
      radial u.2.1 u.2.2 (paramWord N u.1) ∈ A} := by
  let S : Set ((ParamWord N × (ℝ × ℝ)) × ProbabilityMeasure RadialExperimentCode) :=
    {p | 0 < p.1.2.1 ∧ live (paramWord N p.1.1)} ∩
      {p | IsRadCode p.1.2.1 p.1.2.2 (paramWord N p.1.1) (p.2 : Measure RadialExperimentCode)}
      ∩ {p | (p.2 : Measure RadialExperimentCode).map pairPath ∈ A}
  have hS : MeasurableSet S :=
    (((measurableSet_lt measurable_const measurable_fst.snd.fst).inter
      (((measurable_paramWord N).comp measurable_fst.fst) measurableSet_live)).inter
      measurableSet_radCode).inter
        (((measurable_coe_map measurable_pairPath).comp measurable_snd) hA)
  have hinj : InjOn Prod.fst S := by
    rintro ⟨u, ν⟩ h ⟨u', ν'⟩ h' (rfl : u = u')
    have hν : IsRadCode u.2.1 u.2.2 (paramWord N u.1) (ν : Measure RadialExperimentCode) := h.1.2
    have hν' : IsRadCode u.2.1 u.2.2 (paramWord N u.1) (ν' : Measure RadialExperimentCode) := h'.1.2
    have he : (ν : Measure RadialExperimentCode) = ν' := hν.unique h.1.1.1 hν'
    exact Prod.ext rfl (Subtype.ext he)
  have he : {u : ParamWord N × (ℝ × ℝ) | (0 < u.2.1 ∧ live (paramWord N u.1)) ∧
      radial u.2.1 u.2.2 (paramWord N u.1) ∈ A} = Prod.fst '' S := by
    ext u
    constructor
    · rintro ⟨⟨hq, hl⟩, hr⟩
      obtain ⟨ν, hν, h⟩ := exists_isRadCode (μ := u.2.2) hq hl.1 hl.2
      refine ⟨(u, ⟨ν, hν⟩), ⟨⟨⟨hq, hl⟩, h⟩, ?_⟩, rfl⟩
      change ν.map pairPath ∈ A
      rwa [← h.radial_eq hq]
    · rintro ⟨⟨u, ν⟩, h, rfl⟩
      have hν : IsRadCode u.2.1 u.2.2 (paramWord N u.1) (ν : Measure RadialExperimentCode) := h.1.2
      refine ⟨h.1.1, ?_⟩
      change radial u.2.1 u.2.2 (paramWord N u.1) ∈ A
      rw [hν.radial_eq h.1.1.1]
      exact h.2
  rw [he]
  have : MeasurableSpace.CountablySeparated (ParamWord N × (ℝ × ℝ)) := by
    let := upgradeStandardBorel (ParamWord N × (ℝ × ℝ))
    exact MeasurableSpace.countablySeparated_of_separatesPoints
  exact hS.image_of_measurable_injOn measurable_fst hinj

/-- The words and numbers on which the radial law is read. -/
def liveSet : Set (CircleWord × (ℝ × ℝ)) := {x | 0 < x.2.1 ∧ live x.1}

theorem measurableSet_liveSet : MeasurableSet liveSet :=
  (measurableSet_lt measurable_const measurable_snd.fst).inter (measurable_fst measurableSet_live)

/-- **The radial law is Borel in the word, the variance and the drift together.** -/
theorem measurable_radial :
    Measurable fun x : CircleWord × (ℝ × ℝ) => if x ∈ liveSet then radial x.2.1 x.2.2 x.1 else 0 := by
  refine N21_1Parts.measurable_word_prod fun N A hA => ?_
  have hl : MeasurableSet {u : ParamWord N × (ℝ × ℝ) | 0 < u.2.1 ∧ live (paramWord N u.1)} :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      (((measurable_paramWord N).comp measurable_fst) measurableSet_live)
  have he : (fun p : ParamWord N × (ℝ × ℝ) => if (paramWord N p.1, p.2) ∈ liveSet then
        radial p.2.1 p.2.2 (paramWord N p.1) else 0) ⁻¹' A =
      {u : ParamWord N × (ℝ × ℝ) | (0 < u.2.1 ∧ live (paramWord N u.1)) ∧
        radial u.2.1 u.2.2 (paramWord N u.1) ∈ A} ∪
        ({u : ParamWord N × (ℝ × ℝ) | 0 < u.2.1 ∧ live (paramWord N u.1)}ᶜ ∩
          {_u | (0 : Measure Radial) ∈ A}) := by
    ext u
    have hm : (paramWord N u.1, u.2) ∈ liveSet ↔ 0 < u.2.1 ∧ live (paramWord N u.1) := Iff.rfl
    by_cases h : 0 < u.2.1 ∧ live (paramWord N u.1) <;>
      simp only [mem_preimage, hm, h, ite_true, ite_false, mem_union, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq, true_and, false_and, not_true, not_false_iff, or_false, false_or]
  rw [he]
  exact (measurableSet_radial_preimage' hA).union (hl.compl.inter (MeasurableSet.const _))

end IGBlueprint.Lib.RepDisk
