import IGBlueprint.Lib.N21_1KernelBorelRel
import IGBlueprint.Lib.N21_1KernelBorelTest
import IGBlueprint.Lib.N21_1DiskKilledKernel

/-!
# Node 21.1, Fact 1: the radial law is a Borel function of the ordered word

For words of a fixed length, the pairs (live word, law passing the test `IsRadCode`) form a Borel set
in a standard Borel space, with exactly one law over each live word. By the Lusin–Souslin theorem the
law, hence its path marginal `radial q μ a`, is a Borel function of the live word. Killed words have
the explicit Dirac law.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1KernelBorel

open InteractingSLE.Sec2.Assembly (dyad)
open InteractingSLE.Exist.Param12 (wienerCode measurableSet_eq_measure measurable_prod_const
  measurable_coe_map measurableSet_ae_mem_section)
open IGBlueprint.Lib.N21_1Pair

variable {N : ℕ}

instance : StandardBorelSpace (ParamWord N) := by
  have : StandardBorelSpace (ℝ × ℝ × ℤ) := inferInstance
  have : StandardBorelSpace (Fin N → ℝ × ℝ × ℤ) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

theorem measurableSet_param_good (q μ : ℝ) :
    MeasurableSet {p : ParamWord N × RadialExperimentCode | goodPair q μ (paramWord N p.1) p.2} :=
  (measurableSet_setOfPred.2 (measurable_param_codeSolves q μ)).inter
    ((measurableSet_eq_fun ((measurable_pi_apply 0).comp
      (measurable_decodeAngle.comp measurable_snd.fst)) measurable_const).inter
    ((measurableSet_eq_fun (IGBlueprint.Lib.OneStrong.measurable_enc.comp
      (measurable_decodeAngle.comp measurable_snd.fst)) measurable_snd.fst).inter
    (measurableSet_eq_fun (measurable_encodeRadial.comp
      (measurable_decodeRadial.comp measurable_snd.snd)) measurable_snd.snd)))

/-- **The test is a Borel condition on the word and the law together.** -/
theorem measurableSet_isRadCode (q μ : ℝ) :
    MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      IsRadCode q μ (paramWord N p.1) (p.2 : Measure RadialExperimentCode)} := by
  have h1 := measurableSet_ae_mem_section (measurableSet_param_good (N := N) q μ)
  have h2 : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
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

/-- The live words. -/
def live (a : CircleWord) : Prop := a.ordered ∧ ¬a.killed

theorem measurableSet_live : MeasurableSet {a : CircleWord | live a} :=
  N21_1Parts.measurableSet_ordered.inter N21_1Parts.measurableSet_killed.compl

/-- On live words of length `N` the radial law pulls Borel sets back to Borel sets. -/
theorem measurableSet_radial_preimage {q : ℝ} (hq : 0 < q) (μ : ℝ) {A : Set (Measure Radial)}
    (hA : MeasurableSet A) :
    MeasurableSet {u : ParamWord N | live (paramWord N u) ∧ radial q μ (paramWord N u) ∈ A} := by
  let S : Set (ParamWord N × ProbabilityMeasure RadialExperimentCode) :=
    {p | live (paramWord N p.1)} ∩ {p | IsRadCode q μ (paramWord N p.1) (p.2 : Measure RadialExperimentCode)}
      ∩ {p | (p.2 : Measure RadialExperimentCode).map pairPath ∈ A}
  have hS : MeasurableSet S :=
    ((((measurable_paramWord N).comp measurable_fst) measurableSet_live).inter
      (measurableSet_isRadCode q μ)).inter
        (((measurable_coe_map measurable_pairPath).comp measurable_snd) hA)
  have hinj : InjOn Prod.fst S := by
    rintro ⟨u, ν⟩ h ⟨u', ν'⟩ h' (rfl : u = u')
    have hν : IsRadCode q μ (paramWord N u) (ν : Measure RadialExperimentCode) := h.1.2
    have hν' : IsRadCode q μ (paramWord N u) (ν' : Measure RadialExperimentCode) := h'.1.2
    have he : (ν : Measure RadialExperimentCode) = ν' := hν.unique hq hν'
    exact Prod.ext rfl (Subtype.ext he)
  have he : {u : ParamWord N | live (paramWord N u) ∧ radial q μ (paramWord N u) ∈ A} = Prod.fst '' S := by
    ext u
    constructor
    · rintro ⟨hl, hr⟩
      obtain ⟨ν, hν, h⟩ := exists_isRadCode (μ := μ) hq hl.1 hl.2
      refine ⟨(u, ⟨ν, hν⟩), ⟨⟨hl, h⟩, ?_⟩, rfl⟩
      change ν.map pairPath ∈ A
      rwa [← h.radial_eq hq]
    · rintro ⟨⟨u, ν⟩, h, rfl⟩
      have hν : IsRadCode q μ (paramWord N u) (ν : Measure RadialExperimentCode) := h.1.2
      refine ⟨h.1.1, ?_⟩
      change radial q μ (paramWord N u) ∈ A
      rw [hν.radial_eq hq]
      exact h.2
  rw [he]
  have : MeasurableSpace.CountablySeparated (ParamWord N) := by
    let := upgradeStandardBorel (ParamWord N)
    exact MeasurableSpace.countablySeparated_of_separatesPoints
  exact hS.image_of_measurable_injOn measurable_fst hinj

/-- The radial law, set to zero off the live words. -/
theorem measurable_liveRadial {q : ℝ} (hq : 0 < q) (μ : ℝ) :
    Measurable fun a : CircleWord => if live a then radial q μ a else 0 := by
  refine measurable_word_of_fixedLength fun N A hA => ?_
  have hl : MeasurableSet {u : ParamWord N | live (paramWord N u)} :=
    (measurable_paramWord N) measurableSet_live
  have he : (fun a : CircleWord => if live a then radial q μ a else 0) ∘ paramWord N ⁻¹' A =
      {u : ParamWord N | live (paramWord N u) ∧ radial q μ (paramWord N u) ∈ A} ∪
        ({u : ParamWord N | live (paramWord N u)}ᶜ ∩ {_u | (0 : Measure Radial) ∈ A}) := by
    ext u
    by_cases h : live (paramWord N u) <;> simp [h]
  rw [he]
  exact (measurableSet_radial_preimage hq μ hA).union (hl.compl.inter (MeasurableSet.const _))

/-- **Fact 1 of node 21.1.** The radial law is a Borel function of the ordered word. -/
theorem main (q : ℝ) (μ : ℝ) (hq : 0 < q) : N21_1Parts.RadialKernelBorel q μ := by
  refine ⟨fun a => if a.killed then Measure.dirac (killedRadial a) else
    if live a then radial q μ a else 0, ?_, fun a ha => ?_⟩
  · exact Measurable.ite N21_1Parts.measurableSet_killed
      (Measure.measurable_dirac.comp measurable_killedRadial) (measurable_liveRadial hq μ)
  · by_cases hk : a.killed
    · simp only [hk, ite_true]
      exact (radial_eq_dirac_of_killed hq ha hk).symm
    · simp only [hk, ite_false]
      exact ite_eq_left ⟨ha, hk⟩

end IGBlueprint.Lib.N21_1KernelBorel
