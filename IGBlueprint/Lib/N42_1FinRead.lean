import IGBlueprint.Lib.N42_1FinCond
import IGBlueprint.DiskMean

/-!
# Node 42.1: the completed σ-algebra read by an observation

`readSigma P F` is the σ-algebra of the measurable events equal, up to a null set, to an event of the
observation `F`. It contains the null sets (`readSigma_null`), only depends on `F` up to null sets
(`readSigma_congr`), and gives the same conditional expectations as `σ(F)` (`condExp_readSigma`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω}

theorem readSigma_le (F : Ω → X) : readSigma P F ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

theorem mem_readSigma {F : Ω → X} {A : Set Ω} :
    MeasurableSet[readSigma P F] A ↔ MeasurableSet A ∧ Known P (observed F) A := by
  refine ⟨fun h => ⟨readSigma_le F A h, ?_⟩, fun h => MeasurableSpace.measurableSet_generateFrom h⟩
  refine MeasurableSpace.generateFrom_induction {A | MeasurableSet A ∧ Known P (observed F) A}
    (fun t _ => Known P (observed F) t) (fun _ h _ => h.2) ?_ ?_ ?_ A h
  · exact ⟨∅, @MeasurableSet.empty Ω (observed F), ae_of_all _ fun _ => Iff.rfl⟩
  · intro t ht hk
    obtain ⟨u, hu, h⟩ := hk
    exact ⟨uᶜ, hu.compl, h.mono fun _ hh => not_congr hh⟩
  · intro f hf hk
    choose u hu h using hk
    refine ⟨⋃ n, u n, @MeasurableSet.iUnion _ _ (observed F) _ _ hu, ?_⟩
    filter_upwards [ae_all_iff.2 h] with ω hω
    simp only [mem_iUnion]
    exact exists_congr hω

theorem readSigma_null {F : Ω → X} (N : Set Ω) (hN : MeasurableSet N) (h0 : P N = 0) :
    MeasurableSet[readSigma P F] N :=
  mem_readSigma.2 ⟨hN, ∅, @MeasurableSet.empty Ω (observed F), by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    simp [hω]⟩

/-- A measurable map that is, up to a null set, a function of the observation is known. -/
theorem measurable_readSigma_of {F : Ω → X} {G : Ω → Y} {f : X → Y} (hf : Measurable f)
    (hG : Measurable G) (h : ∀ᵐ ω ∂P, G ω = f (F ω)) : Measurable[readSigma P F] G := by
  intro B hB
  refine mem_readSigma.2 ⟨hG hB, (fun ω => f (F ω)) ⁻¹' B, ⟨f ⁻¹' B, hf hB, rfl⟩, ?_⟩
  filter_upwards [h] with ω hω
  simp only [mem_preimage, hω]

theorem observed_le_readSigma {F : Ω → X} (hF : Measurable F) : observed F ≤ readSigma P F := by
  rintro _ ⟨B, hB, rfl⟩
  exact mem_readSigma.2 ⟨hF hB, _, ⟨B, hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩

/-- An observation that is, up to a null set, a function of another one reads less. -/
theorem readSigma_mono_of {F : Ω → X} {G : Ω → Y} {f : X → Y} (hf : Measurable f)
    (h : ∀ᵐ ω ∂P, G ω = f (F ω)) : readSigma P G ≤ readSigma P F := by
  intro A hA
  obtain ⟨hAm, _, ⟨B, hB, rfl⟩, hAB⟩ := mem_readSigma.1 hA
  refine mem_readSigma.2 ⟨hAm, (fun ω => f (F ω)) ⁻¹' B, ⟨f ⁻¹' B, hf hB, rfl⟩, ?_⟩
  filter_upwards [hAB, h] with ω h1 h2
  rw [h1, mem_preimage, mem_preimage, h2]

theorem readSigma_congr {F G : Ω → X} (h : ∀ᵐ ω ∂P, F ω = G ω) : readSigma P F = readSigma P G :=
  le_antisymm (readSigma_mono_of measurable_id h)
    (readSigma_mono_of measurable_id (h.mono fun _ h => h.symm))

/-- **The completed σ-algebra gives the same conditional expectations.** -/
theorem condExp_readSigma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure P] {F : Ω → X} (hF : Measurable F) {f : Ω → E} (hf : Integrable f P) :
    P[f | readSigma P F] =ᵐ[P] P[f | observed F] := by
  have hle : observed F ≤ mΩ := hF.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq (readSigma_le F) hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨hsm, t, ht, hst⟩ := mem_readSigma.1 hs
    have e : s =ᵐ[P] t := hst.mono fun _ h => propext h
    rw [setIntegral_congr_set e, setIntegral_congr_set e, setIntegral_condExp hle hf ht]
  · exact (stronglyMeasurable_condExp.mono (observed_le_readSigma hF)).aestronglyMeasurable

/-- A real function known for the completed σ-algebra is, up to a null set, a function of the
observation. -/
theorem aesm_observed [IsFiniteMeasure P] {F : Ω → X} (hF : Measurable F) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[readSigma P F] f P) : AEStronglyMeasurable[observed F] f P := by
  have hle : observed F ≤ mΩ := hF.comap_le
  have ha : AEStronglyMeasurable[readSigma P F] (fun ω => Real.arctan (f ω)) P :=
    Real.continuous_arctan.comp_aestronglyMeasurable hf
  have hi : Integrable (fun ω => Real.arctan (f ω)) P :=
    Integrable.of_bound (ha.mono (readSigma_le F)) (Real.pi / 2) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (f ω)], (Real.arctan_lt_pi_div_two _).le⟩)
  have h1 := condExp_of_aestronglyMeasurable' (readSigma_le F) ha hi
  have h2 := (condExp_readSigma hF hi).symm.trans h1
  refine ⟨fun ω => Real.tan ((P[fun ω => Real.arctan (f ω) | observed F]) ω), ?_, ?_⟩
  · exact (measurable_tan.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable
  · filter_upwards [h2] with ω hω
    rw [hω, Real.tan_arctan]
where
  measurable_tan : Measurable Real.tan := by
    have e : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [e]
    exact Real.measurable_sin.div Real.measurable_cos

/-- The factorization of a known real function through the observation. -/
theorem exists_factor [IsFiniteMeasure P] {F : Ω → X} (hF : Measurable F) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[readSigma P F] f P) :
    ∃ g : X → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, f ω = g (F ω) := by
  obtain ⟨g, hg, hfg⟩ := aesm_observed hF hf
  obtain ⟨g', hg', rfl⟩ := hg.measurable.exists_eq_measurable_comp
  exact ⟨g', hg', hfg⟩

end IGBlueprint.Lib.N42_1Fin
