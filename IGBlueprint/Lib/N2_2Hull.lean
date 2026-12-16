import IGBlueprint.Lib.N2_2Trace
import InteractingSLE.Spec.Sec7.LocalExtGLocal
import InteractingSLE.Spec.Coupling.Locality11Hull

/-!
# Node 2.2, item 6: the hull at a driving stop is a local set with the stopped record

For a stop `τ < ζ` of the driving filtration, with `G` the stopped σ-algebra and `K = K_τ` the hull:

* the hull is a local set (the optional hull clause of the coupling) with a version measurable from `G` to the
  hitting σ-algebra (`exists_hull_version`: its avoidance events are events of `G` up to null sets,
  `Coupling.exists_hittingVersion_hull`, and `G` contains the null modifications of its events);
* Leo's germ route (`LocalSets.isLocalSet_tfae`, `LocalExt.condExp_germ_history_eq`) gives a germ-measurable
  harmonic `h₁` with the conditional zero-boundary law given the germ, unchanged by adding `G`; the tower property
  down to `G ⊔ σ(h₁ + m)` gives `HLocal P G h K` (`hLocal_hull`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

section Stop

variable (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
  {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)

include hC hτζ

/-- **A version of the hull measurable at the stop, local.** -/
theorem exists_hull_version :
    ∃ A : Ω → Set ℂ, Measurable[hτ.measurableSpace, hittingSigma] A ∧
      (A =ᵐ[P] fun ω => (X ω).toDrive.hull (τ ω).toNNReal) ∧ IsLocalSet A h P := by
  obtain ⟨hX, hker⟩ := hC.2.1.2.2.2
  have hτ' : IsStoppingTime (drivingFiltration P hX) τ := hτ
  have hloc := (hker τ hτ' hτζ).1
  obtain ⟨A, hA, hAK, hlocA⟩ := WholeField.IsLocalSet.exists_measurable_version hloc hC.2.1.2.1
  have hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => (X ω).W t) {t | (t : ℝ≥0∞) < (X ω).life} ∧
      (X ω).W 0 = 0 := by
    filter_upwards [N2_2FieldB.ae_path hC] with ω hω using ⟨hω.2.1, hω.2.2⟩
  obtain ⟨A₂, -, hA₂K, havoid⟩ := Coupling.exists_hittingVersion_hull hX hpath hτ' hτζ
  refine ⟨A, ?_, hAK, hlocA⟩
  refine @measurable_generateFrom _ _ hτ.measurableSpace _ _ ?_
  rintro _ ⟨U, hU, hUH, rfl⟩
  obtain ⟨E', hE'm, hE'⟩ := havoid U hU hUH
  have hmeas : MeasurableSet (A ⁻¹' {T : Set ℂ | (T ∩ U).Nonempty}) :=
    hA (MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩)
  refine Coupling.measurableSet_stopped_of_ae_eq hτ' hmeas hE'm.compl ?_
  filter_upwards [hAK, hA₂K, hE'] with ω h1 h2 h3
  have h3' : Disjoint (A₂ ω) U ↔ ω ∈ E' := Iff.of_eq h3
  have h12 : A ω = A₂ ω := by rw [h1, h2]
  show ((A ω ∩ U).Nonempty) = (ω ∈ E'ᶜ)
  rw [h12, mem_compl_iff, ← h3', ← not_disjoint_iff_nonempty_inter]

/-- **The hull is a hitting-local set with the stopped σ-algebra as record.** -/
theorem hLocal_hull (hq : 0 < q) :
    HLocal P hτ.measurableSpace h (fun ω => (X ω).toDrive.hull (τ ω).toNNReal) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨hX, hker⟩ := hC.2.1.2.2.2
  have hτ' : IsStoppingTime (drivingFiltration P hX) τ := hτ
  obtain ⟨A, hAτ, hAK, hlocA⟩ := exists_hull_version hC r hτ hτζ
  have hle := stop_le hτ
  have hA : Measurable[mΩ, hittingSigma] A := hAτ.mono hle le_rfl
  have hu₀ := mean_ext w q
  have hT := WholeField.isHarmonicDistOn_smoothDist hu₀.1
  have hloc0 : IsLocalSet A (WholeField.centredField h (w.mean q)) P := WholeField.IsLocalSet.sub_dist hlocA hT
  have hAc := hloc0.2.1
  have hh0 := WholeField.isZeroBoundaryGFF_centredField hC.2.1 hu₀
  have hh0m := WholeField.measurable_centredField hC.2.1.2.1 (w.mean q)
  obtain ⟨h₁, hh₁, hharm, hcond⟩ := ((LocalSets.isLocalSet_tfae hh0 hA hAc).out 4 3).1 hloc0
  have hG := LocalSets.germSigma_le hA hh0m
  set h₁' : Ω → HField := fun ω => h₁ ω + meanD w q with hh₁'def
  have hh₁' : Measurable[LocalSets.germSigma A (WholeField.centredField h (w.mean q))] h₁' :=
    (measurable_add_distOnConst _).comp hh₁
  refine ⟨Coupling.IsLocalSet.congr_set hlocA hAK.symm, fun C hCm => ⟨A ⁻¹' C, hAτ hCm, ?_⟩,
    h₁', hh₁'.mono hG le_rfl, ?_, fun φ => ?_⟩
  · filter_upwards [hAK] with ω hω
    simp only [mem_preimage, hω]
  · filter_upwards [hharm, hAc, hAK] with ω h1 h2 h3
    have e : IGBlueprint.H \ (X ω).toDrive.hull (τ ω).toNNReal = QuantumZipper.H \ A ω := by
      rw [h3]; rfl
    rw [e]
    exact Coupling.IsHarmonicDistOn.add' h2.2 h1 (LocalSets.IsHarmonicDistOn.mono hT sdiff_subset)
  · -- the conditional law given the stopped σ-algebra and the harmonic part
    set F : Ω → ℂ := fun ω =>
      cexp (I * ((WholeField.centredField h (w.mean q) ω - h₁ ω) φ : ℂ)) with hFdef
    have eF : (fun ω => cexp (I * ((h ω - h₁' ω) φ : ℂ))) = F := by
      funext ω
      have : h ω - h₁' ω = WholeField.centredField h (w.mean q) ω - h₁ ω := by
        simp only [hh₁'def, WholeField.centredField]
        abel
      rw [hFdef, this]
    rw [eF]
    have h12 : (hτ.measurableSpace ⊔ observed h₁') ≤ (LocalSets.germSigma A (WholeField.centredField h (w.mean q)) ⊔ hτ'.measurableSpace) := sup_le le_sup_right (hh₁'.comap_le.trans le_sup_left)
    have h2le : (LocalSets.germSigma A (WholeField.centredField h (w.mean q)) ⊔ hτ'.measurableSpace) ≤ mΩ := sup_le hG hle
    have hY := LocalExt.condExp_germ_history_eq hC.2.1 hq hu₀ hX hτ' hτζ hA hAK hAc hh₁ hcond φ
    set g : Ω → ℂ := fun ω => ((Real.exp (-(1 / 2) * zeroGFFTestCov (QuantumZipper.H \ A ω) φ φ) : ℝ) : ℂ)
      with hgdef
    have hgm : AEStronglyMeasurable[(hτ.measurableSpace ⊔ observed h₁')] g P := by
      have hm : Measurable[hτ.measurableSpace]
          fun ω => zeroGFFTestCov (QuantumZipper.H \ LocalSets.relClosureH (A ω)) φ φ :=
        (LocalSets.measurable_zeroGFFTestCov_compl φ φ).comp hAτ
      have hc : Continuous fun x : ℝ => ((Real.exp (-(1 / 2) * x) : ℝ) : ℂ) := by fun_prop
      refine ⟨_, (hc.comp_stronglyMeasurable hm.stronglyMeasurable).mono le_sup_left, ?_⟩
      filter_upwards [hAc] with ω hω
      simp only [hgdef, Function.comp, LocalSets.relClosureH_eq hω.1 hω.2]
    have hgi : Integrable g P := integrable_condExp.congr (hcond φ)
    have hFi : Integrable F P := by
      have hm1 : Measurable fun ω => (WholeField.centredField h (w.mean q) ω - h₁ ω) φ := by
        have h1 := (LQGMetric.measurable_distOn_apply φ).comp hh0m
        have h2 := (LQGMetric.measurable_distOn_apply φ).comp (hh₁.mono hG le_rfl)
        exact h1.sub h2
      refine Integrable.of_bound ((Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp hm1))).aestronglyMeasurable) 1 (Eventually.of_forall fun ω => ?_)
      rw [hFdef, N2_2Mix.norm_cexp_I_mul]
    have hstep : P[F | (hτ.measurableSpace ⊔ observed h₁')] =ᵐ[P] g :=
      calc P[F | (hτ.measurableSpace ⊔ observed h₁')] =ᵐ[P] P[P[F | (LocalSets.germSigma A (WholeField.centredField h (w.mean q)) ⊔ hτ'.measurableSpace)] | (hτ.measurableSpace ⊔ observed h₁')] := (condExp_condExp_of_le h12 h2le).symm
        _ =ᵐ[P] P[g | (hτ.measurableSpace ⊔ observed h₁')] := condExp_congr_ae (hY.trans (hcond φ))
        _ =ᵐ[P] g := condExp_of_aestronglyMeasurable' (h12.trans h2le) hgm hgi
    filter_upwards [hstep, hAK] with ω h1 h2
    rw [h1, hgdef]
    simp only
    rw [h2]
    rfl

end Stop

end IGBlueprint.Lib.N2_2Integrand
