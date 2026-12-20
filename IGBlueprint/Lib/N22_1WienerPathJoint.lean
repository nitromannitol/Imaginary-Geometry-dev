import IGBlueprint.Lib.N22_1FilteredFutureIndependent
import IGBlueprint.Lib.N20_0Noise

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib QuantumZipper.RS RadTransfer InteractingSLE

/-- Every continuous Brownian coordinate process has the same
continuous-path law, with the exact zero initial coordinate. -/
theorem map_toCPath_eq_wiener {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0→Ω→ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))
    (hBc : ∀ x,Continuous (B · x))
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    P.map (toCPath B hBc)=W := by
  have hW' : IsPreBrownianReal canonBM W :=
    hW.toIsPreBrownianReal.congr fun t=>by
      filter_upwards [hW0] with w hw
      simp [canonBM0,canonBM,hw]
  apply map_val_injective_rs
  rw [Measure.map_map measurable_subtype_coe (measurable_toCPath hBm hBc)]
  change P.map (fun x t=>B t x)=W.map (fun w t=>canonBM t w)
  have hWm (t : ℝ≥0) : Measurable (canonBM t : CPath→ℝ) :=
    QuantumZipper.RS.measurable_canonBM t
  have hProjP : IsProjectiveLimit (P.map (fun x t=>B t x)) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval hBm)]
    exact (hB.toIsPreBrownianReal.hasLaw I).map_eq
  have hProjW : IsProjectiveLimit (W.map (fun w t=>canonBM t w)) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval hWm)]
    exact (hW'.hasLaw I).map_eq
  haveI : ∀ I, IsFiniteMeasure (BrownianReal.projectiveFamily I) := fun I=>by
    rw [← (hB.toIsPreBrownianReal.hasLaw I).map_eq]
    infer_instance
  exact hProjP.unique hProjW


/-- The jointly observed initial value and continuous Brownian sample
have the independent product law with a fixed Wiener measure. -/
theorem filtered_wiener_joint {Ω A : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0→Ω→ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ x,Continuous (B · x)) {X : Ω→A} (hX : Measurable[F 0] X)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    P.map (fun x=>(X x,toCPath B hBc x))=(P.map X).prod W := by
  obtain ⟨hm,hind⟩ := filtered_future_independent hB hBc hX
  have hLaw := map_toCPath_eq_wiener hB.1
    (fun t=>(hB.2.1 t).mono (F.le t) le_rfl) hBc hW hW0
  rw [←hLaw]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hX.mono (F.le _) le_rfl).aemeasurable hm.aemeasurable).1 hind

end IGBlueprint.Lib.N22_1
