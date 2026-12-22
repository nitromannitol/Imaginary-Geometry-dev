import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N30_2ReadIndependence

/-! 25.3: a zero-mean Green identity passes to a coarser record containing the window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem DownGreen {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Window} (ha : AEMeasurable A P) {X : Ω → Fld ⊤} {L : Ω → Fld ⊤}
    (hl : AEMeasurable L P) {F : Ω → Window × Fld ⊤}
    (hs : readSigma P (fun x => (A x, L x)) ≤ readSigma P F)
    (hg : GreenGiven P (readSigma P F) X (fun _ => 0) (points ∘ A)) :
    GreenGiven P (readSigma P (fun x => (A x, L x))) X (fun _ => 0) (points ∘ A) := by
  obtain ⟨h0, _, hGr⟩ := hg
  refine ⟨h0, fun B _ => ⟨_, ?_, Eventually.of_forall fun _ => Iff.rfl⟩, fun φ => ?_⟩
  · rw [preimage_const]
    split_ifs
    exacts [@MeasurableSet.univ _ (readSigma P (fun x => (A x, L x))),
      @MeasurableSet.empty _ (readSigma P (fun x => (A x, L x)))]
  have hK := N30_2ReadIndependence.readSigma_le_ambient (P := P) F
  have hv := N25_1.aemeasurable_greenCov_window (U := ⊤) (μ := P.map A)
    (Eventually.of_forall fun _ => le_top) φ
  have hgm : Measurable fun p : Window × Fld ⊤ => charGaussian 0 (hv.mk _ p.1) := by
    have h1 : Measurable fun p : Window × Fld ⊤ => hv.mk _ p.1 :=
      hv.measurable_mk.comp measurable_fst
    unfold charGaussian
    fun_prop
  obtain ⟨d, hd, hde⟩ := N25_1.aemeasurable_comp_readSigma (ha.prodMk hl) hgm
  have hveq : ∀ᵐ x ∂P, greenCov (points (A x)) φ φ = hv.mk _ (A x) :=
    ae_of_ae_map ha hv.ae_eq_mk
  have hrhs : (fun x => charGaussian ((0 : Fld ⊤) φ) (greenCov ((points ∘ A) x) φ φ)) =ᵐ[P] d := by
    filter_upwards [hveq, hde] with x h1 h2
    have e0 : (0 : Fld ⊤) φ = 0 := rfl
    rw [e0, Function.comp_apply, h1]
    exact h2
  have hold := (hGr φ).trans hrhs
  have hdi : Integrable d P := integrable_condExp.congr hold
  refine Filter.EventuallyEq.trans ?_ hrhs.symm
  have htow := condExp_condExp_of_le (μ := P) (f := fun ω => IGBlueprint.cis (X ω φ)) hs hK
  refine htow.symm.trans ((condExp_congr_ae hold).trans ?_)
  rw [condExp_of_stronglyMeasurable (hs.trans hK) hd.stronglyMeasurable hdi]

end IGBlueprint.Lib.N25_3
