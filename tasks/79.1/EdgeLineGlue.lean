import IGBlueprint.Lib.N80_5FinEdb
import IGBlueprint.Lib.N79_1Dkr03
import EdgeLineDef

/-! `EdgeLineBorel` from the line reader of the edge clause (group L's tree). -/

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set
open IGBlueprint.Lib InteractingSLE
open scoped NNReal ENNReal Real Classical

theorem edgeLineBorel_proved (p : PairParameters) (hp : p.good) : EdgeLineBorel p := by
  refine ⟨IGBlueprint.RefRoot.measurableSet_separated, fun I hI => IGBlueprint.QLines.gaussian_prob p I hI,
    fun I hI F hF P hP => ?_, fun X hX hg c ε hε => ?_⟩
  · have : IsProbabilityMeasure (I.gaussian p) := IGBlueprint.QLines.gaussian_prob p I hI
    exact IGBlueprint.QMeas.cut_ae_of_law hF hP
  have := IGBlueprint.QMeas.cut_standard
  have : StandardBorelSpace X := hX.standardBorel
  have hg' : ∀ x : X, IGBlueprint.QMeas.GoodCut p x.1 := fun x => hg x.1 x.2
  obtain ⟨hF, L, D, T, hL, hD, hT, hv⟩ :=
    IGBlueprint.QMeas.strip_maps p (IGBlueprint.QMeas.turnSpec p) (X := X) Subtype.val measurable_subtype_coe hg'
  obtain ⟨R, hR, -, h⟩ := IGBlueprint.QEdge.exists_edge_line p hp (IGBlueprint.QMeas.lineReader hp.1)
    (IGBlueprint.QMeas.edgeAC p) (X := X) Subtype.val measurable_subtype_coe hg' hF L D T hL hD hT hv true c ε
    (by exact_mod_cast hε) (fun x => x.1.force) (IGBlueprint.QMeas.cut_force.comp measurable_subtype_coe)
  have hne : Nonempty Curve := inferInstance
  refine ⟨fun q => if hx : q.1 ∈ X then R (⟨q.1, hx⟩, q.2) else Classical.choice hne, ?_, ?_⟩
  · have hm : Measurable fun q : {q : AnnularCut × IGBlueprint.Lib.N79_1Field.Code | q.1 ∈ X} =>
        ((⟨q.1.1, q.2⟩ : X), q.1.2) :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe)
    exact Measurable.dite (s := {q : AnnularCut × IGBlueprint.Lib.N79_1Field.Code | q.1 ∈ X})
      (f := fun q => R (⟨q.1.1, q.2⟩, q.1.2)) (g := fun _ => Classical.choice hne) (hR.comp hm) measurable_const
      (measurable_fst hX)
  · intro J hJ h4 h5 h6
    filter_upwards [h ⟨J, hJ⟩ h4 h5 h6] with g hh
    simp only [dif_pos hJ]
    exact hh

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.edgeLineBorel_proved
