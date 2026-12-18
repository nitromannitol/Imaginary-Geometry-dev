import IGBlueprint.Lib.N14_1PocketFieldLaw
import IGBlueprint.Lib.N14_1Pair

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A measurable graph read of a field with the recharted word law produces
the actual chordal law in that pocket chart. -/
theorem graphPath_inChart_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ}
    (hk : 0 < k) {v : Word} (hv : v.ordered) {H : Ω → HField}
    (hH : HasLawOn P H (v.field k)) {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    HasLawOn P (fun ω => (graphPath k v (H ω)).map f) (chordIn f k v) := by
  let L := fun ω => graphPath k v (H ω)
  have hpath := pathOf_graphPath hk hv hH
  have hm : AEMeasurable L P := measurable_fst.comp_aemeasurable hpath.1
  have hl : P.map L = chordal k v := by
    rw [← N15_6.paired_fst hk hv,← hpath.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath.1]
    rfl
  have hchart : AEMeasurable (fun c : Curve => c.map f) (P.map L) := by
    rw [hl]
    exact aemeasurable_map_chordal hk hv hf
  refine ⟨hchart.comp_aemeasurable hm,?_⟩
  change P.map ((fun c : Curve => c.map f) ∘ L) = inChart f (chordal k v)
  rw [← AEMeasurable.map_map_of_aemeasurable hchart hm,hl]
  rfl

/-- The right-pocket graph reconstructed from the shifted conditional field
has the chordal law of the legal recharted right word in physical coordinates. -/
theorem right_pocket_graphLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.right.ray)
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k (w.more 0 2) c P)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right) :
    let v : Word := ⟨[],w.rechart p.chart .right⟩
    HasLawOn P (fun H => (graphPath k v (p.inPocket k (shift H (-(2*lam k))))).map p.chart)
      (chordIn p.chart k v) := by
  intro v
  obtain ⟨hv,hread,hfield⟩ := right_pocket_shifted_fieldLaw hw hc hav hP hp hs
  have hm := (right_pocket_shifted_GFF hP ⟨hp,Or.inr (Or.inl (legal_more' hw le_rfl zero_le_two))⟩ hs).1
  exact graphPath_inChart_law hk hv.1 ⟨hm.aemeasurable,hfield⟩ hp.2.2.2.2.1.1.1.2

/-- The analogous reconstructed left-pocket graph has the full recharted
left-word chord law. -/
theorem left_pocket_graphLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray)
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k (w.more 2 0) c P)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = .left) :
    let v : Word := ⟨w.rechart p.chart .left,[]⟩
    HasLawOn P (fun H => (graphPath k v (p.inPocket k (shift H (2*lam k)))).map p.chart)
      (chordIn p.chart k v) := by
  intro v
  obtain ⟨hv,hread,hfield⟩ := left_pocket_shifted_fieldLaw hw hc hav hP hp hs
  have hm := (left_pocket_shifted_GFF hP ⟨hp,Or.inr (Or.inl (legal_more' hw zero_le_two le_rfl))⟩ hs).1
  exact graphPath_inChart_law hk hv.1 ⟨hm.aemeasurable,hfield⟩ hp.2.2.2.2.1.1.1.2

end IGBlueprint.Lib.N14_1
