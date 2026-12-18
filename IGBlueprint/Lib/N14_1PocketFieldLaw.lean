import IGBlueprint.Lib.N14_1PocketBoundary

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A GFF whose marked boundary data agrees with a word off the marked set
has exactly that word's field law. Extra passive marks do not affect it. -/
theorem map_eq_word_field_of_boundary {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → HField} {b : ℝ → ℝ} {S : Set ℝ}
    (hG : InteractingSLE.IsGFFWithBoundaryData P H b S) (k : ℝ) (v : Word)
    (hS : v.marks ⊆ S) (hb : EqOn (v.heights k) b Sᶜ) :
    P.map H = v.field k := by
  have hm := N37_3.mean_spec k v
  have hm' : InteractingSLE.IsBoundedHarmonicExtension b S (v.mean k) := by
    refine ⟨hm.1,hm.2.1,fun x hx => ?_⟩
    rw [← hb hx]
    exact hm.2.2 x (fun hx' => hx (hS hx'))
  exact N37_3.map_eq_gffLaw (N37_3.locInt_mean k v) ⟨inferInstance,hG.1,hG.2 _ hm'⟩

/-- Under the conditional pocket field law of the left marginal, the shifted
right pocket field is the GFF of the exact recharted legal word. -/
theorem right_pocket_shifted_fieldLaw {k : ℝ} {w : Word} (hw : w.legal)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.right.ray)
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k (w.more 0 2) c P)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right) :
    let v : Word := ⟨[],w.rechart p.chart .right⟩
    v.legal ∧ p.readsWord w v 0 ∧
      P.map (fun h => p.inPocket k (shift h (-(2*lam k)))) = v.field k := by
  intro v
  have hv := right_pocket_word hw hc hav hp hs
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hs ▸ hav)
  have hstrip := hp.2.2.2.2.1
  rw [hfl.1,hfl.2,hc.2.1,hc.2.2.1] at hstrip
  have hbase := base_eq hc hav hp hs
  unfold Pocket.base at hbase
  rw [hs] at hbase
  refine ⟨hv.1,hv.2,map_eq_word_field_of_boundary (right_pocket_shifted_GFF hP
    ⟨hp,Or.inr (Or.inl (legal_more' hw le_rfl zero_le_two))⟩ hs) k v ?_ ?_⟩
  · change v.marks ⊆ insert 0 {x ∈ p.side.ray | p.atReal x ∈ w.marks}
    rw [hs]
    exact right_recharted_marks hstrip hbase hw.1
  · intro x hx
    have h0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
    exact right_recharted_heights hstrip hbase hw.1 k h0

/-- In the reverse sampling order, the shifted left pocket has the exact
legal recharted left-bank word and a zero opposing cumulative. -/
theorem left_pocket_shifted_fieldLaw {k : ℝ} {w : Word} (hw : w.legal)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray)
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k (w.more 2 0) c P)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = .left) :
    let v : Word := ⟨w.rechart p.chart .left,[]⟩
    v.legal ∧ p.readsWord w v 0 ∧
      P.map (fun h => p.inPocket k (shift h (2*lam k))) = v.field k := by
  intro v
  have hv := left_pocket_word hw hc hav hp hs
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hs ▸ hav)
  have hstrip := hp.2.2.2.2.1
  rw [hfl.1,hfl.2,hc.2.1,hc.2.2.1] at hstrip
  have hbase := base_eq hc hav hp hs
  unfold Pocket.base at hbase
  rw [hs] at hbase
  refine ⟨hv.1,hv.2,map_eq_word_field_of_boundary (left_pocket_shifted_GFF hP
    ⟨hp,Or.inr (Or.inl (legal_more' hw zero_le_two le_rfl))⟩ hs) k v ?_ ?_⟩
  · change v.marks ⊆ insert 0 {x ∈ p.side.ray | p.atReal x ∈ w.marks}
    rw [hs]
    exact left_recharted_marks hstrip hbase hw.1
  · intro x hx
    exact left_recharted_heights hstrip hbase hw.1 k x

end IGBlueprint.Lib.N14_1
