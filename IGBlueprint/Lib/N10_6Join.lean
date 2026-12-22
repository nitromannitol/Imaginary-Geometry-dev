import IGBlueprint.Lib.N10_6Data
import IGBlueprint.Lib.N10_6Match
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.CurveBorel

/-!
# Node 10.6: the fresh curve beside the stopped one

A cheap stop, the restart law and the price of moving the sites together give the comparison with
a fresh curve. The fresh curve is attached to the original sample by `exists_match`; the samples
that end later are not removed from the event of the stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint

theorem ordered_two {l r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (Word.two l r x y).ordered := by
  have hL : ∀ i, (Word.two l r x y).xL i = -x := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.two] using hn
    subst this; rfl
  have hR : ∀ i, (Word.two l r x y).xR i = y := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.two] using hn
    subst this; rfl
  exact ⟨fun i j _ => by rw [hL, hL], fun i => by rw [hL]; linarith,
    fun i j _ => by rw [hR, hR], fun i => by rw [hR]; exact hy⟩

/-- The stop, the restart and the price give the comparison with a fresh curve. -/
theorem join106 {k b R ε H D F : ℝ} {l r : List ℝ} {w : Word} {S : PrefixStop}
    (hk : ordinary k) (hw : Input106 k l r w) (hb : Radius106 w b R)
    (hs : Cut106 k l r w b R ε H S) (hr : Restart106 k w b R S)
    (hd : 0 ≤ D) (ht : ∀ z v, Near106 l r b R ε z v →
      tv (chordal k v) (freshChord k w z) ≤ D) (hf : H+D ≤ F) :
    FreshComparison k w b R ε F := by
  obtain ⟨hV, hE, hH, hae⟩ := hs
  obtain ⟨hG, hκ⟩ := hr
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_stageLaw hk.1 hw.2.1.1
  have hX : AEMeasurable (S.extremes b) ((stageLaw k w).restrict (S.before (R*b))) :=
    measurable_fst.comp_aemeasurable hG.1
  have hp : ∀ᵐ x ∂((stageLaw k w).restrict (S.before (R*b))).map (S.extremes b),
      IsProbabilityMeasure (freshChord k w x) := by
    have hms : MeasurableSet {x : CutPair | 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} :=
      (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))
    have h : ∀ᵐ x ∂((stageLaw k w).restrict (S.before (R*b))).map (S.extremes b),
        0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := by
      rw [ae_map_iff hX hms]
      filter_upwards [hae] with a ha
      exact ⟨ha.2.2.2.1.1.le, ha.2.2.2.1.2.1.le⟩
    filter_upwards [h] with x hx
    exact StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_two hx.1 hx.2)
  have hc : ∀ᵐ a ∂(stageLaw k w).restrict (S.before (R*b)),
      tv (chordal k (record106 w S b a).2) (freshChord k w (record106 w S b a).1) ≤ D := by
    filter_upwards [hae] with a ha
    exact ht _ _ ha.2
  obtain ⟨⟨J, hJ1, hJ2, hJ3⟩, hA⟩ := exists_match (μ := stageLaw k w) (E := S.before (R*b)) hE
    (Z := record106 w S b) (G := fun a => a.liftedFuture (S.time a))
    (K := fun z => chordal k z.2) (κ := freshChord k w) hG hκ hp hd hc
  refine ⟨S, hV, ?_, ⟨J, hJ1, hJ2, ?_⟩, ?_⟩
  · filter_upwards [hae] with a ha
    exact ha.2.2.2.1
  · have hsub : {p : Stage × Curve | p.1.life = ⊤ ∧
        ¬(p.1 ∈ S.before (R*b) ∧ p.1.liftedFuture (S.time p.1) = p.2)} ⊆
        Prod.fst ⁻¹' {a : Stage | a.life = ⊤ ∧ a ∉ S.before (R*b)} ∪
        {q | q.1 ∈ S.before (R*b) ∧ q.1.liftedFuture (S.time q.1) ≠ q.2} := by
      rintro q ⟨h1, h2⟩
      by_cases h : q.1 ∈ S.before (R*b)
      · exact Or.inr ⟨h, fun e => h2 ⟨h, e⟩⟩
      · exact Or.inl ⟨h1, h⟩
    have h1 : J (Prod.fst ⁻¹' {a : Stage | a.life = ⊤ ∧ a ∉ S.before (R*b)}) ≤
        stageLaw k w {a | a.life = ⊤ ∧ a ∉ S.before (R*b)} := by
      have h := Measure.le_map_apply (μ := J) measurable_fst.aemeasurable
        {a : Stage | a.life = ⊤ ∧ a ∉ S.before (R*b)}
      rwa [hJ1] at h
    have h2 := toReal_le_add (measure_ne_top (stageLaw k w) _) hd
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1 hJ3)))
    exact h2.trans ((add_le_add hH le_rfl).trans hf)
  · intro A p hAm hp0 hle
    have hsub : {a : Stage | a.life = ⊤ ∧ (a ∉ S.before (R*b) ∨
        (S.extremes b a, a.liftedFuture (S.time a)) ∈ A)} ⊆
        {a | a.life = ⊤ ∧ a ∉ S.before (R*b)} ∪
        ({a | (S.extremes b a, a.liftedFuture (S.time a)) ∈ A} ∩ S.before (R*b)) := by
      rintro a ⟨h1, h2⟩
      by_cases h : a ∈ S.before (R*b)
      · exact Or.inr ⟨h2.resolve_left fun h' => h' h, h⟩
      · exact Or.inl ⟨h1, h⟩
    have h1 : (stageLaw k w).real
        ({a | (S.extremes b a, a.liftedFuture (S.time a)) ∈ A} ∩ S.before (R*b)) ≤ p + D :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_restrict_apply _ _)).trans
        (hA A p hAm hp0 hle)
    calc (stageLaw k w).real {a : Stage | a.life = ⊤ ∧ (a ∉ S.before (R*b) ∨
          (S.extremes b a, a.liftedFuture (S.time a)) ∈ A)}
        ≤ (stageLaw k w).real {a | a.life = ⊤ ∧ a ∉ S.before (R*b)} +
          (stageLaw k w).real
            ({a | (S.extremes b a, a.liftedFuture (S.time a)) ∈ A} ∩ S.before (R*b)) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ H + (p + D) := add_le_add hH h1
      _ ≤ p + F := by linarith

end IGBlueprint.Lib.N10_6
