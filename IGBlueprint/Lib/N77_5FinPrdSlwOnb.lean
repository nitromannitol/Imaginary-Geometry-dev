import IGBlueprint.Lib.N77_5FinPrdSlwDet
import IGBlueprint.Lib.N77_5FinPrdSlwRel
import IGBlueprint.Lib.N77_5FinPrdSlwSlc
import IGBlueprint.Lib.N77_5FinPrdSlwStq
import IGBlueprint.Lib.N77_5FinFstResOne

/-!
# 77.5, `SecondLaw`: Borel readings for one second path and one lens

`Rdg`: Borel readings of the data, of the event, of the chords, of the times of the tips and of the chart. `exists_rdg`: they exist. `Ev`: the event that both
tips are in one lens, in these readings (`ev_two`, `two_ev`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord measurable_outS)

/-- The times of the two tips, for Borel readings `y` of the chord and `W` of the data. -/
def Rel (Λ : Maps) (y : Curve → Curve) (W : Curve → Data) : Set (Curve × (ℝ × ℝ)) :=
  {x | x.2.1 < x.2.2 ∧ (x.2.1 ∈ Ioo (0 : ℝ) 1 ∧ (y x.1).run x.2.1 ∈ half ∧ ext Λ ((y x.1).run x.2.1) = (W x.1).1.finish) ∧
    (x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ (y x.1).run x.2.2 ∈ half ∧ ext Λ ((y x.1).run x.2.2) = (outS (W x.1)).start)}

theorem rel_meas (Λ : Maps) {y : Curve → Curve} {W : Curve → Data} (hy : Measurable y) (hW : Measurable W) : MeasurableSet (Rel Λ y W) := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hh : MeasurableSet (half : Set Sph) := N17_2Far.isOpen_half.measurableSet
  have m1 : Measurable fun x : Curve × (ℝ × ℝ) => x.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun x : Curve × (ℝ × ℝ) => x.2.2 := measurable_snd.comp measurable_snd
  have r1 : Measurable fun x : Curve × (ℝ × ℝ) => (y x.1).run x.2.1 := run_comp (hy.comp measurable_fst) m1
  have r2 : Measurable fun x : Curve × (ℝ × ℝ) => (y x.1).run x.2.2 := run_comp (hy.comp measurable_fst) m2
  have hΛ : Measurable (ext Λ) := (ext_cont Λ).measurable
  have w1 : Measurable fun x : Curve × (ℝ × ℝ) => (W x.1).1.finish := N1_1.measurable_finish.comp (measurable_fst.comp (hW.comp measurable_fst))
  have w2 : Measurable fun x : Curve × (ℝ × ℝ) => (outS (W x.1)).start :=
    N1_1.measurable_start.comp (measurable_outS.comp (hW.comp measurable_fst))
  exact (measurableSet_lt m1 m2).inter (((m1 measurableSet_Ioo).inter ((r1 hh).inter (same_meas (hΛ.comp r1) w1))).inter
    ((m2 measurableSet_Ioo).inter ((r2 hh).inter (same_meas (hΛ.comp r2) w2))))

theorem hts_meas {P : Type} [MeasurableSpace P] {c : P → Curve} {u v : P → ℝ} (hc : Measurable c) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun p => hts (c p) (u p) (v p) :=
  (part_comp hc measurable_const hu).prodMk (N17_2Rev.continuous_rev.measurable.comp (part_comp hc hv measurable_const))

theorem weights {p : PairParameters} (hp : p.good) : -2 < p.left ∧ -2 < p.right := by
  have := N14_1.lam_pos' hp.1.1
  obtain ⟨-, h2, h3⟩ := hp
  constructor
  · have := div_pos (sub_pos.2 h3) this; unfold PairParameters.left; linarith
  · have := div_pos h2 this; unfold PairParameters.right; linarith

variable {Y : Curve} {ι : Type} {L : ι → Lens} {s t : ℝ}

/-- What is known of almost every first path, with the Borel readings. -/
structure Rdg (Y : Curve) (L : ι → Lens) (s t : ℝ) (i : ι) (Λ : Maps) (y : ι → Curve → Curve) (W : Curve → Data) (T' : Set Curve)
    (S : Curve → ℝ × ℝ) (Gc : Curve × Curve → Maps) (X : Curve) : Prop where
  nice : Nice X Y
  ret : retainedPair X s t = W X
  ends : singleEnds X s t ↔ X ∈ T'
  chd : ∀ j, ch Y (L j) X = y j X
  sel : (∃ v, (X, v) ∈ Rel Λ (y i) W) → (X, S X) ∈ Rel Λ (y i) W
  cht : (∃ g, (hts (y i X) (S X).1 (S X).2, g) ∈ Charts) → (hts (y i X) (S X).1 (S X).2, Gc (hts (y i X) (S X).1 (S X).2)) ∈ Charts

namespace Rdg

variable {i : ι} {Λ : Maps} {y : ι → Curve → Curve} {W : Curve → Data} {T' : Set Curve} {S : Curve → ℝ × ℝ} {Gc : Curve × Curve → Maps} {X : Curve}

theorem rel_iff (h : Rdg Y L s t i Λ y W T' S Gc X) (hΛ : ∀ p ∈ closure half, ext Λ p = lensMap (L i) p) {a b : ℝ} :
    (X, (a, b)) ∈ Rel Λ (y i) W ↔ Two Y (L i) X s t a b := by
  have hcl : ∀ {p : Sph}, p ∈ half → p ∈ closure half := fun h => subset_closure h
  constructor
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩
    simp only at h1 h2 h3 h4 h5 h6 h7
    rw [hΛ _ (hcl h3), ← h.ret, ← h.chd] at h4
    rw [hΛ _ (hcl h6), ← h.ret, ← h.chd] at h7
    rw [← h.chd] at h3 h6
    exact ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩
    refine ⟨h1, ⟨h2, ?_, ?_⟩, h5, ?_, ?_⟩
    · show (y i X).run a ∈ half; rw [← h.chd]; exact h3
    · show ext Λ ((y i X).run a) = (W X).1.finish
      rw [← h.chd, hΛ _ (hcl h3), ← h.ret]; exact h4
    · show (y i X).run b ∈ half; rw [← h.chd]; exact h6
    · show ext Λ ((y i X).run b) = (outS (W X)).start
      rw [← h.chd, hΛ _ (hcl h6), ← h.ret]; exact h7

/-- The event read by the Borel readings. -/
def Ev (Λ : Maps) (y : Curve → Curve) (W : Curve → Data) (T' : Set Curve) (S : Curve → ℝ × ℝ) : Set Curve := {X | X ∈ T' ∧ (X, S X) ∈ Rel Λ y W}

theorem ev_two (h : Rdg Y L s t i Λ y W T' S Gc X) (hΛ : ∀ p ∈ closure half, ext Λ p = lensMap (L i) p) (hE : X ∈ Ev Λ (y i) W T' S) :
    singleEnds X s t ∧ Two Y (L i) X s t (S X).1 (S X).2 := ⟨h.ends.2 hE.1, (h.rel_iff hΛ).1 hE.2⟩

theorem two_ev (hF : Fam Y L) (h : Rdg Y L s t i Λ y W T' S Gc X) (hΛ : ∀ p ∈ closure half, ext Λ p = lensMap (L i) p) (hs : singleEnds X s t) {a b : ℝ}
    (T : Two Y (L i) X s t a b) : X ∈ Ev Λ (y i) W T' S ∧ a = (S X).1 ∧ b = (S X).2 := by
  have h1 := h.sel ⟨(a, b), (h.rel_iff hΛ).2 T⟩
  exact ⟨⟨h.ends.1 hs, h1⟩, two_uniq hF h.nice ((h.rel_iff hΛ).1 h1) T⟩

/-- The chart of the domain, if there is one, is the selected one. -/
theorem dom_sel (h : Rdg Y L s t i Λ y W T' S Gc X) (T : Two Y (L i) X s t (S X).1 (S X).2) {g : SphereMap}
    (hg : Dom (hts (y i X) (S X).1 (S X).2) g) : (hts (y i X) (S X).1 (S X).2, Gc (hts (y i X) (S X).1 (S X).2)) ∈ Charts := by
  have hf := hts_fin (y i X) (S X).1 (S X).2
  refine h.cht ⟨_, dom_charts hg ?_ ?_⟩
  · rw [hf.1, ← h.chd]; exact T.one.2.1
  · rw [hf.2, ← h.chd]; exact T.two.2.1

end Rdg

/-- **Borel readings exist.** -/
theorem exists_rdg [Countable ι] {μ : Measure Curve} [IsProbabilityMeasure μ] (hn : ∀ᵐ X ∂μ, Nice X Y)
    (hR : AEMeasurable (fun X => retainedPair X s t) μ) (hT : NullMeasurableSet {X | singleEnds X s t} μ)
    (hz : ∀ j, AEMeasurable (ch Y (L j)) μ) (i : ι) (Λ : Maps) :
    ∃ (y : ι → Curve → Curve) (W : Curve → Data) (T' : Set Curve) (S : Curve → ℝ × ℝ) (Gc : Curve × Curve → Maps), (∀ j, Measurable (y j)) ∧
      Measurable W ∧ MeasurableSet T' ∧ Measurable S ∧ Measurable Gc ∧ ∀ᵐ X ∂μ, Rdg Y L s t i Λ y W T' S Gc X := by
  obtain ⟨T', -, hT', hTe⟩ := hT.exists_measurable_superset_ae_eq
  have hy : ∀ j, Measurable ((hz j).mk _) := fun j => (hz j).measurable_mk
  obtain ⟨S, hS, hSa⟩ := N29_12Fin.exists_selection (rel_meas Λ (hy i) hR.measurable_mk).analyticSet μ
  have mz : Measurable fun X => hts ((hz i).mk _ X) (S X).1 (S X).2 := hts_meas (hy i) (measurable_fst.comp hS) (measurable_snd.comp hS)
  obtain ⟨Gc, hGc, hGa⟩ := exists_charts (μ.map fun X => hts ((hz i).mk _ X) (S X).1 (S X).2)
  refine ⟨fun j => (hz j).mk _, hR.mk _, T', S, Gc, hy, hR.measurable_mk, hT', hS, hGc, ?_⟩
  filter_upwards [hn, hR.ae_eq_mk, hTe, ae_all_iff.2 fun j => (hz j).ae_eq_mk, hSa, ae_of_ae_map mz.aemeasurable hGa] with X h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, (iff_of_eq h3).symm, h4, h5, h6⟩

end IGBlueprint.Lib.N77_5FinPrd.Slw
