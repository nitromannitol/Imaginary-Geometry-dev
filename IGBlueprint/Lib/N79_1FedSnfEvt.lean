import IGBlueprint.Lib.N79_1FedSnfRdr
import IGBlueprint.Lib.N79_1FedEvt

/-!
# Second line of node 79.1: the events

`Sev`, `Zev`: as in `N79_1FedEvt`, `N79_1FedZrd`, for the readers `rdS`; `Sev_null`, `Zev_null`: they are events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {p : PairParameters} {I : AnnularCut} {r₁ κ x : ℝ} {G : Radial → Curve} {α : ℝ → ℝ} {s d : ℚ≥0}

/-- The piece of the line between the times `a` and `b` runs along the edge line from the height `x`. -/
def Eev (p : PairParameters) (I : AnnularCut) (G : Radial → Curve) (c ε x a b : ℚ) : Set DiskPair :=
  {y | ((G y.1).part a b).subarc ((rdS p I c ε x (readHalf p I c ε y.2)).map rot)}

theorem Eev_null (hp : p.good) (hI : I.marked) (ht : TipRead I) (hG : Measurable G) {c ε x : ℚ} (h : OkS p I r₁ c ε x) (a b : ℚ)
    (μ : Measure DiskPair) [IsFiniteMeasure μ] : NullMeasurableSet (Eev p I G c ε x a b) μ := by
  set f : DiskPair → Curve × Curve := fun y => ((G y.1).part a b, (rdS p I c ε x (readHalf p I c ε y.2)).map rot) with hf
  have h2 : Measurable fun y : DiskPair => (G y.1).part (a : ℝ) (b : ℝ) :=
    CurveMeas.measurable_part.comp (f := fun y : DiskPair => (G y.1, (a : ℝ), (b : ℝ)))
      ((hG.comp measurable_fst).prodMk (measurable_const.prodMk measurable_const))
  have h3 : Measurable fun y : DiskPair => (rdS p I c ε x (readHalf p I c ε y.2)).map rot := (lineS_meas hp hI ht h).comp measurable_snd
  have h1 : Measurable f := h2.prodMk h3
  have h4 := (N63_1Fin.null_subarc (μ.map f)).preimage (Measurable.quasiMeasurePreserving h1 μ)
  exact h4

/-- The edge clause with rational data at the time `t`. -/
def Qev (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (G : Radial → Curve) (y : DiskPair) (t : ℝ) : Prop :=
  ∃ c ε x a b : ℚ, OkS p I r₁ c ε x ∧ 0 < a ∧ (a : ℝ) < t ∧ t < b ∧ (b : ℝ) < 1 ∧ y ∈ Eev p I G c ε x a b

/-- **The event.** -/
def Sev (p : PairParameters) (I : AnnularCut) (r₁ κ : ℝ) (α : ℝ → ℝ) (G : Radial → Curve) (s d : ℚ≥0) : Set DiskPair :=
  {y | Short κ s d y.1 → ∀ t : ℝ, Near (I := I) α G s d y t → Qev p I r₁ G y t}

theorem Sev_null (hp : p.good) (hI : I.marked) (ht : TipRead I) (hα : Continuous α) (hG : Measurable G) (μ : Measure DiskPair)
    [IsFiniteMeasure μ] (hμ : StdAe μ) : NullMeasurableSet (Sev p I r₁ κ α G s d) μ := by
  have h1 : ∀ i : ℚ × ℚ × ℚ × ℚ × ℚ, ∃ E : Set DiskPair, MeasurableSet E ∧ (OkS p I r₁ i.1 i.2.1 i.2.2.1 →
      ∀ᵐ y ∂μ, y ∈ Eev p I G i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 ↔ y ∈ E) := by
    intro i
    by_cases h : OkS p I r₁ i.1 i.2.1 i.2.2.1
    · obtain ⟨E, hE, he⟩ := Eev_null hp hI ht hG h i.2.2.2.1 i.2.2.2.2 μ
      exact ⟨E, hE, fun _ => he.mono fun y hy => by simpa using hy⟩
    · exact ⟨∅, .empty, fun h' => absurd h' h⟩
  choose E hE he using h1
  set R : Set (DiskPair × ℝ) := {z | Short κ s d z.1.1 → Near (I := I) α G s d z.1 z.2 → ∃ i : ℚ × ℚ × ℚ × ℚ × ℚ,
    OkS p I r₁ i.1 i.2.1 i.2.2.1 ∧ (0 < i.2.2.2.1 ∧ (i.2.2.2.1 : ℝ) < z.2 ∧ z.2 < i.2.2.2.2 ∧ (i.2.2.2.2 : ℝ) < 1) ∧ z.1 ∈ E i} with hR
  have hRm : MeasurableSet R := by
    refine MeasurableSet.imp (Short_meas.preimage measurable_fst) (MeasurableSet.imp (Near_meas hα hG) ?_)
    simp only [ofPred_exists]
    refine .iUnion fun i => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ((hE i).preimage measurable_fst))
    exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (MeasurableSet.const _)))
  refine (N27_1Fin.forall_null hμ hRm).congr ?_
  filter_upwards [ae_all_iff.2 fun i => (by
    by_cases h : OkS p I r₁ i.1 i.2.1 i.2.2.1
    · exact (he i h).mono fun y hy _ => hy
    · exact ae_of_all _ fun y h' => absurd h' h : ∀ᵐ y ∂μ, OkS p I r₁ i.1 i.2.1 i.2.2.1 →
      (y ∈ Eev p I G i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 ↔ y ∈ E i))] with y hy
  refine propext ⟨fun h hs t htn => ?_, fun h t hs htn => ?_⟩
  · obtain ⟨⟨c, ε, x, a, b⟩, h2, ⟨a1, a2, a3, a4⟩, h4⟩ := h t hs htn
    exact ⟨c, ε, x, a, b, h2, a1, a2, a3, a4, (hy _ h2).2 h4⟩
  · obtain ⟨c, ε, x, a, b, h2, a1, a2, a3, a4, h4⟩ := h hs t htn
    exact ⟨(c, ε, x, a, b), h2, ⟨a1, a2, a3, a4⟩, (hy (c, ε, x, a, b) h2).1 h4⟩

/-- **The event of the start.** -/
def Zev (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (G : Radial → Curve) (x : ℝ) : Set DiskPair :=
  {y | ∃ c ε b : ℚ, OkS p I r₁ c ε x ∧ 0 < b ∧ (b : ℝ) < 1 ∧ ((G y.1).part 0 b).subarc ((rdS p I c ε x (readHalf p I c ε y.2)).map rot)}

theorem Zev_null (hp : p.good) (hI : I.marked) (ht : TipRead I) {G : Radial → Curve} (hG : Measurable G) (μ : Measure DiskPair)
    [IsFiniteMeasure μ] : NullMeasurableSet (Zev p I r₁ G x) μ := by
  have e : Zev p I r₁ G x = ⋃ c : ℚ, ⋃ ε : ℚ, ⋃ b : ℚ, {y | OkS p I r₁ c ε x ∧ 0 < b ∧ (b : ℝ) < 1 ∧
      ((G y.1).part 0 b).subarc ((rdS p I c ε x (readHalf p I c ε y.2)).map rot)} := by
    ext y; simp only [Zev, mem_iUnion]; rfl
  rw [e]
  refine .iUnion fun c => .iUnion fun ε => .iUnion fun b => ?_
  by_cases h : OkS p I r₁ c ε x ∧ 0 < b ∧ (b : ℝ) < 1
  swap
  · refine nullMeasurableSet_empty.congr ?_
    exact Eventually.of_forall fun y => propext ⟨fun h' => absurd h' (notMem_empty _), fun h' => absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h⟩
  set f : DiskPair → Curve × Curve := fun y => ((G y.1).part 0 b, (rdS p I c ε x (readHalf p I c ε y.2)).map rot) with hf
  have h2 : Measurable fun y : DiskPair => (G y.1).part 0 (b : ℝ) :=
    CurveMeas.measurable_part.comp (f := fun y : DiskPair => (G y.1, (0 : ℝ), (b : ℝ)))
      ((hG.comp measurable_fst).prodMk (measurable_const.prodMk measurable_const))
  have h3 : Measurable fun y : DiskPair => (rdS p I c ε x (readHalf p I c ε y.2)).map rot := (lineS_meas hp hI ht h.1).comp measurable_snd
  have h1 : Measurable f := h2.prodMk h3
  have h4 := (N63_1Fin.null_subarc (μ.map f)).preimage (Measurable.quasiMeasurePreserving h1 μ)
  refine h4.congr (Eventually.of_forall fun y => propext ⟨fun h' => ⟨h.1, h.2.1, h.2.2, h'⟩, fun h' => h'.2.2.2⟩)

end IGBlueprint.Lib.N79_1FedSnf
