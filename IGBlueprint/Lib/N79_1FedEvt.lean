import IGBlueprint.Lib.N79_1FedRdr
import IGBlueprint.Lib.N79_1FedCon
import IGBlueprint.Lib.N79_1FedUni
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N5_2FirstContactMeasure

/-!
# `follows_edge` of node 79.1: the event

`Sev`: for one rational time `s` and one length `d`: each contact of the line whose height is a tip of a time in `[s, s+d]` and no tip of a time
up to `s` runs along an edge line with rational data. `Sev_null`: this is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N28_1Fin (liftZ measurable_liftZ)

variable {p : PairParameters} {I : AnnularCut} {r₁ κ : ℝ} {G : Radial → Curve} {α : ℝ → ℝ} {s d : ℚ≥0}

/-- The lifted tip, read measurably. -/
def tipZ (u : ℝ≥0) (r : Radial) : ℂ := liftZ u r.W + r.W 0

theorem tipZ_eq {r : Radial} (hA : N23_1Fin.AllGen r.W) (u : ℝ≥0) : tipZ u r = N23_1.radialCoverTip r.W u := by
  unfold tipZ; rw [N28_1Fin.liftZ_eq hA]; ring

theorem tipZ_meas (u : ℝ≥0) : Measurable (tipZ u) :=
  ((measurable_liftZ u).comp N20_1T.measurable_W).add
    (Complex.measurable_ofReal.comp ((measurable_pi_apply (0 : ℝ≥0)).comp N20_1T.measurable_W))

/-- The piece of the line between the times `a` and `b` runs along the edge line from the height `x`. -/
def Eev (p : PairParameters) (I : AnnularCut) (G : Radial → Curve) (c ε x a b : ℚ) : Set DiskPair :=
  {y | ((G y.1).part a b).subarc ((rdr p I c ε x (readHalf p I c ε y.2)).map rot)}

theorem Eev_null (hp : p.good) (hI : I.marked) (ht : TipRead I) (hG : Measurable G) {c ε x : ℚ} (h : OkT p I r₁ c ε x) (a b : ℚ)
    (μ : Measure DiskPair) [IsFiniteMeasure μ] : NullMeasurableSet (Eev p I G c ε x a b) μ := by
  set f : DiskPair → Curve × Curve := fun y => ((G y.1).part a b, (rdr p I c ε x (readHalf p I c ε y.2)).map rot) with hf
  have h2 : Measurable fun y : DiskPair => (G y.1).part (a : ℝ) (b : ℝ) :=
    CurveMeas.measurable_part.comp (f := fun y : DiskPair => (G y.1, (a : ℝ), (b : ℝ)))
      ((hG.comp measurable_fst).prodMk (measurable_const.prodMk measurable_const))
  have h3 : Measurable fun y : DiskPair => (rdr p I c ε x (readHalf p I c ε y.2)).map rot := (line_meas hp hI ht h).comp measurable_snd
  have h1 : Measurable f := h2.prodMk h3
  have h4 := (N63_1Fin.null_subarc (μ.map f)).preimage (Measurable.quasiMeasurePreserving h1 μ)
  exact h4

/-- The height of the line at the time `t`. -/
def hgt (G : Radial → Curve) (y : DiskPair) (t : ℝ) : ℝ := (value ((G y.1).run t)).im

/-- The edge clause with rational data at the time `t`. -/
def Qev (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (G : Radial → Curve) (y : DiskPair) (t : ℝ) : Prop :=
  ∃ c ε x a b : ℚ, OkT p I r₁ c ε x ∧ 0 < a ∧ (a : ℝ) < t ∧ t < b ∧ (b : ℝ) < 1 ∧ y ∈ Eev p I G c ε x a b

/-- The driver moves little on `[s, s+2d]`. -/
def Short (κ : ℝ) (s d : ℚ≥0) (r : Radial) : Prop :=
  ∀ u : ℚ≥0, u ≤ 2 * d → |r.W ((s : ℝ≥0) + (u : ℝ≥0)) - r.W s| ≤ κ

/-- The contact at the time `t` belongs to the times `[s, s+d]` and not to earlier times. -/
def Near (α : ℝ → ℝ) (G : Radial → Curve) (s d : ℚ≥0) (y : DiskPair) (t : ℝ) : Prop :=
  t ∈ Ioo (0:ℝ) 1 ∧ (G y.1).run t ∈ I.base ∧
    (∀ n : ℕ, ∃ u : ℚ≥0, u ≤ d ∧ ‖tipZ ((s : ℝ≥0) + (u : ℝ≥0)) y.1 - α (hgt G y t)‖ ≤ 1 / (n + 1)) ∧
    ∃ n : ℕ, ∀ u : ℚ≥0, u ≤ s → 1 / ((n : ℝ) + 1) ≤ ‖Complex.exp (Complex.I * tipZ (u : ℝ≥0) y.1) - Complex.exp (Complex.I * α (hgt G y t))‖

/-- **The event.** -/
def Sev (p : PairParameters) (I : AnnularCut) (r₁ κ : ℝ) (α : ℝ → ℝ) (G : Radial → Curve) (s d : ℚ≥0) : Set DiskPair :=
  {y | Short κ s d y.1 → ∀ t : ℝ, Near (I := I) α G s d y t → Qev p I r₁ G y t}

theorem Short_meas : MeasurableSet {y : DiskPair | Short κ s d y.1} := by
  have h : ∀ u : ℝ≥0, Measurable fun y : DiskPair => y.1.W u := fun u =>
    ((measurable_pi_apply u).comp N20_1T.measurable_W).comp measurable_fst
  simp only [Short, ofPred_forall]
  exact .iInter fun u => .iInter fun _ => measurableSet_le ((h _).sub (h _)).abs measurable_const

theorem base_meas : MeasurableSet (I.base) := by
  have h : IsClosed {z : ℂ | z.re = 0} := isClosed_eq Complex.continuous_re continuous_const
  exact (OnePoint.isOpenEmbedding_coe.measurableEmbedding).measurableSet_image.2 h.measurableSet

theorem Near_meas (hα : Continuous α) (hG : Measurable G) : MeasurableSet {z : DiskPair × ℝ | Near (I := I) α G s d z.1 z.2} := by
  have hrun : Measurable fun z : DiskPair × ℝ => (G z.1.1).run z.2 :=
    N5_2.measurable_run_pair.comp ((hG.comp measurable_fst.fst).prodMk measurable_snd)
  have hh : Measurable fun z : DiskPair × ℝ => ((α (hgt G z.1 z.2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hα.measurable.comp (Complex.measurable_im.comp (N1_1.measurable_value.comp hrun)))
  have hT : ∀ u : ℝ≥0, Measurable fun z : DiskPair × ℝ => tipZ u z.1.1 := fun u => (tipZ_meas u).comp measurable_fst.fst
  refine ((measurableSet_Ioo).preimage measurable_snd).inter (((base_meas (I := I)).preimage hrun).inter (MeasurableSet.inter ?_ ?_))
  · show MeasurableSet {z : DiskPair × ℝ | ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ d ∧ _}
    simp only [ofPred_forall, ofPred_exists, ofPred_and]
    exact .iInter fun n => .iUnion fun u => (MeasurableSet.const _).inter (measurableSet_le ((hT _).sub hh).norm measurable_const)
  · show MeasurableSet {z : DiskPair × ℝ | ∃ n : ℕ, ∀ u : ℚ≥0, u ≤ s → _}
    simp only [ofPred_forall, ofPred_exists]
    exact .iUnion fun n => .iInter fun u => .iInter fun _ => measurableSet_le measurable_const
      ((Complex.measurable_exp.comp ((hT _).const_mul _)).sub (Complex.measurable_exp.comp (hh.const_mul _))).norm

theorem Sev_null (hp : p.good) (hI : I.marked) (ht : TipRead I) (hα : Continuous α) (hG : Measurable G) (μ : Measure DiskPair)
    [IsFiniteMeasure μ] (hμ : StdAe μ) : NullMeasurableSet (Sev p I r₁ κ α G s d) μ := by
  have h1 : ∀ i : ℚ × ℚ × ℚ × ℚ × ℚ, ∃ E : Set DiskPair, MeasurableSet E ∧ (OkT p I r₁ i.1 i.2.1 i.2.2.1 →
      ∀ᵐ y ∂μ, y ∈ Eev p I G i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 ↔ y ∈ E) := by
    intro i
    by_cases h : OkT p I r₁ i.1 i.2.1 i.2.2.1
    · obtain ⟨E, hE, he⟩ := Eev_null hp hI ht hG h i.2.2.2.1 i.2.2.2.2 μ
      exact ⟨E, hE, fun _ => he.mono fun y hy => by simpa using hy⟩
    · exact ⟨∅, .empty, fun h' => absurd h' h⟩
  choose E hE he using h1
  set R : Set (DiskPair × ℝ) := {z | Short κ s d z.1.1 → Near (I := I) α G s d z.1 z.2 → ∃ i : ℚ × ℚ × ℚ × ℚ × ℚ,
    OkT p I r₁ i.1 i.2.1 i.2.2.1 ∧ (0 < i.2.2.2.1 ∧ (i.2.2.2.1 : ℝ) < z.2 ∧ z.2 < i.2.2.2.2 ∧ (i.2.2.2.2 : ℝ) < 1) ∧ z.1 ∈ E i} with hR
  have hRm : MeasurableSet R := by
    refine MeasurableSet.imp (Short_meas.preimage measurable_fst) (MeasurableSet.imp (Near_meas hα hG) ?_)
    simp only [ofPred_exists]
    refine .iUnion fun i => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ((hE i).preimage measurable_fst))
    exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (MeasurableSet.const _)))
  refine (N27_1Fin.forall_null hμ hRm).congr ?_
  filter_upwards [ae_all_iff.2 fun i => (by
    by_cases h : OkT p I r₁ i.1 i.2.1 i.2.2.1
    · exact (he i h).mono fun y hy _ => hy
    · exact ae_of_all _ fun y h' => absurd h' h : ∀ᵐ y ∂μ, OkT p I r₁ i.1 i.2.1 i.2.2.1 →
      (y ∈ Eev p I G i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 ↔ y ∈ E i))] with y hy
  refine propext ⟨fun h hs t htn => ?_, fun h t hs htn => ?_⟩
  · obtain ⟨⟨c, ε, x, a, b⟩, h2, ⟨a1, a2, a3, a4⟩, h4⟩ := h t hs htn
    exact ⟨c, ε, x, a, b, h2, a1, a2, a3, a4, (hy _ h2).2 h4⟩
  · obtain ⟨c, ε, x, a, b, h2, a1, a2, a3, a4, h4⟩ := h hs t htn
    exact ⟨(c, ε, x, a, b), h2, ⟨a1, a2, a3, a4⟩, (hy (c, ε, x, a, b) h2).1 h4⟩

end IGBlueprint.Lib.N79_1Fed
