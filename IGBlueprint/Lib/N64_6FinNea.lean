import IGBlueprint.Lib.N61_2Fin

/-!
# Node 64.6: the event `Near` of 61.2 is measurable

The first part of the proof of `N61_2Fin.hitMeas`, as a statement of its own.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Near null_window)
open IGBlueprint.Lib.N51_1Fin.Tre (Rd)

/-- **`Near` is measurable.** -/
theorem near_meas (h35 : N61_2Fin.Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) :
    NullMeasurableSet {g : HField | Near (w.circular K u) (N33_1Rep.radialTarget K w u g) t} (w.field K) := by
  have hD := N51_1Fin.Tre.pth_of h35 hK hw hu
  have hd : ∀ s : ℝ≥0, Rd (w.field K) (N33_1Rep.radialTarget K w u) (fun _ => s) (w.circular K u) := fun s => ⟨hD.mR, aemeasurable_const, hD.run⟩
  set r := N33_1Rep.radialTarget K w u with hr
  set a := w.circular K u with ha
  have hT : AEMeasurable (fun g => (r g).firstFull a) (w.field K) := hD.mT
  have hW : ∀ s, AEMeasurable (fun g => (r g).W s) (w.field K) := fun s => (hd s).drv
  have hG : ∀ s i, AEMeasurable (fun g => (r g).gap a i s) (w.field K) := fun s i => (hd s).gap i
  have m1 : NullMeasurableSet {g | t < (r g).firstFull a} (w.field K) := nullMeasurableSet_lt aemeasurable_const hT
  have m2 : NullMeasurableSet {g | ∀ i, (r g).gap a i t ∈ Ioo 0 fullTurn} (w.field K) := by
    have : {g | ∀ i, (r g).gap a i t ∈ Ioo 0 fullTurn} = ⋂ i, {g | (r g).gap a i t ∈ Ioo 0 fullTurn} := by ext; simp
    rw [this]
    exact NullMeasurableSet.iInter fun i => (hG t i).nullMeasurable measurableSet_Ioo
  have m3 : ∀ n : ℕ, NullMeasurableSet {g | (r g).firstFull a ≤ t + 1 / ((n : ℝ≥0) + 6)} (w.field K) := fun n => nullMeasurableSet_le hT aemeasurable_const
  have m4 : ∀ n : ℕ, NullMeasurableSet {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), |(r g).W (t + v) - (r g).W t| ≤ π / 16} (w.field K) := fun n =>
    null_window (f := fun v g => |(r g).W (t + v) - (r g).W t|) (fun v => ((hW _).sub (hW _)).abs)
      (hD.run.mono fun g hg => ((hg.gen.cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs) (isClosed_Iic (a := π / 16)) _
  have m5 : ∀ n : ℕ, ∀ C : Set ℝ, IsClosed C → NullMeasurableSet {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, (r g).gap a i (t + v) ∈ C} (w.field K) := fun n C hC => by
    have : {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, (r g).gap a i (t + v) ∈ C} = ⋂ i, {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), (r g).gap a i (t + v) ∈ C} := by
      ext g; simp only [mem_ofPred_eq, mem_iInter]; exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
    rw [this]
    exact NullMeasurableSet.iInter fun i => null_window (f := fun v g => (r g).gap a i (t + v)) (fun v => hG _ i)
      (hD.run.mono fun g hg => (hg.cont i).comp (continuous_const.add continuous_id)) hC _
  have mN : NullMeasurableSet {g | Near a (r g) t} (w.field K) := by
    by_cases ht : 0 < t
    · have : {g | Near a (r g) t} = {g | t < (r g).firstFull a} ∩ ({g | ∀ i, (r g).gap a i t ∈ Ioo 0 fullTurn} ∩
          ⋃ n : ℕ, {g | (r g).firstFull a ≤ t + 1 / ((n : ℝ≥0) + 6)} ∩ ({g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), |(r g).W (t + v) - (r g).W t| ≤ π / 16} ∩
            ({g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, (r g).gap a i (t + v) ∈ Iic (3 * π / 4)} ∪
              {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, (r g).gap a i (t + v) ∈ Ici (5 * π / 4)}))) := by
        ext g
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_union, mem_Iic, mem_Ici]
        unfold Near
        simp only [ht, true_and]
      rw [this]
      exact m1.inter (m2.inter (NullMeasurableSet.iUnion fun n => (m3 n).inter ((m4 n).inter ((m5 n _ isClosed_Iic).union (m5 n _ isClosed_Ici)))))
    · have : {g | Near a (r g) t} = ∅ := by ext g; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => ht h.1
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  exact mN

end IGBlueprint.Lib.N64_6Fin
