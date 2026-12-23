import IGBlueprint.Lib.N77_5FinFstPts
import IGBlueprint.Lib.N77_5FinFstResOne

/-!
# Node 77.5, support of the first path: finitely many chords are drawn anew (`resampleStep`)

`step_one` is the statement for one index, with all cuts, all values and all distances at once (countably many balls). The general case is an
induction on the finite set: draw the variable `i` anew such that the result avoids the exceptional set of the smaller set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib

/-- One index. -/
theorem step_one {μ : Measure Curve} [IsProbabilityMeasure μ] {ι : Type} [Countable ι] {z : ι → Curve → Curve} {ν : Measure Curve}
    (hz : ∀ i, HasLawOn μ (z i) ν) (hi : iIndepFun z μ) {C : Type} [Countable C] {E : C → Set Curve} {g : C → Curve → Curve × Curve}
    {A : Set Curve} (hE : ∀ c, MeasurableSet (E c) ∧ Measurable (g c))
    (hK : ∀ c, Conditional (ν.restrict (E c)) (g c) id fun w M => ∀ Z ∈ A, Z ∈ E c → g c Z = w → supportAt M Z)
    (i : ι) {N : Set Curve} (hN : μ N = 0) : ∀ᵐ X ∂μ, ∀ (c : C) (Z : Curve), z i X ∈ E c → Z ∈ A → Z ∈ E c → g c Z = g c (z i X) → ∀ η > 0,
      ∃ X₁ ∉ N, (∀ j ≠ i, z j X₁ = z j X) ∧ z i X₁ ∈ E c ∧ g c (z i X₁) = g c (z i X) ∧ Z.fd (z i X₁) < η := by
  -- measurable versions
  let y : ι → Curve → Curve := fun j => (hz j).1.mk (z j)
  have hy : ∀ j, Measurable (y j) := fun j => (hz j).1.measurable_mk
  have hzy : ∀ j, z j =ᵐ[μ] y j := fun j => (hz j).1.ae_eq_mk
  have hall : ∀ᵐ X ∂μ, ∀ j, z j X = y j X := ae_all_iff.2 hzy
  have hyi : iIndepFun y μ := hi.congr hzy
  have hlaw : μ.map (y i) = ν := (Measure.map_congr (hzy i)).symm.trans (hz i).2
  have hN' : μ (N ∪ {X | ¬ ∀ j, z j X = y j X}) = 0 := measure_union_null hN hall
  choose K hG hS using hK
  have : Nonempty Curve := ⟨Curve.const pole⟩
  have h1 : ∀ (c : C) (n m : ℕ), ∀ᵐ X ∂μ, y i X ∈ E c → K c (g c (y i X)) (Metric.ball (TopologicalSpace.denseSeq Curve n) (1/((m : ℝ)+1))) ≠ 0 →
      ∃ X₁ ∉ N ∪ {X | ¬ ∀ j, z j X = y j X}, (fun j : {j // j ≠ i} => y j X₁) = (fun j : {j // j ≠ i} => y j X) ∧ y i X₁ ∈ E c ∧
        g c (y i X₁) = g c (y i X) ∧ y i X₁ ∈ Metric.ball (TopologicalSpace.denseSeq Curve n) (1/((m : ℝ)+1)) := fun c n m =>
    redraw_one (R := fun X (j : {j // j ≠ i}) => y j X) (hy i) (Measurable.of_eval fun j => hy j.1) (indep_rest hy hyi i) (hE c).1
      Metric.isOpen_ball.measurableSet (hE c).2 (by rw [hlaw]; exact hG c) hN'
  have h2 : ∀ c, ∀ᵐ X ∂μ, y i X ∈ E c → ∀ Z ∈ A, Z ∈ E c → g c Z = g c (y i X) → supportAt (K c (g c (y i X))) Z := fun c => by
    have a := (ae_restrict_iff' (hE c).1).1 (ae_of_ae_map (hE c).2.aemeasurable (hS c))
    rw [←hlaw] at a
    exact ae_of_ae_map (hy i).aemeasurable a
  filter_upwards [hall,ae_all_iff.2 fun c => ae_all_iff.2 fun n => ae_all_iff.2 (h1 c n),ae_all_iff.2 h2] with X a1 a2 a3 c Z b1 b2 b3 b4 η hη
  rw [a1 i] at b1 b4
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hη)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := Metric.mem_closure_iff.1 (TopologicalSpace.denseRange_denseSeq Curve Z) (1/((m : ℝ)+1)) (by positivity)
  obtain ⟨B,-,hB,hB0⟩ := a3 c b1 Z b2 b3 b4 _ (sub_pos.2 hn)
  have hb : B ⊆ Metric.ball (TopologicalSpace.denseSeq Curve n) (1/((m : ℝ)+1)) := fun W hW => by
    have h3 : dist Z W < 1/((m : ℝ)+1) - dist Z (TopologicalSpace.denseSeq Curve n) := hB hW
    have := dist_triangle W Z (TopologicalSpace.denseSeq Curve n)
    rw [Metric.mem_ball]
    rw [dist_comm W Z] at this
    linarith
  obtain ⟨X₁,d1,d2,d3,d4,d5⟩ := a2 c n m b1 (hB0.trans_le (measure_mono hb)).ne'
  have d6 : ∀ j, z j X₁ = y j X₁ := by
    by_contra h
    exact d1 (Or.inr h)
  refine ⟨X₁,fun h => d1 (Or.inl h),fun j hj => ?_,?_,?_,?_⟩
  · rw [d6,a1]; exact congrFun d2 ⟨j,hj⟩
  · rw [d6]; exact d3
  · rw [d6,a1]; exact d4
  · rw [d6]
    show dist Z (y i X₁) < η
    have := dist_triangle Z (TopologicalSpace.denseSeq Curve n) (y i X₁)
    rw [Metric.mem_ball,dist_comm] at d5
    linarith

/-- **Finitely many of the chords are drawn anew.** -/
theorem resampleStep : ResampleStep := by
  classical
  intro μ _ ι _ z ν hz hi C _ E g A hE hK N hN
  have hi' := iIndep_of_fin hi
  refine ae_all_iff.2 fun F => ?_
  induction F using Finset.induction_on generalizing N with
  | empty =>
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with X hX c Z _ _ η _
    exact ⟨X,hX,fun _ _ => rfl,fun i h => absurd h (Finset.notMem_empty i)⟩
  | insert i F hiF ih =>
    filter_upwards [step_one hz hi' hE hK i (ae_iff.1 (ih N hN))] with X hX c Z h1 h2 η hη
    have hii := Finset.mem_insert_self i F
    obtain ⟨X₁,a1,a2,a3,a4,a5⟩ := hX (c i) (Z i) (h1 i hii) (h2 i hii).1 (h2 i hii).2.1 (h2 i hii).2.2 η hη
    have hne : ∀ j ∈ F, j ≠ i := fun j hj e => hiF (e ▸ hj)
    obtain ⟨X₂,b1,b2,b3⟩ := not_not.1 a1 c Z (fun j hj => by rw [a2 j (hne j hj)]; exact h1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => by rw [a2 j (hne j hj)]; exact h2 j (Finset.mem_insert_of_mem hj)) η hη
    refine ⟨X₂,b1,fun j hj => ?_,fun j hj => ?_⟩
    · rw [Finset.mem_insert,not_or] at hj
      rw [b2 j hj.2,a2 j hj.1]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [b2 j hiF]; exact ⟨a3,a4,a5⟩
      · have := b3 j hj
        rwa [a2 j (hne j hj)] at this

end IGBlueprint.Lib.N77_5FinFst
