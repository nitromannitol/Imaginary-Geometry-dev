import IGBlueprint.Lib.N61_2FinAcc
import IGBlueprint.Lib.N51_1FinTreLim
import IGBlueprint.Lib.N56_7FinChord
import IGBlueprint.Lib.N43_3FinMeaA

/-!
# Node 61.2: `HitMeas`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N51_1Fin.Tre (Rd)

/-- The points of the trace, jointly in the point and the curve. -/
theorem measurable_mem_trace : MeasurableSet {q : Sph × Curve | q.1 ∈ q.2.trace} := by
  let _ := CurveBorel.sphMetric
  have hb : BorelSpace Sph := PathMeasurable.sph_borel
  have hs : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have e : {q : Sph × Curve | q.1 ∈ q.2.trace} = ⋂ n : ℕ, ⋃ v : ℚ, {q | dist q.1 (q.2.run (projIcc (0 : ℝ) 1 zero_le_one v)) < 1 / ((n : ℝ) + 1)} := by
    ext ⟨y, c⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    have hc : Continuous c.run := N17_2Window.continuous_run c
    constructor
    · rintro ⟨s, hs, rfl⟩ n
      have h1 : Continuous fun v : ℝ => c.run (projIcc (0 : ℝ) 1 zero_le_one v) := hc.comp (continuous_subtype_val.comp continuous_projIcc)
      have h2 : {v : ℝ | dist (c.run s) (c.run (projIcc (0 : ℝ) 1 zero_le_one v)) < 1 / ((n : ℝ) + 1)} ∈ 𝓝 s := by
        refine (isOpen_lt (continuous_const.dist h1) continuous_const).mem_nhds ?_
        show dist (c.run s) (c.run (projIcc (0 : ℝ) 1 zero_le_one s)) < _
        rw [projIcc_of_mem _ hs, dist_self]; positivity
      obtain ⟨V, hV1, hV2, hV3⟩ := mem_nhds_iff.1 h2
      obtain ⟨_, hq, v, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty V hV2 ⟨s, hV3⟩
      exact ⟨v, hV1 hq⟩
    · intro h
      refine (N9_8.isClosed_trace c).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨v, hv⟩ := h n
      exact ⟨_, ⟨_, (projIcc (0 : ℝ) 1 zero_le_one (v : ℝ)).2, rfl⟩, hv.trans hn⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun v => measurableSet_lt ?_ measurable_const
  exact measurable_fst.dist ((N1_1.measurable_run _).comp measurable_snd)

section Gen
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A closed condition on a compact window of times. -/
theorem null_window {f : ℝ≥0 → Ω → ℝ} (hf : ∀ v, AEMeasurable (f v) P) (hc : ∀ᵐ x ∂P, Continuous fun v => f v x) {C : Set ℝ} (hC : IsClosed C) (c : ℝ≥0) :
    NullMeasurableSet {x | ∀ v ≤ c, f v x ∈ C} P := by
  have h1 : NullMeasurableSet (⋂ n : ℕ, {x | f (min (TopologicalSpace.denseSeq ℝ≥0 n) c) x ∈ C}) P :=
    NullMeasurableSet.iInter fun n => (hf _).nullMeasurable hC.measurableSet
  refine h1.congr ?_
  filter_upwards [hc] with x hx
  refine propext ?_
  show x ∈ ⋂ n : ℕ, {x | f (min (TopologicalSpace.denseSeq ℝ≥0 n) c) x ∈ C} ↔ ∀ v ≤ c, f v x ∈ C
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h v hv
    have h2 : IsClosed {v : ℝ≥0 | f (min v c) x ∈ C} := hC.preimage (hx.comp (continuous_id.min continuous_const))
    have h3 : v ∈ {v : ℝ≥0 | f (min v c) x ∈ C} :=
      h2.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact h n) (TopologicalSpace.denseRange_denseSeq ℝ≥0 v)
    have h4 : f (min v c) x ∈ C := h3
    rwa [min_eq_left hv] at h4
  · intro h n
    exact h _ (min_le_right _ _)

end Gen

/-- **`HitMeas`.** -/
theorem hitMeas : HitMeas := by
  intro h35 K w u hK hw hu t
  have hD := N51_1Fin.Tre.pth_of h35 hK hw hu
  have hd : ∀ s : ℝ≥0, Rd (w.field K) (N33_1Rep.radialTarget K w u) (fun _ => s) (w.circular K u) := fun s => ⟨hD.mR, aemeasurable_const, hD.run⟩
  set r := N33_1Rep.radialTarget K w u with hr
  set a := w.circular K u with ha
  have hT : AEMeasurable (fun g => (r g).firstFull a) (w.field K) := hD.mT
  have hW : ∀ s, AEMeasurable (fun g => (r g).W s) (w.field K) := fun s => (hd s).drv
  have hG : ∀ s i, AEMeasurable (fun g => (r g).gap a i s) (w.field K) := fun s i => (hd s).gap i
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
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
  -- the landing
  have hA : AEMeasurable (fun g => ((r g).arc ((r g).firstFull a)).map (diskToHalf u)) (w.field K) := hD.arc hu
  have hB : AEMeasurable (fun g => ((r g).arc t).map (diskToHalf u)) (w.field K) := (hd t).arc hu
  have hF : AEMeasurable (fun g => (((r g).arc ((r g).firstFull a)).map (diskToHalf u)).finish) (w.field K) := N1_1.measurable_finish.comp_aemeasurable hA
  let E : Set (Sph × Curve) := {q | q.1 = pole} ∪ ({q | q.1 ∈ frontier half} ∩ {q | q.1 ∈ q.2.trace})
  have hE : MeasurableSet E := (measurable_fst (measurableSet_singleton pole)).union
    ((measurable_fst isClosed_frontier.measurableSet).inter measurable_mem_trace)
  have mH : NullMeasurableSet {g | Hit u (r g) ((r g).firstFull a) t} (w.field K) := by
    refine ((hF.prodMk hB).nullMeasurable hE).congr ?_
    filter_upwards [hD.run] with g hg
    have hfin : (((r g).arc ((r g).firstFull a)).map (diskToHalf u)).finish = toH u ((r g).tip ((r g).firstFull a)) := by
      rw [show (((r g).arc ((r g).firstFull a)).map (diskToHalf u)).finish = diskToHalf u ((r g).arc ((r g).firstFull a)).finish from
        N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf u hu) _, hg.whole.arc_finish]; rfl
    refine propext ?_
    show ((((r g).arc ((r g).firstFull a)).map (diskToHalf u)).finish, ((r g).arc t).map (diskToHalf u)) ∈ E ↔ Hit u (r g) _ t
    rw [hfin]; rfl
  exact mN.inter mH

end IGBlueprint.Lib.N61_2Fin
