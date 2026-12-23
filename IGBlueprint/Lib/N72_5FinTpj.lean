import IGBlueprint.Lib.N72_5FinTpi
import IGBlueprint.Lib.N61_2FinHit
import IGBlueprint.Lib.N72_3FinNulRim

/-!
# Node 72.5, `TipStep`: the two events near the fusion are measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N61_2Fin
open IGBlueprint.Lib.N51_1Fin.Tre (Rd)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N72_3Fin (I_H Fit T rad cH hK0 markedWord)

/-- **`Near` with a landing in a given set is measurable.** (Copy of `N61_2Fin.hitMeas`.) -/
theorem near_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → Radial} {a : CircleWord} (hD : Rd P r (fun g => (r g).firstFull a) a) (t : ℝ≥0)
    {E : Set (Sph × Curve)} (hE : MeasurableSet E) :
    NullMeasurableSet {g | Near a (r g) t ∧ (toH Complex.I ((r g).tip ((r g).firstFull a)), ((r g).arc t).map (diskToHalf Complex.I)) ∈ E} P := by
  have hd : ∀ s : ℝ≥0, Rd P r (fun _ => s) a := fun s => ⟨hD.mR, aemeasurable_const, hD.run⟩
  have hT : AEMeasurable (fun g => (r g).firstFull a) P := hD.mT
  have hW : ∀ s, AEMeasurable (fun g => (r g).W s) P := fun s => (hd s).drv
  have hG : ∀ s i, AEMeasurable (fun g => (r g).gap a i s) P := fun s i => (hd s).gap i
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  have m1 : NullMeasurableSet {g | t < (r g).firstFull a} P := nullMeasurableSet_lt aemeasurable_const hT
  have m2 : NullMeasurableSet {g | ∀ i, (r g).gap a i t ∈ Ioo 0 fullTurn} P := by
    have : {g | ∀ i, (r g).gap a i t ∈ Ioo 0 fullTurn} = ⋂ i, {g | (r g).gap a i t ∈ Ioo 0 fullTurn} := by ext; simp
    rw [this]
    exact NullMeasurableSet.iInter fun i => (hG t i).nullMeasurable measurableSet_Ioo
  have m3 : ∀ n : ℕ, NullMeasurableSet {g | (r g).firstFull a ≤ t + 1 / ((n : ℝ≥0) + 6)} P := fun n => nullMeasurableSet_le hT aemeasurable_const
  have m4 : ∀ n : ℕ, NullMeasurableSet {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), |(r g).W (t + v) - (r g).W t| ≤ π / 16} P := fun n =>
    null_window (f := fun v g => |(r g).W (t + v) - (r g).W t|) (fun v => ((hW _).sub (hW _)).abs)
      (hD.run.mono fun g hg => ((hg.gen.cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs) (isClosed_Iic (a := π / 16)) _
  have m5 : ∀ n : ℕ, ∀ C : Set ℝ, IsClosed C → NullMeasurableSet {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, (r g).gap a i (t + v) ∈ C} P := fun n C hC => by
    have : {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, (r g).gap a i (t + v) ∈ C} = ⋂ i, {g | ∀ v ≤ 1 / ((n : ℝ≥0) + 6), (r g).gap a i (t + v) ∈ C} := by
      ext g; simp only [mem_ofPred_eq, mem_iInter]; exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
    rw [this]
    exact NullMeasurableSet.iInter fun i => null_window (f := fun v g => (r g).gap a i (t + v)) (fun v => hG _ i)
      (hD.run.mono fun g hg => (hg.cont i).comp (continuous_const.add continuous_id)) hC _
  have mN : NullMeasurableSet {g | Near a (r g) t} P := by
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
  have hA : AEMeasurable (fun g => ((r g).arc ((r g).firstFull a)).map (diskToHalf Complex.I)) P := hD.arc I_H
  have hB : AEMeasurable (fun g => ((r g).arc t).map (diskToHalf Complex.I)) P := (hd t).arc I_H
  have hF : AEMeasurable (fun g => (((r g).arc ((r g).firstFull a)).map (diskToHalf Complex.I)).finish) P := N1_1.measurable_finish.comp_aemeasurable hA
  refine mN.inter (((hF.prodMk hB).nullMeasurable hE).congr ?_)
  filter_upwards [hD.run] with g hg
  have hfin : (((r g).arc ((r g).firstFull a)).map (diskToHalf Complex.I)).finish = toH Complex.I ((r g).tip ((r g).firstFull a)) := by
    rw [show (((r g).arc ((r g).firstFull a)).map (diskToHalf Complex.I)).finish = diskToHalf Complex.I ((r g).arc ((r g).firstFull a)).finish from
      N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf _ I_H) _, hg.whole.arc_finish]; rfl
  refine propext ?_
  show ((((r g).arc ((r g).firstFull a)).map (diskToHalf Complex.I)).finish, ((r g).arc t).map (diskToHalf Complex.I)) ∈ E ↔ _
  rw [hfin]; rfl

/-- The sets of landings. -/
def hitSet : Set (Sph × Curve) := {q | q.1 = pole} ∪ ({q | q.1 ∈ frontier half} ∩ {q | q.1 ∈ q.2.trace})
def midSet : Set (Sph × Curve) := {q | q.1 ∈ half}

theorem meas_hitSet : MeasurableSet hitSet := by
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  exact (measurable_fst (measurableSet_singleton pole)).union ((measurable_fst isClosed_frontier.measurableSet).inter measurable_mem_trace)

theorem meas_midSet : MeasurableSet midSet := by
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  exact measurable_fst N17_2Far.isOpen_half.measurableSet

variable {p : ConeProfile}

/-- The event of a near time `t` with a landing in `E`. -/
def Evt (p : ConeProfile) (t : ℝ≥0) (E : Set (Sph × Curve)) : Set Radial := {r | r.fullFusion (markedWord p) (T p r)} ∩
  {r | Near (markedWord p) r t ∧ (toH Complex.I (r.tip (r.firstFull (markedWord p))), (r.arc t).map (diskToHalf Complex.I)) ∈ E}

theorem evt_meas (hp : Fit p) (t : ℝ≥0) {E : Set (Sph × Curve)} (hE : MeasurableSet E) : NullMeasurableSet (Evt p t E) (rad p) := by
  have hT := N72_3Fin.aem_T hp
  have hpth := N72_3Fin.ae_pth hp
  have mF : NullMeasurableSet {r | r.fullFusion (markedWord p) (T p r)} (rad p) := by
    have e : {r : Radial | r.fullFusion (markedWord p) (T p r)} = ⋂ i, {r | r.gap (markedWord p) i (T p r) = 0} := by
      ext r; simp only [mem_iInter]; rfl
    rw [e]
    refine NullMeasurableSet.iInter fun i => ?_
    have hg : Measurable fun r : Radial => r.gap (markedWord p) i := measurable_pi_iff.2 fun s => by
      have h1 : Measurable fun r : Radial => r.W s := (measurable_pi_apply s).comp N20_1T.measurable_W
      have h2 : Measurable fun r : Radial => r.V i.val s := (measurable_pi_apply s).comp ((measurable_pi_apply i.val).comp N20_1Z.measurable_V)
      exact (h2.add_const _).sub h1
    have h1 : AEMeasurable (fun r => N21_1Pair.decodeAngle (InteractingSLE.Sec2.Assembly.enc (r.gap (markedWord p) i)) (T p r)) (rad p) :=
      N21_1Pair.measurable_decodeAngle_eval.comp_aemeasurable ((OneStrong.measurable_enc.comp hg).aemeasurable.prodMk hT)
    have h2 : AEMeasurable (fun r => r.gap (markedWord p) i (T p r)) (rad p) := by
      refine h1.congr ?_
      filter_upwards [hpth] with r hr
      have hc : Continuous (r.gap (markedWord p) i) := ((hr.tame.cset.2 i.val).add continuous_const).sub hr.tame.cset.1
      rw [N21_1Pair.decodeAngle_enc hc]
    exact h2.nullMeasurable (measurableSet_singleton 0)
  have hgood := (ae_restrict_iff'₀ mF).2 (N72_3Fin.ae_good N72_3Fin.used72 hp)
  have hD : Rd ((rad p).restrict {r | r.fullFusion (markedWord p) (T p r)}) id (fun r => (id r : Radial).firstFull (markedWord p)) (markedWord p) := by
    refine ⟨aemeasurable_id, (hT.restrict).congr ?_, ?_⟩
    · filter_upwards [hgood] with r hr using hr.first.symm
    · filter_upwards [hgood] with r hr using hr.run
  have h1 := (nullMeasurableSet_restrict mF).1 (near_meas hD t hE)
  rw [inter_comm] at h1
  exact h1

end IGBlueprint.Lib.N72_5Fin
