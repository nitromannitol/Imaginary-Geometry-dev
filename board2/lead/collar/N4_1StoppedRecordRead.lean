import IGBlueprint.Lib.N4_1DirectedRead
import IGBlueprint.Lib.N4_1Cut
import QuantumZipper.Proofs.Thm14.FromThm13

/-! A directed record stopped at a finite horizon has a Borel
reading of its actual capacity and the continuous stopped driver. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint IGBlueprint.Lib.N4_1Cut N4_1DirectedRead

def actualStoppedStage (a : Stage) (T : ℝ≥0) : Stage :=
  ⟨⟨fun t => a.W (min T t),fun e i t => a.V e i (min T t),(T:ℝ≥0∞)⟩,stopF a.η T⟩

@[simp] theorem actualStoppedStage_W (a : Stage) (T t : ℝ≥0) :
    (actualStoppedStage a T).W t=a.W (min T t) := rfl

@[simp] theorem actualStoppedStage_life (a : Stage) (T : ℝ≥0) :
    (actualStoppedStage a T).life=T := rfl

theorem generated_actualStoppedStage {a : Stage} (hg : a.generated) (hW : Continuous a.W) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ a.life) : (actualStoppedStage a t).generated := by
  have hm : Continuous fun u : ℝ≥0 => min t u := continuous_const.min continuous_id
  have hle : ∀ u : ℝ≥0, ((min t u : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun u =>
    (ENNReal.coe_le_coe.2 (min_le_left t u)).trans ht
  refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun u _ => hg.2.1 _ (hle u), fun u hu => ?_, fun h => ?_⟩
  · show a.η (min t 0) = 0
    rw [min_eq_right (by simp)]
    exact hg.1.1
  · exact (hg.1.2.1.comp_continuous hm hle).continuousOn
  · have hs' : s < t := ENNReal.coe_lt_coe.1 hs
    have hsl : (s : ℝ≥0∞) < a.life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs') ht
    have hcW : Continuous fun r : ℝ => a.W r.toNNReal := hW.comp continuous_real_toNNReal
    have hcW' : Continuous fun r : ℝ => (actualStoppedStage a t).W r.toNNReal :=
      (hW.comp hm).comp continuous_real_toNNReal
    have hH : QuantumZipper.fwdHull (fun r : ℝ => (actualStoppedStage a t).W r.toNNReal) (s : ℝ) =
        QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) := by
      refine QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hcW' hcW s.2 fun r hr => ?_
      have hr' : r.toNNReal ≤ t := by
        refine (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs'.le
      show a.W (min t r.toNNReal) = a.W r.toNNReal
      rw [min_eq_right hr']
    have hI : (actualStoppedStage a t).η '' Icc 0 s = a.η '' Icc 0 s := by
      refine image_congr fun u hu => ?_
      show a.η (min t u) = a.η u
      rw [min_eq_right (hu.2.trans hs'.le)]
    show InteractingSLE.IsFilling _ _
    rw [hH, hI]
    exact hg.1.2.2 s hsl
  · have hu' : t ≤ u := ENNReal.coe_le_coe.1 hu
    show a.η (min t u) = a.η (min t ((t : ℝ≥0∞).toNNReal))
    rw [ENNReal.toNNReal_coe, min_eq_left hu', min_self]
  · exact absurd h ENNReal.coe_ne_top

theorem exists_stopped_record_read :
    ∃ R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ), Measurable R ∧
      (∀ c, Continuous (R c).2) ∧
      ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 →
        (T:ℝ≥0∞)≤a.life →
        R (stopSt (stopF a.η T) T).path = ((T:ℝ≥0∞),fun t => a.W (min T t)) := by
  obtain ⟨R,hRm,hRc,hR⟩ := exists_directed_driver_read
  refine ⟨R,hRm,hRc,?_⟩
  intro a T hgen hW hw0 hTl
  let s := actualStoppedStage a T
  have hs := generated_actualStoppedStage hgen hW hTl
  have hc : Continuous s.W := hW.comp (continuous_const.min continuous_id)
  have h0 : s.W 0=0 := by simpa [s] using hw0
  have hfr (t : ℝ≥0) (ht : s.life≤t) : s.W t=s.W s.life.toNNReal := by
    have ht' : T≤t := ENNReal.coe_le_coe.1 ht
    simp [s,min_eq_left ht']
  have he : s.path=(stopSt (stopF a.η T) T).path := path_congr rfl rfl
  rw [← he,hR s hs hc h0 hfr]
  rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_stopped_record_read
