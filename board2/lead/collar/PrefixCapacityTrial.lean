import IGBlueprint.Lib.N4_1StoppedRecordRead
import IGBlueprint.Lib.N4_1FiniteCurve
import IGBlueprint.Lib.N4_1DirectedCapacity

/-! Equal closed directed prefixes of generated stages force equality
of their capacity horizons and their entire closed driver prefixes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint PathMeasurable N4_1Cut

theorem stopped_stage_same_path {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0=0) (hV0 : b.W 0=0)
    {S T : ℝ≥0} (hS : 0<S) (hSl : (S:ℝ≥0∞)≤a.life) (hTl : (T:ℝ≥0∞)≤b.life)
    (he : (actualStoppedStage a S).path=(actualStoppedStage b T).path) :
    S=T ∧ EqOn a.W b.W (Icc 0 S) ∧ EqOn a.η b.η (Icc 0 S) := by
  let A := actualStoppedStage a S
  let B := actualStoppedStage b T
  have hA := generated_actualStoppedStage ha hW hSl
  have hB := generated_actualStoppedStage hb hV hTl
  have hAc : Continuous A.W := hW.comp (continuous_const.min continuous_id)
  have hBc : Continuous B.W := hV.comp (continuous_const.min continuous_id)
  have hA0 : A.W 0=0 := by simpa [A] using hW0
  have hB0 : B.W 0=0 := by simpa [B] using hV0
  obtain ⟨hl,het⟩ := directed_life_eta_eq_of_path_eq hA hB hAc hBc hA0 hB0 he
  have hST : S=T := ENNReal.coe_inj.1 hl
  have hwt := N4_5CapacityRead.driver_eq_before_end hA hB hAc hBc hA0 hB0 hl het
  have hW' : EqOn a.W b.W (Ico 0 S) := by
    intro t ht
    have hh := hwt (show (t:ℝ≥0∞)<A.life from ENNReal.coe_lt_coe.2 ht.2)
    simpa [A,B,min_eq_right ht.2.le,←hST] using hh
  have hη' : EqOn a.η b.η (Ico 0 S) := by
    intro t ht
    have hh := het (show (t:ℝ≥0∞)<A.life from ENNReal.coe_lt_coe.2 ht.2)
    change a.η (min S t)=b.η (min T t) at hh
    simpa [←hST,min_eq_right ht.2.le] using hh
  refine ⟨hST, ?_,?_⟩
  · have h := hW'.closure hW hV
    rwa [closure_Ico hS.ne] at h
  · have h := hη'.closure (N4_3Start.eta_continuous ha)
      (N4_3Start.eta_continuous hb)
    rwa [closure_Ico hS.ne] at h

theorem stopped_stage_path_of_clock {a : Stage} (ha : a.generated) (hW : Continuous a.W)
    {S T : ℝ≥0} (hS : 0<S) (hSl : (S:ℝ≥0∞)≤a.life) (hT : 0<T)
    {s : ℝ≥0 → ℝ≥0} (hs : ContinuousOn s (Icc 0 T)) (hsm : MonotoneOn s (Icc 0 T))
    (hs0 : s 0=0) (hsT : s T=S) {ζ : ℝ≥0 → ℂ} (hζ : ContinuousOn ζ (Icc 0 T))
    (he : ∀ t∈Icc 0 T, a.η (s t)=ζ t) :
    (actualStoppedStage a S).path=Curve.ofFun (fun u => pt (ζ ((T:ℝ)*u).toNNReal)) := by
  refine finite_stage_path_of_clock (generated_actualStoppedStage ha hW hSl) hS rfl hT hs hsm hs0 hsT hζ ?_
  intro t ht
  change a.η (min S (s t))=ζ t
  rw [min_eq_right (hsT ▸ hsm ht ⟨bot_le,le_rfl⟩ ht.2)]
  exact he t ht

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.stopped_stage_same_path
#print axioms IGBlueprint.Lib.N4_1.stopped_stage_path_of_clock
