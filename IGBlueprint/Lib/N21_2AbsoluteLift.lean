import IGBlueprint.Lib.N21_2AssemblyRestart

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

def cutAbsoluteLift (p : Seed) (n : ℕ) (x : EntranceSample) : PlaneField :=
  shift x.2 (physicalAt p (-(n:ℝ)) (entranceWindow n) (sequenceCut n x.1) (entranceAnchorAt n)-x.2 entrancePlaneAnchor)

theorem aemeasurable_cutAbsoluteLift (p : Seed) (hp : p.good) (n : ℕ)
    {Q : Measure EntranceSample} (hQ : (Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw) :
    AEMeasurable (cutAbsoluteLift p n) Q := by
  let U := sequenceCut n ∘ (Prod.fst : EntranceSample→EntranceSequence)
  have hm : Measurable U := (measurable_sequenceCut n).comp measurable_fst
  have hP := aemeasurable_exterior_pull hp hQ (-(n:ℝ)) (entranceWindow n) (fun e he=>entranceWindow_subset_exterior he n)
  have hval := (measurable_distOn_apply (entranceAnchorAt n)).comp_aemeasurable (hP.comp_measurable hm)
  exact measurable_shift_eval.comp_aemeasurable
    ((hval.sub ((measurable_distOn_apply entrancePlaneAnchor).comp measurable_snd).aemeasurable).prodMk measurable_snd.aemeasurable)

/-- The absolute lift recovered from the common physical anchor
agrees with the absolute disk cut on the entire exterior. -/
theorem cutAbsoluteLift_restrict (p : Seed) (hp : p.good) (n : ℕ) (x : EntranceSample)
    (he : (sequenceCut n x.1).1.generated)
    (hExt : reduceField p.r (restrictField (physicalExterior (sequenceCut n x.1).1 (-(n:ℝ))) x.2)=
      reduceField p.r (physicalAt p (-(n:ℝ)) (physicalExterior (sequenceCut n x.1).1 (-(n:ℝ))) (sequenceCut n x.1))) :
    reduceField p.r (cutAbsoluteLift p n x)=reduceField p.r x.2 ∧
    restrictField (physicalExterior (sequenceCut n x.1).1 (-(n:ℝ))) (cutAbsoluteLift p n x)=
      physicalAt p (-(n:ℝ)) (physicalExterior (sequenceCut n x.1).1 (-(n:ℝ))) (sequenceCut n x.1) := by
  let e := (sequenceCut n x.1).1
  let V := physicalExterior e (-(n:ℝ))
  have hV : points V=e.exterior (-(n:ℝ)) := points_physicalExterior he _
  have hNV : entranceWindow n ≤ V := by
    change points (entranceWindow n)⊆points V
    rw [hV]
    exact entranceWindow_subset_exterior he n
  obtain ⟨j,hj⟩ := reduce_eq_iff_window.mp hExt
  change physicalAt p (-(n:ℝ)) V (sequenceCut n x.1)=shift (restrictField V x.2) (j*p.r) at hj
  have h := congrArg (restrictField (entranceWindow n)) hj
  change restrictField (entranceWindow n) (physicalAt p (-(n:ℝ)) V (sequenceCut n x.1))=restrictField (entranceWindow n) (shift (restrictField V x.2) (j*p.r)) at h
  rw [restrict_shift hNV,restrictField_trans hNV le_top,physicalAt_restrict hNV he (le_of_eq hV)] at h
  have h' := congrArg (fun g : Fld (entranceWindow n)=>g (entranceAnchorAt n)) h
  rw [shift_apply_window,mass_entranceAnchorAt,mul_one,N2_3R.restrictField_apply le_top,entrancePlaneAnchor_eq] at h'
  have hc : physicalAt p (-(n:ℝ)) (entranceWindow n) (sequenceCut n x.1) (entranceAnchorAt n)-x.2 entrancePlaneAnchor=(j:ℝ)*p.r := by linarith
  unfold cutAbsoluteLift
  rw [hc]
  exact ⟨(Quot.sound ⟨j,rfl⟩).symm,by rw [restrict_shift le_top];exact hj.symm⟩

theorem normalHeight_plane (p : Seed) (e : PlaneRay) (s : ℝ) (T : ℝ≥0) :
    normalHeight p ((e.inward s).W T)=
      -(((e.U (s+T)-fracTurn (e.U (s+T)))-(e.U s-fracTurn (e.U s)))/(2*π))*p.r := by
  rw [normalHeight,(normalized_cutWord p e s T).1]
  unfold PlaneRay.w PlaneRay.inward
  dsimp
  unfold PlaneRay.w
  ring

/-- Adjacent absolute lifts differ by the exact chart-normalization
turn, read entirely from their intervening plane path. -/
theorem cutAbsoluteLift_step (p : Seed) (hp : p.good) (n : ℕ) (x : EntranceSample)
    (he : ∀ n,(sequenceCut n x.1).1.generated)
    (hT : ∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    cutAbsoluteLift p n x=shift (cutAbsoluteLift p (n+1) x)
      (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1)) := by
  let e := (sequenceCut n x.1).1
  have heq : (sequenceCut (n+1) x.1).1=e := congrArg decodePlane (hT n).1
  let s : ℝ := -((n+1:ℕ):ℝ)
  have ht : s+((1:ℝ≥0):ℝ)=-(n:ℝ) := by dsimp [s];push_cast;ring
  have hV : points (entranceWindow n)⊆e.exterior (-(n:ℝ)) := entranceWindow_subset_exterior (he n) n
  have hS : points (entranceWindow n)⊆e.exterior (s+(1:ℝ≥0)) := ht.symm ▸ hV
  have hPull := exterior_pull_step (he n) p s 1 (entranceWindow n) hS (x.1 (n+1)).2
  rw [ht] at hPull
  have hRes := physicalAt_restrict (p:=p) (entranceWindow_mono (Nat.le_succ n)) (he (n+1)) (entranceWindow_subset_exterior (he (n+1)) (n+1))
  have hA := congrArg (fun g : Fld (entranceWindow n)=>g (entranceAnchorAt n)) hRes
  rw [N2_3R.restrictField_apply (entranceWindow_mono (Nat.le_succ n))] at hA
  have hTest : asTest (entranceWindow (n+1)) (entranceAnchorAt n)=entranceAnchorAt (n+1) := by
    ext z
    rw [asTest_apply_of_le (entranceWindow_mono (Nat.le_succ n)),entranceAnchorAt,entranceAnchorAt,
      asTest_apply_of_le (entranceWindow_mono (Nat.zero_le n)),asTest_apply_of_le (entranceWindow_mono (Nat.zero_le (n+1)))]
  rw [hTest] at hA
  have hEq : physicalAt p (-(n:ℝ)) (entranceWindow n) (sequenceCut n x.1)=
      shift (physicalAt p s (entranceWindow n) (sequenceCut (n+1) x.1)) (normalHeight p ((e.inward s).W 1)) := by
    change pullAdd (entranceWindow n) (e.jCoord (-(n:ℝ))) (e.chartTerm p (-(n:ℝ))) (x.1 n).2=_
    rw [(hT n).2,exterior_pull_shift (he n) p (-(n:ℝ)) _ hV,hPull]
    change _=shift (pullAdd (entranceWindow n) ((sequenceCut (n+1) x.1).1.jCoord s)
      ((sequenceCut (n+1) x.1).1.chartTerm p s) (x.1 (n+1)).2) _
    rw [heq]
  unfold cutAbsoluteLift
  rw [hEq,shift_apply_window,mass_entranceAnchorAt,mul_one,shift_shift_window,hA]
  congr 1
  ring

end IGBlueprint.Lib.N21_2
