import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Sec7.ContinuityProb2Restart

/-! A finite actual generating prefix has a measurable frozen stage
representative. This supplies the reference version even on an
exceptional null event of the continued SLE. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology Filter InteractingSLE Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} [MeasurableSpace Ω] {v : Word} {S : Ω → ℝ≥0}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin v.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin v.right.length → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 800000 in
theorem ambient_prefix_stage
    (hS : Measurable S) (hSp : ∀ ω, 0<S ω)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω,W 0 ω=0)
    (hLm : ∀ i t, Measurable (VL i t)) (hLc : ∀ i ω, Continuous (VL i · ω))
    (hRm : ∀ i t, Measurable (VR i t)) (hRc : ∀ i ω, Continuous (VR i · ω))
    (hgen : ∀ ω, ∃ η, IsGeneratingTrace (W · ω) (S ω) η) :
    ∃ Y : Ω → Stage, Measurable Y ∧ ∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen v ∧ (Y ω).life=S ω ∧
      (∀ t ≤ S ω, (Y ω).W t=W t ω ∧ (∀ i, (Y ω).toDrive.left v i t=VL i t ω) ∧
        ∀ j, (Y ω).toDrive.right v j t=VR j t ω) := by
  let p (ω : Ω) : N2_3.Paths v := ((S ω:ℝ≥0∞),(fun t => W t ω),fun i t => VL i t ω,fun i t => VR i t ω)
  have hp : Measurable p := (measurable_coe_nnreal_ennreal.comp hS).prodMk
    ((measurable_pi_iff.2 hWm).prodMk ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 (hLm i)).prodMk
      (measurable_pi_iff.2 fun j => measurable_pi_iff.2 (hRm j))))
  let Y := N2_3.stageOfPaths v ∘ p
  refine ⟨Y,N2_3.measurable_stageOfPaths.comp hp,fun ω => ?_⟩
  have hfr (x : ℝ) (f : ℝ≥0 → ℝ) (hc : Continuous f) : StageLaw.frzPath x (S ω) f=f ∘ fun t => min t (S ω) := by
    refine N2_3.frzPath_of_frozen (hc.comp (continuous_id.min continuous_const)) (fun t ht => ?_)
      (fun ht => False.elim ((hSp ω).ne' (ENNReal.coe_eq_zero.1 ht))) (fun t ht => ?_)
    · simp only [Function.comp_apply,ENNReal.toNNReal_coe,min_self,min_eq_right (ENNReal.coe_le_coe.1 ht)]
    · simp only [Function.comp_apply,min_eq_left (ENNReal.coe_lt_coe.1 ht).le]
  have hw : (Y ω).W=fun t => W (min t (S ω)) ω := hfr 0 (W · ω) (hWc ω)
  have hL (i : Fin v.left.length) : (Y ω).toDrive.left v i=fun t => VL i (min t (S ω)) ω := by
    change StageLaw.mkV v (S ω) (fun i t => VL i t ω) (fun i t => VR i t ω) .left i.val=_
    simp only [StageLaw.mkV,dif_pos i.isLt,Fin.eta]
    exact hfr (v.xL i) (VL i · ω) (hLc i ω)
  have hR (i : Fin v.right.length) : (Y ω).toDrive.right v i=fun t => VR i (min t (S ω)) ω := by
    change StageLaw.mkV v (S ω) (fun i t => VL i t ω) (fun i t => VR i t ω) .right i.val=_
    simp only [StageLaw.mkV,dif_pos i.isLt,Fin.eta]
    exact hfr (v.xR i) (VR i · ω) (hRc i ω)
  have hlife : (Y ω).life=(S ω:ℝ≥0∞) := rfl
  have hcont := (N2_3.continuous_stageOfPaths (p ω)).1
  have hzero : (Y ω).W 0=0 := by rw [hw]; simpa using hW0 ω
  obtain ⟨η,hη⟩ := hgen ω
  have hgen' : IsGeneratingTrace (Y ω).W (Y ω).life η := by
    rw [hlife]
    exact Sec7.IsGeneratingTrace.congr_lt hη (fun t ht => by simp only [hw,min_eq_left (ENNReal.coe_lt_coe.1 ht).le])
  have hg : (Y ω).generated := StageLaw.generated_ctrace hgen' hcont.1 hzero (fun h => False.elim (ENNReal.coe_ne_top (hlife.symm.trans h)))
  have hpad (e : Side) (i : ℕ) (hi : (v.atSide e).length ≤ i) : (Y ω).V e i=0 := by
    cases e
    · have hi' : ¬i<v.left.length := not_lt_of_ge hi
      change StageLaw.mkV v (S ω) (fun i t => VL i t ω) (fun i t => VR i t ω) .left i=0
      simp [StageLaw.mkV,hi']
    · have hi' : ¬i<v.right.length := not_lt_of_ge hi
      change StageLaw.mkV v (S ω) (fun i t => VL i t ω) (fun i t => VR i t ω) .right i=0
      simp [StageLaw.mkV,hi']
  refine ⟨hg,⟨hcont.1,hcont.2,hpad,fun t ht => ?_⟩,hlife,fun t ht => ?_⟩
  · have ht' : S ω ≤ t := ENNReal.coe_le_coe.1 (by simpa only [hlife] using ht)
    refine ⟨by simp only [hw,hlife,ENNReal.toNNReal_coe,min_eq_right ht',min_self],fun e i => ?_⟩
    by_cases hi : i<(v.atSide e).length
    · cases e
      · have h := hL ⟨i,hi⟩
        change (Y ω).toDrive.left v ⟨i,hi⟩ t=(Y ω).toDrive.left v ⟨i,hi⟩ _
        simp only [h,hlife,ENNReal.toNNReal_coe,min_eq_right ht',min_self]
      · have h := hR ⟨i,hi⟩
        change (Y ω).toDrive.right v ⟨i,hi⟩ t=(Y ω).toDrive.right v ⟨i,hi⟩ _
        simp only [h,hlife,ENNReal.toNNReal_coe,min_eq_right ht',min_self]
    · rw [hpad e i (le_of_not_gt hi)]
      rfl
  · exact ⟨by simp only [hw,min_eq_left ht],fun i => by simp only [hL i,min_eq_left ht],fun j => by simp only [hR j,min_eq_left ht]⟩

end IGBlueprint.Lib.N4_1
