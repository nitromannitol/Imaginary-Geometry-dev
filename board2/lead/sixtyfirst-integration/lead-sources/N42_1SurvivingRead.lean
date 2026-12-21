import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1SurvivingMean
import IGBlueprint.Lib.N14_1OpeningMatch

/-! Real points surviving the closed stop retain the exact old height and
side. Thus an old protected bank keeps its cumulative at every later angle
when it survives in the next active chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SurvivingRead

open QuantumZipper InteractingSLE IGBlueprint.Lib.N4_1

/-- The strict old unmarked real reading survives unchanged as an unmarked
reading in the actual stopped force word. -/
theorem surviving_read {k : ℝ} {a : Stage} {w : Word} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {x : ℝ} (hx : x ∉ w.marks)
    {u : ℝ → ℂ} (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u) :
    (a.reword w T).heights k (u T).re = w.heights k x ∧
      (u T).re ∉ (a.reword w T).marks ∧ ((u T).re < 0 ↔ x < 0) := by
  let W := a.toDrive.realDriver
  have hW := hf.1
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  let V := fun r : ℝ => (u r).re+W r
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact mem_insert _ _)
  obtain ⟨hVc,hV,hV0,hSafe,hSide⟩ := real_forward_closed hWc hW0 (NNReal.coe_pos.2 hT) hx0 hu
  change V 0=x at hV0
  have hL (i : Fin w.left.length) : Continuous (a.toDrive.left w i) := hf.2.1 _ _
  have hR (i : Fin w.right.length) : Continuous (a.toDrive.right w i) := hf.2.1 _ _
  obtain ⟨hLf,hRf⟩ := closed_forces_of_local_path hT (hp.isSLEPathUpTo hTl) hL hR
  have hL0 (i : Fin w.left.length) : a.toDrive.left w i 0 = w.xL i := hp.2.1 i
  have hR0 (i : Fin w.right.length) : a.toDrive.right w i 0 = w.xR i := hp.2.2.1 i
  have hLne (i : Fin w.left.length) : V 0≠a.toDrive.left w i ((0:ℝ).toNNReal) := by
    rw [hV0,Real.toNNReal_zero,hL0 i]
    intro h
    exact hx (Or.inr (Or.inl ⟨i,h.symm⟩))
  have hRne (i : Fin w.right.length) : V 0≠a.toDrive.right w i ((0:ℝ).toNNReal) := by
    rw [hV0,Real.toNNReal_zero,hR0 i]
    intro h
    exact hx (Or.inr (Or.inr ⟨i,h.symm⟩))
  have hsg : V T-W T<0 ↔ V 0<0 := by rw [hV0]; exact hSide T ⟨T.coe_nonneg,le_rfl⟩
  obtain ⟨hheight,hmark⟩ := surviving_force_heights hWc hVc hV hSafe
    (fun i => ((hL i).comp continuous_real_toNNReal).continuousOn)
    (fun i => ((hR i).comp continuous_real_toNNReal).continuousOn)
    hLf hRf hLne hRne w.ρL w.ρR k (r:=(T:ℝ)) ⟨T.coe_nonneg,le_rfl⟩ hW0 hsg
  have hVs : V T-W T=(u T).re := add_sub_cancel_right _ _
  change forceBoundaryData k w.ρL w.ρR
    (fun i => a.toDrive.left w i (T:ℝ).toNNReal-W T)
    (fun j => a.toDrive.right w j (T:ℝ).toNNReal-W T) (V T-W T)=
    forceBoundaryData k w.ρL w.ρR (fun i => a.toDrive.left w i (0:ℝ).toNNReal)
      (fun j => a.toDrive.right w j (0:ℝ).toNNReal) (V 0) at hheight
  rw [hVs,hV0] at hheight
  rw [hVs] at hmark hsg
  simp only [Function.comp_apply,Real.toNNReal_coe,Real.toNNReal_zero,hL0,hR0,W,Drive.realDriver] at hheight hmark
  refine ⟨?_,?_,by simpa [hV0] using hsg⟩
  · rw [reword_boundary_data]; exact hheight
  · rw [reword_boundary_marks]; exact hmark

/-- If the old real point is unmarked, its outward cumulative is also
unchanged. This is the input for the protected-angle induction. -/
theorem surviving_cum {k : ℝ} (hk : 0<k) {a : Stage} {w : Word} {β : ℝ≥0 → ℝ}
    (hw : w.ordered) (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ}
    (hx : x ∉ w.marks) (hs : x ∈ s.ray) {u : ℝ → ℂ}
    (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u) :
    (u T).re ∈ s.ray ∧ (u T).re ∉ (a.reword w T).marks ∧
    (a.reword w T).cum s |(u T).re|=w.cum s |x| := by
  obtain ⟨he,hm,hsg⟩ := surviving_read hf hp hT hTl hx hu
  have hord := (terminal_force_order hf hp hT hTl).1
  have hlam : lam k ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos hk).ne'
  rw [N14_1.heights_of_unmarked_cum hord k hm,N14_1.heights_of_unmarked_cum hw k hx] at he
  cases s with
  | left =>
    have hleft : x < 0 := by simpa [Side.ray,Side.sign] using hs
    have hleft' := hsg.mpr hleft
    rw [if_pos hleft',if_pos hleft] at he
    refine ⟨by simpa [Side.ray,Side.sign] using hleft',hm,?_⟩
    exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hlam) he)
  | right =>
    have hright : 0 < x := by simpa [Side.ray,Side.sign] using hs
    have hn : ¬ (u T).re<0 := mt hsg.mp (not_lt.2 hright.le)
    have hne : (u T).re ≠ 0 := fun h => hm (by rw [h]; exact mem_insert _ _)
    rw [if_neg hn,if_neg (not_lt.2 hright.le)] at he
    refine ⟨by simpa [Side.ray,Side.sign] using lt_of_le_of_ne (le_of_not_gt hn) hne.symm,hm,?_⟩
    exact add_left_cancel (mul_left_cancel₀ hlam he)

end IGBlueprint.Lib.N42_1SurvivingRead

#print axioms IGBlueprint.Lib.N42_1SurvivingRead.surviving_read
#print axioms IGBlueprint.Lib.N42_1SurvivingRead.surviving_cum
