import IGBlueprint.Lib.N29_4StoppedForcePrimitive
import IGBlueprint.Lib.N29_4ShiftSplit
import IGBlueprint.Lib.N29_4SampleBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.Sec7.PocketTraversal
open InteractingSLE.Sec7.PocketMartLife InteractingSLE.Sec7.PhaseSelFull

/-- Signed force densities split into the cumulative weight at zero and
bounded contributions from the separated marks. -/
theorem shifted_density_drift {w : Word} (hw : w.legal) {p : ℝ} (hp : 0 < p)
    (hsmall : ∀ s, 2+w.cum s 0 ∈ Ioc 0 (p/2)) {n : ℤ} (hn : n ≠ 0)
    {W L R : ℝ} (hLW : L < W) (hWR : W < R)
    {VL : Fin (w.left.length+1) → ℝ} {VR : Fin (w.right.length+1) → ℝ}
    (hL : ∀ i, augX w .left i = 0 → VL i = L)
    (hR : ∀ j, augX w .right j = 0 → VR j = R)
    {δ A : ℝ} (hδ : 0 < δ)
    (hsepL : ∀ i, augX w .left i ≠ 0 → δ ≤ W - VL i)
    (hsepR : ∀ j, augX w .right j ≠ 0 → δ ≤ VR j - W)
    (hA : (∑ i, |augRho w .left ((n:ℝ)*p) i|)+(∑ j, |augRho w .right ((n:ℝ)*p) j|) ≤ A)
    (hb : A/δ*(R-L) ≤ p) :
    let d := 2/(R-W)-2/(L-W)
    let h := -(1/2:ℝ)*((∑ i, augRho w .left ((n:ℝ)*p) i*(2/(VL i-W)))+
      ∑ j, augRho w .right ((n:ℝ)*p) j*(2/(VR j-W)))-2/(L-W)
    if 0 < n then h-((W-L)/(R-L))*d ≤ -(p/8)*d
      else (d-h)-(1-(W-L)/(R-L))*d ≤ -(p/8)*d := by
  let ρL := augRho w .left ((n:ℝ)*p)
  let ρR := augRho w .right ((n:ℝ)*p)
  let gL := fun i => 2/(VL i-W)
  let gR := fun j => 2/(VR j-W)
  let bL := ∑ i, if augX w .left i = 0 then 0 else ρL i*gL i
  let bR := ∑ j, if augX w .right j = 0 then 0 else ρR j*gR j
  let b := -(1/2:ℝ)*(bL+bR)
  have h0L : gL 0 = 2/(L-W) := congrArg (fun y : ℝ => 2/(y-W)) (hL 0 rfl)
  have h0R : gR 0 = 2/(R-W) := congrArg (fun y : ℝ => 2/(y-W)) (hR 0 rfl)
  have heL := augmented_zero_density_split w .left ((n:ℝ)*p) gL (fun i hi => by dsimp [gL]; rw [hL i hi,hL 0 rfl])
  have heR := augmented_zero_density_split w .right ((n:ℝ)*p) gR (fun j hj => by dsimp [gR]; rw [hR j hj,hR 0 rfl])
  have hbL : |bL| ≤ (∑ i, |ρL i|)*(2/δ) := by
    unfold bL
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · simp; positivity
    · apply remote_term_bound hδ
      rw [abs_of_nonpos (by linarith [hsepL i hi] : VL i-W ≤ 0)]
      linarith [hsepL i hi]
  have hbR : |bR| ≤ (∑ j, |ρR j|)*(2/δ) := by
    unfold bR
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    split_ifs with hj
    · simp; positivity
    · apply remote_term_bound hδ
      rw [abs_of_nonneg (by linarith [hsepR j hj] : 0 ≤ VR j-W)]
      exact hsepR j hj
  have hbb : |b| ≤ A/δ := by
    unfold b
    rw [abs_mul,abs_of_nonpos (by norm_num : -(1/2:ℝ) ≤ 0),neg_neg]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hbL hbR) (by norm_num)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 2/δ)
    calc
      _ = (1/2:ℝ)*(((∑ i, |ρL i|)+(∑ j, |ρR j|))*(2/δ)) := by ring
      _ ≤ (1/2:ℝ)*(A*(2/δ)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = A/δ := by ring
  have hb' : |b| *(R-L) ≤ p := (mul_le_mul_of_nonneg_right hbb (sub_nonneg.2 (hLW.le.trans hWR.le))).trans hb
  have hj := jacobi_physical_drift hp (hsmall .left) (hsmall .right) hLW hWR hb' hn
  change (if 0 < n then -(1/2:ℝ)*((∑ i, ρL i*gL i)+(∑ j, ρR j*gR j))-2/(L-W)-
      ((W-L)/(R-L))*(2/(R-W)-2/(L-W)) ≤ -(p/8)*(2/(R-W)-2/(L-W)) else _)
  have he : -(1/2:ℝ)*((∑ i, ρL i*gL i)+(∑ j, ρR j*gR j))-2/(L-W) =
      (2+w.cum .left 0-(n:ℝ)*p)/(W-L)-(w.cum .right 0+(n:ℝ)*p)/(R-W)+b := by
    dsimp [ρL,ρR]
    rw [heL,heR]
    change -(1/2:ℝ)*(((Side.left.sign*((n:ℝ)*p)+w.cum .left 0)*gL 0+bL)+
      ((Side.right.sign*((n:ℝ)*p)+w.cum .right 0)*gR 0+bR))-2/(L-W) = _
    rw [h0L,h0R]
    unfold b
    simp only [Side.sign]
    field_simp [(sub_pos.2 hLW).ne',(sub_neg.2 hLW).ne,(sub_pos.2 hWR).ne']
    ring
  have hd : 2/(R-W)-2/(L-W) = 2/(R-W)+2/(W-L) := by
    field_simp [(sub_pos.2 hLW).ne',(sub_neg.2 hLW).ne,(sub_pos.2 hWR).ne']
    ring
  split_ifs at hj ⊢ <;> rw [he,hd] <;> exact hj

end IGBlueprint.Lib.N29_4
