import IGBlueprint.Lib.N5_2WeightRead
import InteractingSLE.Spec.Sec5.Aux22ChartE

/-! The strict original-ray condition of boundary plans controls all
cumulatives of the initial word, including the sided limits at the seed
and at marked vertices. -/

set_option autoImplicit false
noncomputable section

open Set InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData
open scoped Classical

namespace IGBlueprint.Lib.N42_1PermittedWord

/-- In a permitted letter the cumulative at every mark is strictly above
the pinning threshold, since the outward one-sided limit is attained
on an unmarked original interval. -/
theorem initial_cum_gt_crit {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (θ : ℝ)
    (h : ∀ s : Side, ∀ y ∈ s.ray, y ∉ b.changes →
      avoid k - 2 < -1+s.sign*(b.value y+θ*chi k)/lam k) :
    ∀ s : Side, ∀ r : ℝ, 0 ≤ r → crit k < (b.word k 0 θ).cum s r := by
  intro s r hr
  cases s with
  | left =>
    rw [N5_2.left_cum_height hk hb 0 θ hr,zero_sub]
    obtain ⟨lo,hlo,hl⟩ := Sec5.Aux22ChartE.exists_forall_Ioo_eq_leftLim hb (-r)
    obtain ⟨y,hy1,hy2,hyJ⟩ := Sec4.exists_mem_Ioo_not_mem b.changes hlo
    have hy : y ∈ Side.left.ray := by unfold Side.ray Side.sign; change 0 < -1*y; linarith
    have hp := h .left y hy hyJ
    rw [hl y ⟨hy1,hy2⟩] at hp
    simp only [crit,avoid,Side.sign,Sec4.cumWeightLeft,chi] at hp ⊢
    have he : -1*(leftLim b.value (-r)+θ*QuantumZipper.chiC k)/lam k =
        -(leftLim b.value (-r)+θ*QuantumZipper.chiC k)/lam k := by ring
    rw [he] at hp
    linarith
  | right =>
    rw [N5_2.right_cum_height hk hb 0 θ hr,zero_add]
    obtain ⟨hi,hhi,hl⟩ := Sec5.Aux22ChartE.exists_forall_Ioo_eq_rightLim hb r
    obtain ⟨y,hy1,hy2,hyJ⟩ := Sec4.exists_mem_Ioo_not_mem b.changes hhi
    have hy : y ∈ Side.right.ray := by unfold Side.ray Side.sign; change 0 < 1*y; linarith
    have hp := h .right y hy hyJ
    rw [hl y ⟨hy1,hy2⟩] at hp
    simp only [crit,avoid,Side.sign,Sec4.cumWeightRight,chi,one_mul] at hp ⊢
    linarith

end IGBlueprint.Lib.N42_1PermittedWord

#print axioms IGBlueprint.Lib.N42_1PermittedWord.initial_cum_gt_crit
