import InteractingSLE.Spec.Sec6.Aux36Face
import InteractingSLE.Foundations.PrimeEnd.Jordan

/-! The bounded open side of a half-plane Jordan curve with a real
interval as its real boundary is already filled within the half-plane.
This controls filled hulls even when the observed trace has contacts. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex Bornology
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem fillH_closure_of_jordan_frontier {D : Set ℂ} (hDo : IsOpen D)
    (hDc : IsConnected D) (hDb : IsBounded D) (hDH : D ⊆ H)
    (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier D))
    {l r : ℝ} (hJR : ∀ x : ℝ, (x : ℂ) ∈ frontier D ↔ x ∈ Icc l r) :
    fillH (closure D) = closure D ∩ H := by
  let J := frontier D
  have hJH : J ⊆ Hbar := by
    refine frontier_subset_closure.trans (closure_minimal ?_ ?_)
    · exact fun z hz => (show 0 < z.im from hDH hz).le
    · exact isClosed_le continuous_const continuous_im
  obtain ⟨z,hz⟩ := hDc.nonempty
  have hzJ : z ∈ Jᶜ := by
    rw [mem_compl_iff,show J = frontier D from rfl,frontier,hDo.interior_eq]
    exact fun h => h.2 hz
  have hcomp : connectedComponentIn Jᶜ z = D := connectedComponentIn_compl_frontier_eq hDo hDc hz
  have hbound : IsBounded (connectedComponentIn Jᶜ z) := by rw [hcomp]; exact hDb
  have hDeq : D = Sec6.innerSide J := hcomp.symm.trans (Sec6.eq_innerSide_of_isBounded hJ hJH hzJ hbound)
  have hO : H \ closure D = Sec6.outerSide J ∩ H := by
    ext w
    constructor
    · rintro ⟨hwH,hw⟩
      have hwJ : w ∈ Jᶜ := fun h => hw (frontier_subset_closure h)
      rw [Sec6.compl_eq_innerSide_union_outerSide] at hwJ
      refine ⟨hwJ.resolve_left ?_,hwH⟩
      rw [← hDeq]
      exact fun h => hw (subset_closure h)
    · rintro ⟨hw,hwH⟩
      refine ⟨hwH,?_⟩
      rw [closure_eq_self_union_frontier]
      rintro (h|h)
      · have hinner : w ∈ Sec6.innerSide J := hDeq ▸ h
        exact hinner.2 hw
      · exact Sec6.outerSide_subset_compl hw h
  have hp : IsPreconnected (H \ closure D) := by
    rw [hO]
    exact Sec6.isPreconnected_outerSide_inter_H hJ hJH hJR
  have hunb : ¬ IsBounded (H \ closure D) := by
    intro h
    obtain ⟨M,hM⟩ := (h.union hDb.closure).exists_norm_le
    let w := ((|M|+1 : ℝ) : ℂ) * I
    have hwH : w ∈ H := by
      change 0 < w.im
      simp [w,Complex.mul_im]
      positivity
    have hw : w ∈ (H \ closure D) ∪ closure D := by
      by_cases hw : w ∈ closure D
      · exact Or.inr hw
      · exact Or.inl ⟨hwH,hw⟩
    have hn := hM w hw
    have he : ‖w‖ = |M|+1 := by
      dsimp [w]
      rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [he] at hn
    linarith [le_abs_self M]
  unfold fillH
  rw [closure_closure]
  ext w
  constructor
  · rintro ⟨hwH,hw|hw⟩
    · exact ⟨hw,hwH⟩
    · by_contra h
      have hmem : w ∈ H \ closure D := ⟨hwH,fun hwc => h ⟨hwc,hwH⟩⟩
      exact hunb (hw.subset (hp.subset_connectedComponentIn hmem Subset.rfl))
  · rintro ⟨hw,hwH⟩
    exact ⟨hwH,Or.inl hw⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.fillH_closure_of_jordan_frontier
