import IGBlueprint.Lib.N4_1ClosedForcePath
import InteractingSLE.Spec.ZhanGT4.A1SeedGeomOrder
import IGBlueprint.Lib.N15_1Markov

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open IGBlueprint InteractingSLE
namespace IGBlueprint.Lib.N4_1

/-- An unswallowed real solution preserves its strict comparison with
each closed force coordinate, even if that coordinate hits the driver. -/
theorem surviving_force_comparisons {W u v : ℝ → ℝ} {T : ℝ}
    (hW : Continuous W) (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (huc : ClosedForce W u T) (hvc : ClosedForce W v T)
    (hsafe : ∀ r∈Icc 0 T, u r≠W r) (h0 : u 0≠v 0) :
    ∀ r∈Icc 0 T, (u r<v r ↔ u 0<v 0) ∧ (v r<u r ↔ v 0<u 0) := by
  have h₁ : u 0<v 0 → ∀ r∈Icc 0 T, u r<v r := by
    intro h
    exact ZhanGT4.A1SeedGeom.forceCoord_lt_of_lt_of_meet hW.continuousOn hu hv
      (fun r hr _ => hsafe r (Ioc_subset_Icc_self hr))
      (fun r hr => huc.integral.mono_set (by rw [uIcc_of_le hr.1,uIcc_of_le (hr.1.trans hr.2)]; exact Icc_subset_Icc_right hr.2))
      huc.eq
      (fun r hr => hvc.integral.mono_set (by rw [uIcc_of_le hr.1,uIcc_of_le (hr.1.trans hr.2)]; exact Icc_subset_Icc_right hr.2))
      hvc.eq h
  have h₂ : v 0<u 0 → ∀ r∈Icc 0 T, v r<u r := by
    intro h
    exact ZhanGT4.A1SeedGeom.forceCoord_lt_of_lt_of_meet hW.continuousOn hv hu
      (fun r hr he => by rw [he]; exact hsafe r (Ioc_subset_Icc_self hr))
      (fun r hr => hvc.integral.mono_set (by rw [uIcc_of_le hr.1,uIcc_of_le (hr.1.trans hr.2)]; exact Icc_subset_Icc_right hr.2))
      hvc.eq
      (fun r hr => huc.integral.mono_set (by rw [uIcc_of_le hr.1,uIcc_of_le (hr.1.trans hr.2)]; exact Icc_subset_Icc_right hr.2))
      huc.eq h
  intro r hr
  rcases lt_or_gt_of_ne h0 with h|h
  · exact ⟨iff_of_true (h₁ h r hr) h,iff_of_false (not_lt_of_gt (h₁ h r hr)) (not_lt_of_gt h)⟩
  · exact ⟨iff_of_false (not_lt_of_gt (h₂ h r hr)) (not_lt_of_gt h),iff_of_true (h₂ h r hr) h⟩

/-- The restarted boundary height at a surviving real point away from
the initial marks is exactly its original boundary height. -/
theorem surviving_force_heights {W u : ℝ → ℝ} {T : ℝ} {nL nR : ℕ}
    {vL : Fin nL → ℝ → ℝ} {vR : Fin nR → ℝ → ℝ}
    (hW : Continuous W) (hu : ContinuousOn u (Icc 0 T))
    (huc : ClosedForce W u T) (hsafe : ∀ r∈Icc 0 T, u r≠W r)
    (hLc : ∀ i, ContinuousOn (vL i) (Icc 0 T)) (hRc : ∀ i, ContinuousOn (vR i) (Icc 0 T))
    (hL : ∀ i, ClosedForce W (vL i) T) (hR : ∀ i, ClosedForce W (vR i) T)
    (hL0 : ∀ i, u 0≠vL i 0) (hR0 : ∀ i, u 0≠vR i 0)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (q : ℝ)
    {r : ℝ} (hr : r∈Icc 0 T) (hW0 : W 0=0)
    (hsign : u r-W r<0 ↔ u 0<0) :
    forceBoundaryData q ρL ρR (fun i => vL i r-W r) (fun i => vR i r-W r) (u r-W r)=
      forceBoundaryData q ρL ρR (fun i => vL i 0) (fun i => vR i 0) (u 0) ∧
      (u r-W r∉forceJumpSet (fun i => vL i r-W r) (fun i => vR i r-W r)) := by
  have hleft (i : Fin nL) := surviving_force_comparisons hW hu (hLc i) huc (hL i) hsafe (hL0 i) r hr
  have hright (i : Fin nR) := surviving_force_comparisons hW hu (hRc i) huc (hR i) hsafe (hR0 i) r hr
  have hneL (i : Fin nL) : u r≠vL i r := by
    rcases lt_or_gt_of_ne (hL0 i) with h|h
    · exact (hleft i).1.mpr h |>.ne
    · exact ((hleft i).2.mpr h).ne.symm
  have hneR (i : Fin nR) : u r≠vR i r := by
    rcases lt_or_gt_of_ne (hR0 i) with h|h
    · exact (hright i).1.mpr h |>.ne
    · exact ((hright i).2.mpr h).ne.symm
  have hlf : Finset.univ.filter (fun i => u r-W r<vL i r-W r)=
      Finset.univ.filter (fun i => u 0<vL i 0) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,sub_lt_sub_iff_right]
    exact (hleft i).1
  have hrf : Finset.univ.filter (fun i => vR i r-W r≤u r-W r)=
      Finset.univ.filter (fun i => vR i 0≤u 0) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,sub_le_sub_iff_right]
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq]
    simp only [(hneR i).symm, (hR0 i).symm,or_false]
    exact (hright i).2
  refine ⟨?_,?_⟩
  · unfold forceBoundaryData
    rw [hlf,hrf]
    by_cases h : u 0<0
    · rw [if_pos (hsign.mpr h),if_pos h]
    · rw [if_neg (mt hsign.mp h),if_neg h]
  · simp only [forceJumpSet,mem_insert_iff,mem_union,mem_range,not_or]
    refine ⟨sub_ne_zero.mpr (hsafe r hr),?_,?_⟩
    · rintro ⟨i,hi⟩; exact hneL i (by linarith)
    · rintro ⟨i,hi⟩; exact hneR i (by linarith)

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.surviving_force_comparisons
#print axioms IGBlueprint.Lib.N4_1.surviving_force_heights
