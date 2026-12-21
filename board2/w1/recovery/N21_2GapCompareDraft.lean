import IGBlueprint.Lib.GapPath
import IGBlueprint.Lib.N20_1V

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N21_2

open IGBlueprint.Lib.GapContraction

/-- Common-driver gap differences contract throughout a finite interval,
including endpoint occupation of measure zero. -/
theorem abs_gapDiff_antitone {X Y : ℝ → ℝ} {T : ℝ} (hT : 0≤T)
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hInterior : ∀ᵐ u ∂volume.restrict (Icc 0 T),X u∈Ioo 0 (2*π) ∧ Y u∈Ioo 0 (2*π))
    (hInt : IntervalIntegrable (fun u => Real.cot (X u/2)-Real.cot (Y u/2)) volume 0 T)
    (hEq : ∀ u∈Icc 0 T,X u-Y u=X 0-Y 0+∫ v in (0:ℝ)..u,Real.cot (X v/2)-Real.cot (Y v/2)) :
    AntitoneOn (fun t => |X t-Y t|) (Icc 0 T) := by
  let f (u : ℝ) := Real.cot (X u/2)-Real.cot (Y u/2)
  let D (u : ℝ) := X 0-Y 0+∫ v in (0:ℝ)..u,f v
  have hD (u : ℝ) (hu : u∈Icc 0 T) : D u=X u-Y u := (hEq u hu).symm
  intro s hs t ht hst
  have hsub : uIcc s t⊆uIcc 0 T := by
    rw [uIcc_of_le hst,uIcc_of_le hT]
    exact Icc_subset_Icc hs.1 ht.2
  have hAC : AbsolutelyContinuousOnInterval D s t :=
    (LipschitzWith.const (X 0-Y 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((hInt.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).mono hsub)
  have hFTC := (hAC.mul hAC).integral_deriv_eq_sub
  have hder := hInt.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Icc] at hInterior
  have hneg : ∀ᵐ u ∂volume.restrict (Icc s t),deriv (D*D) u≤0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hInterior,hder] with u hu hd hu'
    have hU : u∈Icc 0 T := ⟨hs.1.trans hu'.1,hu'.2.trans ht.2⟩
    have hU' : u∈uIcc 0 T := by rw [uIcc_of_le hT];exact hU
    have hDD : HasDerivAt D (f u) u := (hd hU' 0 left_mem_uIcc).const_add _
    rw [(hDD.mul hDD).deriv,hD u hU]
    have hh := cot_half_monotone (hu hU).1 (hu hU).2
    dsimp [f]
    nlinarith
  have hle : (∫ u in s..t,deriv (D*D) u)≤0 := by
    have h := intervalIntegral.integral_nonneg_of_ae_restrict hst (f := fun u => -deriv (D*D) u)
      (hneg.mono fun u hu => neg_nonneg.mpr hu)
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hsq : (X t-Y t)^2≤(X s-Y s)^2 := by rw [hFTC] at hle; simp only [Pi.mul_apply] at hle; rw [hD t ht,hD s hs] at hle; nlinarith
  exact abs_le_of_sq_le_sq (by rwa [sq_abs]) (abs_nonneg _)

end IGBlueprint.Lib.N21_2
