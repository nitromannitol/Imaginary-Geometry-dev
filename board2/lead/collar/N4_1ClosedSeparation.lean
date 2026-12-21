import IGBlueprint.Lib.N4_1ClosedForcePath
import InteractingSLE.Spec.Sec2.Assembly2Life
import InteractingSLE.Spec.Sec2.Assembly2Cont

/-! A positive closed SLE force horizon separates the two banks.
Thus its endpoint is either a separated ordered word or a
continuation-threshold state, even when both banks start at zero. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Function
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem intervalIntegral_pos_of_ae_interior {f : ℝ → ℝ} {T : ℝ} (hT : 0<T)
    (hi : IntervalIntegrable f volume 0 T)
    (hp : ∀ᵐ t : ℝ, t∈Ioo 0 T → 0<f t) : 0<∫ t in (0:ℝ)..T,f t := by
  have hnon : 0≤ᵐ[volume.restrict (uIoc 0 T)] f := by
    rw [EventuallyLE,uIoc_of_le hT.le]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hp] with t ht ht' using (ht ht').le
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnon hi]
  have hsub : Ioo (0:ℝ) T ≤ᵐ[volume] support f ∩ Ioc 0 T := by
    filter_upwards [hp] with t ht hmem
    exact ⟨mem_support.mpr (ht hmem).ne',Ioo_subset_Ioc_self hmem⟩
  exact ⟨hT,((Measure.measure_Ioo_pos _).2 hT).trans_le (measure_mono_ae hsub)⟩

theorem closed_force_cross_sep {W L R : ℝ → ℝ} {T : ℝ} (hT : 0<T)
    (hL : ClosedForce W L T) (hR : ClosedForce W R T)
    (hord : L 0≤R 0)
    (hLW : ∀ t∈Icc 0 T, L t≤W t) (hWR : ∀ t∈Icc 0 T, W t≤R t) :
    L T<R T := by
  have hr : 0<∫ t in (0:ℝ)..T,2/(R t-W t) := by
    apply intervalIntegral_pos_of_ae_interior hT hR.integral
    filter_upwards [hR.ode] with t ht hti
    exact div_pos (by norm_num) (sub_pos.2 (lt_of_le_of_ne (hWR t (Ioo_subset_Icc_self hti)) (ht hti).1))
  have hl : (∫ t in (0:ℝ)..T,2/(L t-W t))≤0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => -(2/(L t-W t))) hT.le
      (fun t ht => neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 (hLW t ht))))
    rw [intervalIntegral.integral_neg] at h
    linarith
  rw [hL.eq T ⟨hT.le,le_rfl⟩,hR.eq T ⟨hT.le,le_rfl⟩]
  linarith

theorem closed_state_good_or_threshold {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {W : ℝ → ℝ} {VL : Fin nL → ℝ → ℝ} {VR : Fin nR → ℝ → ℝ} {T : ℝ}
    (hT : 0<T) (hL : ∀ i, ClosedForce W (VL i) T) (hR : ∀ j, ClosedForce W (VR j) T)
    (hL0 : ∀ i, VL i 0≤W 0) (hR0 : ∀ j, W 0≤VR j 0)
    (hLW : ∀ t∈Icc 0 T, ∀ i, VL i t≤W t) (hWR : ∀ t∈Icc 0 T, ∀ j, W t≤VR j t)
    (hordL : Antitone fun i : Fin nL => VL i T) (hordR : Monotone fun j : Fin nR => VR j T) :
    Sec2.Assembly2.GoodWord ρL ρR (fun i => VL i T-W T,fun j => VR j T-W T) ∨
      ForceWord.ThresholdCondition ρL ρR 0 (fun i => VL i T-W T) (fun j => VR j T-W T) := by
  by_cases h : ForceWord.ThresholdCondition ρL ρR 0 (fun i => VL i T-W T) (fun j => VR j T-W T)
  · exact Or.inr h
  refine Or.inl ⟨fun i j => sub_lt_sub_right (closed_force_cross_sep hT (hL i) (hR j)
    ((hL0 i).trans (hR0 j)) (fun t ht => hLW t ht i) (fun t ht => hWR t ht j)) _,⟨?_,?_,?_,?_⟩,h⟩
  · intro i j hij
    exact sub_le_sub_right (hordL hij) _
  · intro i
    exact sub_nonpos.2 (hLW T ⟨hT.le,le_rfl⟩ i)
  · intro i j hij
    exact sub_le_sub_right (hordR hij) _
  · intro j
    exact sub_nonneg.2 (hWR T ⟨hT.le,le_rfl⟩ j)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_state_good_or_threshold
