import InteractingSLE.Spec.Sec2.CriticalAux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import InteractingSLE.Spec.Sec2.AddMarksPath
import InteractingSLE.Spec.Sec2.Assembly2Life
import InteractingSLE.Spec.Sec2.Assembly2Cont

/-! A finite continuous force path on a fixed bank has an absolutely
integrable gap drift all the way to a positive terminal threshold.
The result uses the signed variation of the force, not a lower bound
on its possibly vanishing gap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open InteractingSLE Sec2
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 300000 in
theorem close_signed_primitive {T : ℝ} (hT : 0 < T) {v f : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T))
    (hi : ∀ t ∈ Ico 0 T, IntervalIntegrable f volume 0 t)
    (he : ∀ t ∈ Ico 0 T, v t = v 0+∫ u in (0:ℝ)..t, f u)
    (hs : (∀ t ∈ Ico 0 T, 0 ≤ f t) ∨ (∀ t ∈ Ico 0 T, f t ≤ 0)) :
    IntervalIntegrable f volume 0 T ∧
      (∀ t ∈ Icc 0 T, v t = v 0+∫ u in (0:ℝ)..t, f u) ∧
      AbsolutelyContinuousOnInterval v 0 T := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) : ∫ u in (0:ℝ)..t, |f u| ≤ K+|v 0| := by
    have hvb : |v t-v 0| ≤ K+|v 0| := (abs_sub _ _).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using hK t (Ico_subset_Icc_self ht)) le_rfl)
    have hV : ∫ u in (0:ℝ)..t, f u = v t-v 0 := by linarith [he t ht]
    have hsub : uIcc (0:ℝ) t ⊆ Ico 0 T := by
      rw [uIcc_of_le ht.1]
      exact fun u hu => ⟨hu.1,hu.2.trans_lt ht.2⟩
    rcases hs with h | h
    · have ha : ∫ u in (0:ℝ)..t, |f u| = ∫ u in (0:ℝ)..t, f u :=
        intervalIntegral.integral_congr fun u hu => abs_of_nonneg (h u (hsub hu))
      rw [ha,hV]
      exact (le_abs_self _).trans hvb
    · have ha : ∫ u in (0:ℝ)..t, |f u| = ∫ u in (0:ℝ)..t, - f u :=
        intervalIntegral.integral_congr fun u hu => abs_of_nonpos (h u (hsub hu))
      rw [ha,intervalIntegral.integral_neg,hV]
      exact (neg_le_abs _).trans hvb
  have hint := intervalIntegrable_of_forall_lt hT (fun u hu hu' => hi u ⟨hu,hu'⟩)
    (fun u hu hu' => hbound u ⟨hu,hu'⟩)
  have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hT.le] at hc
  have heq : EqOn v (fun t => v 0+∫ u in (0:ℝ)..t, f u) (Icc 0 T) :=
    (show EqOn v _ (Ico 0 T) from he).of_subset_closure hv (continuousOn_const.add hc)
      Ico_subset_Icc_self (by rw [closure_Ico hT.ne])
  refine ⟨hint,heq,?_⟩
  have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => v 0) 0 T :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => v 0) (uIcc 0 T) from contDiffOn_const).absolutelyContinuousOnInterval
  apply (hc₀.add (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
  rw [uIcc_of_le hT.le]
  exact heq.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.close_signed_primitive

/-! The original stopped SLE force paths have their ordinary integral
and absolute-continuity equations on the closed time interval, including
when the right endpoint is the continuation threshold. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE Sec2
namespace IGBlueprint.Lib.N4_1

structure ClosedForce (W V : ℝ → ℝ) (T : ℝ) : Prop where
  integral : IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 T
  eq : ∀ t ∈ Icc 0 T, V t = V 0+∫ u in (0:ℝ)..t, 2/(V u-W u)
  ac : AbsolutelyContinuousOnInterval V 0 T
  ode : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → W t ≠ V t ∧ HasDerivAt V (2/(V t-W t)) t

theorem closed_force {W V : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hV : ContinuousOn V (Icc 0 T))
    (hi : ∀ t ∈ Ico 0 T, IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 t)
    (he : ∀ t ∈ Ico 0 T, V t = V 0+∫ u in (0:ℝ)..t, 2/(V u-W u))
    (hs : (∀ t ∈ Ico 0 T, V t ≤ W t) ∨ (∀ t ∈ Ico 0 T, W t ≤ V t))
    (hn : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → W t ≠ V t) : ClosedForce W V T := by
  have hs' : (∀ t ∈ Ico 0 T, 0 ≤ 2/(V t-W t)) ∨ (∀ t ∈ Ico 0 T, 2/(V t-W t) ≤ 0) := by
    rcases hs with h|h
    · exact Or.inr fun t ht => div_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 (h t ht))
    · exact Or.inl fun t ht => div_nonneg (by norm_num) (sub_nonneg.2 (h t ht))
  obtain ⟨hint,heq,hac⟩ := close_signed_primitive hT hV hi he hs'
  refine ⟨hint,heq,hac,?_⟩
  filter_upwards [hint.ae_hasDerivAt_integral,hn] with t ht hnt hti
  have hmem : t ∈ uIcc (0:ℝ) T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hti
  have hh := (ht hmem 0 left_mem_uIcc).const_add (V 0)
  refine ⟨hnt hti,hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
  exact heq u (Ioo_subset_Icc_self hu)

variable {nL nR : ℕ} {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {w b : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {T : ℝ≥0}

set_option maxHeartbeats 500000 in
theorem closed_forces_of_local_path (hT : 0<T) (hp : IsSLEPathUpTo q xL xR ρL ρR w vL vR b T)
    (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j)) :
    (∀ i, ClosedForce (w ∘ Real.toNNReal) (vL i ∘ Real.toNNReal) T) ∧
    (∀ j, ClosedForce (w ∘ Real.toNNReal) (vR j ∘ Real.toNNReal) T) := by
  have hlt (t : ℝ) (ht : t ∈ Ico 0 (T : ℝ)) : (t.toNNReal : ℝ≥0∞)<T :=
    ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe ht.1).2 ht.2)
  have hn {v : ℝ≥0 → ℝ}
      (h : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞)<T ∧ w s.toNNReal=v s.toNNReal}=0) :
      ∀ᵐ t : ℝ, t ∈ Ioo 0 (T : ℝ) → w t.toNNReal ≠ v t.toNNReal := by
    have hh : ∀ᵐ t : ℝ, ¬ (0 ≤ t ∧ (t.toNNReal : ℝ≥0∞)<T ∧ w t.toNNReal=v t.toNNReal) :=
      ae_iff.2 (by simpa only [not_not] using h)
    filter_upwards [hh] with t ht ht' he
    exact ht ⟨ht'.1.le,hlt t ⟨ht'.1.le,ht'.2⟩,he⟩
  have hInt {v : ℝ≥0 → ℝ} (t : ℝ) (ht : t ∈ Ico 0 (T : ℝ))
      (hi : IntervalIntegrable (fun s : ℝ => (w s.toNNReal-v s.toNNReal)⁻¹) volume 0 t.toNNReal) :
      IntervalIntegrable (fun s : ℝ => 2/(v s.toNNReal-w s.toNNReal)) volume 0 t := by
    have h := hi.const_mul (-2)
    rw [Real.coe_toNNReal _ ht.1] at h
    apply h.congr
    intro s _
    change -2 * (w s.toNNReal-v s.toNNReal)⁻¹ = 2/(v s.toNNReal-w s.toNNReal)
    rw [← neg_sub (w s.toNNReal) (v s.toNNReal),div_neg,div_eq_mul_inv]
    ring
  constructor
  · intro i
    apply closed_force (NNReal.coe_pos.2 hT) ((hLc i).comp continuous_real_toNNReal).continuousOn
    · intro t ht
      exact hInt t ht (hp.integrable_gapL (hlt t ht) i)
    · intro t ht
      have h := hp.vL_eq (hlt t ht) i
      simpa only [Function.comp_apply,Real.toNNReal_zero,hp.vL_zero i,Real.coe_toNNReal _ ht.1] using h
    · exact Or.inl fun t ht => hp.vL_le_w (hlt t ht) i
    · exact hn (hp.volume_collisionL i)
  · intro j
    apply closed_force (NNReal.coe_pos.2 hT) ((hRc j).comp continuous_real_toNNReal).continuousOn
    · intro t ht
      exact hInt t ht (hp.integrable_gapR (hlt t ht) j)
    · intro t ht
      have h := hp.vR_eq (hlt t ht) j
      simpa only [Function.comp_apply,Real.toNNReal_zero,hp.vR_zero j,Real.coe_toNNReal _ ht.1] using h
    · exact Or.inr fun t ht => hp.w_le_vR (hlt t ht) j
    · exact hn (hp.volume_collisionR j)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_forces_of_local_path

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
