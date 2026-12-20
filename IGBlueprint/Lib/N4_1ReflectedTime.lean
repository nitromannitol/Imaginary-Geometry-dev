import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! An integrated time equation away from the real line extends to a
reflected chart. Continuity in space is enough for the chart itself.
Clamping time gives a globally continuous version of its velocity. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem reflected_time {O : Set ℂ} {T : ℝ} (ho : IsOpen O) (hT : 0 ≤ T)
    {f R : ℝ → ℂ → ℂ} (hf : ∀ t ∈ Icc 0 T, ContinuousOn (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => R p.1 p.2) (Icc 0 T ×ˢ O))
    (he : ∀ t ∈ Icc 0 T, ∀ z ∈ O, z.im ≠ 0 →
      f t z = f 0 z + ∫ u in (0 : ℝ)..t, R u z) :
    ∀ z ∈ O, ContinuousOn (fun t => f t z) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => f u z) (R t z) t := by
  let τ := fun r => (projIcc 0 T hT r : ℝ)
  have hτ : Continuous τ := by unfold τ; fun_prop
  have hτ' (r) (hr : r ∈ Icc 0 T) : τ r = r := congrArg Subtype.val (projIcc_of_mem hT hr)
  let V := fun z : O => fun r : ℝ => R (τ r) z
  have hV : Continuous (Function.uncurry V) := by
    refine hc.comp_continuous (f := fun p : O × ℝ => (τ p.2,(p.1 : ℂ))) ?_ ?_
    · exact (hτ.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
    · exact fun p => ⟨(projIcc 0 T hT p.2).property,p.1.property⟩
  let U : Set O := Subtype.val ⁻¹' (Complex.im ⁻¹' ({0}ᶜ : Set ℝ))
  have hU : closure U = univ := by
    unfold U
    rw [← ho.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
      continuous_subtype_val,Complex.closure_preimage_im,(dense_compl_singleton (0 : ℝ)).closure_eq]
    rfl
  have hid (t : ℝ) (ht : t ∈ Icc 0 T) (z : O) :
      f t z = f 0 z + ∫ u in (0 : ℝ)..t, V z u := by
    have e : EqOn (fun w : O => f t w) (fun w => f 0 w + ∫ u in (0 : ℝ)..t, V w u) U := by
      intro w hw
      change f t w = f 0 w + ∫ u in (0 : ℝ)..t, V w u
      rw [he t ht w w.property hw]
      apply congrArg (f 0 w + ·)
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht.1] at hu
      exact congrArg (fun r => R r w) (hτ' u ⟨hu.1,hu.2.trans ht.2⟩).symm
    exact e.closure (continuousOn_iff_continuous_domRestrict.1 (hf t ht))
      ((continuousOn_iff_continuous_domRestrict.1 (hf 0 (left_mem_Icc.mpr hT))).add
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hV _ _))
      (show z ∈ closure U by rw [hU];exact mem_univ z)
  intro z hz
  let w : O := ⟨z,hz⟩
  have hv : Continuous (V w) := hV.comp (continuous_const.prodMk continuous_id)
  constructor
  · have h : Continuous (fun t => f 0 z + ∫ u in (0 : ℝ)..t, V w u) :=
      continuous_const.add (intervalIntegral.differentiable_integral_of_continuous hv).continuous
    exact h.continuousOn.congr (fun t ht => hid t ht w)
  · intro t ht
    have hd := (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add (f 0 z)
    have e : V w t = R t z := congrArg (fun u => R u z) (hτ' t (Ioo_subset_Icc_self ht))
    rw [e] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hid r (Ioo_subset_Icc_self hr) w

end IGBlueprint.Lib.N4_1
