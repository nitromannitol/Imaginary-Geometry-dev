import IGBlueprint.Lib.N3_2ZhanRetargetAxis
import InteractingSLE.Spec.Sec2.OneForcePath

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2

/-- The actual right gap of a local one-force evolution is a killed
Bessel path with the unscaled common Brownian driver. -/
theorem axis_right_gap_killed {k ρ x : ℝ} {w v b : ℝ≥0 → ℝ} {T : ℝ≥0∞}
    (h : IsSLEPathUpTo k (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 1 => x)
      (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 1 => ρ) w (fun i => i.elim0) (fun _ => v) b T) :
    OneForce.IsKilledPath (ρ+2) x (fun t => -Real.sqrt k*b t) (fun t => v t-w t) T := by
  refine ⟨?_,(h.continuousOn_vR 0).sub h.continuousOn_w,
    fun t ht => sub_nonneg.mpr (h.w_le_vR ht 0),?_,?_,?_⟩
  · rw [h.w_zero,h.vR_zero 0,sub_zero]
  · convert h.volume_collisionR 0 using 1
    ext s
    simp [sub_eq_zero,eq_comm]
  · intro t ht
    have hi := (h.integrable_gapR ht 0).neg
    refine hi.congr fun s _ => ?_
    change -(w s.toNNReal-v s.toNNReal)⁻¹=(v s.toNNReal-w s.toNNReal)⁻¹
    rw [← inv_neg,neg_sub]
  · intro t ht
    have hw := h.w_eq ht
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_one] at hw
    have hv := h.vR_eq ht 0
    have hi : IntervalIntegrable (fun s : ℝ => (v s.toNNReal-w s.toNNReal)⁻¹) volume 0 t :=
      ((h.integrable_gapR ht 0).neg).congr fun s _ => by
        change -(w s.toNNReal-v s.toNNReal)⁻¹=(v s.toNNReal-w s.toNNReal)⁻¹
        rw [← inv_neg,neg_sub]
    change v t-w t=x+ -Real.sqrt k*b t+∫ s in (0:ℝ)..t,(ρ+2)/(v s.toNNReal-w s.toNNReal)
    rw [hw,hv]
    simp only [div_eq_mul_inv,mul_inv_rev,add_mul,intervalIntegral.integral_const_mul]
    have hneg : (∫ s in (0:ℝ)..t,(w s.toNNReal-v s.toNNReal)⁻¹)=
        -(∫ s in (0:ℝ)..t,(v s.toNNReal-w s.toNNReal)⁻¹) := by
      rw [←intervalIntegral.integral_neg]
      congr 1
      funext s
      rw [←inv_neg,neg_sub]
    rw [hneg,intervalIntegral.integral_add (hi.const_mul _) (hi.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring

/-- Local single-force paths driven by the same noise agree throughout
their common open lifetime, including the actual mark and driver. -/
theorem axis_right_local_unique {k ρ x : ℝ} (hρ : -2<ρ)
    {w v w' v' b : ℝ≥0 → ℝ} {T T' : ℝ≥0∞}
    (h : IsSLEPathUpTo k (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 1 => x)
      (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 1 => ρ) w (fun i => i.elim0) (fun _ => v) b T)
    (h' : IsSLEPathUpTo k (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 1 => x)
      (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 1 => ρ) w' (fun i => i.elim0) (fun _ => v') b T') :
    ∀ t : ℝ≥0,(t:ℝ≥0∞)<T → (t:ℝ≥0∞)<T' → w t=w' t ∧ v t=v' t := by
  intro t ht ht'
  have he (s : ℝ≥0) (hs : s≤t) : v s-w s=v' s-w' s :=
    (axis_right_gap_killed h).eq_of_pos (by linarith) (axis_right_gap_killed h')
      ((ENNReal.coe_le_coe.2 hs).trans_lt ht) ((ENNReal.coe_le_coe.2 hs).trans_lt ht')
  have hv := h.vR_eq ht 0
  have hv' := h'.vR_eq ht' 0
  have hi : (∫ s in (0:ℝ)..t,2/(v s.toNNReal-w s.toNNReal))=
      ∫ s in (0:ℝ)..t,2/(v' s.toNNReal-w' s.toNNReal) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2] at hs
    rw [he _ (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  change v t=x+_ at hv
  change v' t=x+_ at hv'
  rw [hi] at hv
  exact ⟨by linarith [he t le_rfl],by linarith⟩

end IGBlueprint.Lib.N3_2
