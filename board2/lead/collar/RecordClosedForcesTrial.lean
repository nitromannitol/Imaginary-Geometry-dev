import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ClosedForcePath

/-! The canonical geometric marks of a stopped original record inherit
the exact closed force equations of the genuine SLE path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem ClosedForce.congr_prefix {W V W' V' : ℝ → ℝ} {T : ℝ}
    (hT : 0≤T) (h : ClosedForce W V T) (hW : EqOn W W' (Icc 0 T))
    (hV : EqOn V V' (Icc 0 T)) : ClosedForce W' V' T := by
  have he : EqOn (fun u => 2/(V u-W u)) (fun u => 2/(V' u-W' u)) (Icc 0 T) :=
    fun u hu => by dsimp only; rw [hW hu,hV hu]
  have hi : IntervalIntegrable (fun u => 2/(V' u-W' u)) volume 0 T :=
    (intervalIntegrable_congr_uIoo (he.mono (by rw [uIoo_of_le hT]; exact Ioo_subset_Icc_self))).1 h.integral
  have hv (t : ℝ) (ht : t∈Icc 0 T) : V' t=V' 0+∫ u in (0:ℝ)..t,2/(V' u-W' u) := by
    rw [←hV ht,←hV ⟨le_rfl,hT⟩,h.eq t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact he.mono (Icc_subset_Icc_right ht.2)
  have hac := h.ac.congr (by rw [uIcc_of_le hT]; exact hV)
  refine ⟨hi,hv,hac,?_⟩
  filter_upwards [h.ode] with t ht hti
  have hmem := Ioo_subset_Icc_self hti
  obtain ⟨hn,hd⟩ := ht hti
  rw [hW hmem,hV hmem] at hn hd
  refine ⟨hn,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
  exact (hV (Ioo_subset_Icc_self hu)).symm

variable {nL nR : ℕ} {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
  {w β : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞} {T : ℝ≥0}

theorem record_closed_forces (hp : IsIntegratedSLEPath q xL xR ρL ρR w vL vR β ζ)
    (hW : Continuous w) (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j))
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤ζ) {v : ℝ≥0 → ℝ}
    (hV : Continuous v) (he : EqOn v w (Icc 0 T)) :
    (∀ i, ClosedForce (fun t : ℝ => v t.toNNReal)
      (fun t : ℝ => recordLeft (xL i) v t.toNNReal) T) ∧
    (∀ i, ClosedForce (fun t : ℝ => v t.toNNReal)
      (fun t : ℝ => recordRight (xR i) v t.toNNReal) T) := by
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW hLc hRc hT hTl hV he
  obtain ⟨hLf,hRf⟩ := closed_forces_of_local_path hT (hp.isSLEPathUpTo hTl) hLc hRc
  have hw : EqOn (fun t : ℝ => w t.toNNReal) (fun t : ℝ => v t.toNNReal) (Icc 0 (T:ℝ)) :=
    fun t ht => (he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩).symm
  refine ⟨fun i => (hLf i).congr_prefix T.coe_nonneg hw ?_,fun j => (hRf j).congr_prefix T.coe_nonneg hw ?_⟩
  · intro t ht
    exact hL i ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  · intro t ht
    exact hR j ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ClosedForce.congr_prefix
#print axioms IGBlueprint.Lib.N4_1.record_closed_forces
