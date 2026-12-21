import IGBlueprint.Lib.N4_1RecordControlVector
import IGBlueprint.Lib.N4_1ProtectedImageEquation
import IGBlueprint.Lib.N4_1RetainedThreshold

/-! The canonical scalar observations coincide with the actual image
capacity and transformed marks; the true continuation threshold is
preserved at every closed retained-word observation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

variable {nL nR mL mR : ℕ} {w : ℝ≥0 → ℝ} {T : ℝ≥0}
  {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ProtectedChartGeometry.record_image_reads (hw : Continuous w) (hw0 : w 0=0)
    (p : ProtectedChartGeometry (fun u : ℝ => w u.toNNReal) T a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    let s := p.s ∘ p.C
    let V := chartImageForces T s (fun u => canonicalChart a K w u.toNNReal)
      (fun u => retainedRecordForces xL xR eL eR w u.toNNReal)
    ∀ t : ℝ≥0, t≤T →
    recordImageClock a K w t=s t ∧ recordImageValue a K w t=p.U (s t) ∧
    ∀ i, recordImageMark a K xL xR eL eR w t i=V (s t) i := by
  intro s V t ht
  have hW := hw.comp continuous_real_toNNReal
  have hW0 : w (0:ℝ).toNNReal=0 := by simpa only [Real.toNNReal_zero] using hw0
  have hti : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have h := p.clock_read hW hW0 hl hr hra hK hφ
  have hI : recordImageClock a K w t=s t := by
    simpa only [recordImageClock,recordSlope,Real.toNNReal_coe,s,Function.comp_apply] using h.2.2.2.2 t hti
  have hU : recordImageValue a K w t=p.U (s t) := by
    have he := congrArg Complex.re (h.2.2.2.1 t hti).1
    simpa only [recordImageValue,Real.toNNReal_coe,ofReal_re,s,Function.comp_apply] using he
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hsm : StrictMonoOn s (Icc 0 (T:ℝ)) :=
    fun t ht u hu htu => p.smono (p.clock_mem ht) (p.clock_mem hu) (hRate.strictMonoOn_clk ht hu htu)
  refine ⟨hI,hU,fun i => ?_⟩
  have hm := chartImageForces_read hsm (fun u => canonicalChart a K w u.toNNReal)
    (fun u => retainedRecordForces xL xR eL eR w u.toNNReal) hti i
  simpa only [V,recordImageMark,Real.toNNReal_coe] using hm.symm

theorem ProtectedChartGeometry.record_image_threshold (hw : Continuous w) (hw0 : w 0=0)
    (p : ProtectedChartGeometry (fun u : ℝ => w u.toNNReal) T a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    {t : ℝ≥0} (ht : t≤T)
    (hX : ∀ i, retainedRecordForces xL xR eL eR w t i∈
      Icc (gmap (fun u : ℝ => w u.toNNReal) t l).re (gmap (fun u : ℝ => w u.toNNReal) t r).re)
    (hLo : ∀ i, i∉range eL → w t≠recordLeft (xL i) w t)
    (hRo : ∀ i, i∉range eR → w t≠recordRight (xR i) w t) :
    ForceWord.ThresholdCondition ρL ρR (w t) (fun i => recordLeft (xL i) w t) (fun i => recordRight (xR i) w t) ↔
    ForceWord.ThresholdCondition (ρL ∘ eL) (ρR ∘ eR) 0
      (fun i => recordImageMark a K xL xR eL eR w t (.inl i)-recordImageValue a K w t)
      (fun j => recordImageMark a K xL xR eL eR w t (.inr j)-recordImageValue a K w t) := by
  let W := fun u : ℝ => w u.toNNReal
  have hW : Continuous W := hw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using hw0
  have hti : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hord := p.real_order hW (hl.trans hr) hra hK hφ ht
  have hWmem := Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t hti)
  have hmem : w t∈Icc (gmap W t l).re (gmap W t r).re := by simpa only [W,Function.comp_apply,Real.toNNReal_coe] using hWmem
  have hcoll (i : Fin mL ⊕ Fin mR) :
      retainedRecordForces xL xR eL eR w t i=w t ↔
        recordImageMark a K xL xR eL eR w t i-recordImageValue a K w t=0 := by
    unfold recordImageMark recordImageValue
    constructor
    · intro he
      rw [he,sub_self]
    · intro he
      apply hord.injOn (hX i) hmem
      simpa only [W,Function.comp_apply,Real.toNNReal_coe] using sub_eq_zero.1 he
  exact retained_threshold_iff eL eR ρL (fun i => recordLeft (xL i) w t) ρR
    (fun i => recordRight (xR i) w t) _ _ (w t) 0
    (fun i hi => Ne.symm (hLo i hi)) (fun i hi => Ne.symm (hRo i hi))
    (fun i => hcoll (.inl i)) (fun i => hcoll (.inr i))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.record_image_reads
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.record_image_threshold
