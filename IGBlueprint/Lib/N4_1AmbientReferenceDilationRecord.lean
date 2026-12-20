import IGBlueprint.Lib.N4_1AmbientReferenceRecordStopRead
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N61_1C

/-! The scaled reference stage has the same physical record, and its
normalized driver is the common-chart read at the scaled capacity. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N61_1 InteractingSLE.Sec7.Dilation

set_option maxHeartbeats 700000 in
theorem ambient_reference_dilation_record {N : Nest} (hN : N.valid) {F G : Sph → Sph}
    (hFc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hFi : InjOn F (closure (onSphere N.inner.inside)))
    (hGc : ContinuousOn G (closure (onSphere N.inner.inside)))
    (hGi : InjOn G (closure (onSphere N.inner.inside)))
    {c : ℝ≥0} (hc : c≠0)
    (hFG : EqOn F (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)))
    {R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    (hR : ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<T →
        (T:ℝ≥0∞)≤a.life → (∀ t<T, pt (a.η t)∉F '' N.inner.edge.trace) →
        ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈F '' N.inner.edge.trace) →
        (a.path.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside) →
        R (referenceRecord N F a.path)=((T:ℝ≥0∞),fun t => a.W (min t T)))
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hbefore : ∀ t<T, pt (a.η t)∉G '' N.inner.edge.trace)
    (hterm : (T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈G '' N.inner.edge.trace)
    (hsupport : (a.path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside)) :
    R (referenceRecord N G a.path)=(((T/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c a).W (min t (T/c))) := by
  let b := sdil c a
  let d := dilation (√(c:ℝ))⁻¹
  let K := closure (onSphere N.inner.inside)
  have hcpos : 0<c := pos_iff_ne_zero.2 hc
  have hdne : (√(c:ℝ))⁻¹≠0 := inv_sqrt_ne_zero hc
  have hd : Continuous d := continuous_dilation hdne
  have hi : Function.Injective d := Function.LeftInverse.injective (congrFun (dil_inv_comp hdne))
  have hK : IsCompact K := isClosed_closure.isCompact
  have hJ : N.inner.edge.trace⊆K := fun p hp =>
    frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hE : IsClosed (G '' N.inner.edge.trace) := ((isCompact_trace N.inner.edge).image_of_continuousOn (hGc.mono hJ)).isClosed
  have hedge : F '' N.inner.edge.trace=d '' (G '' N.inner.edge.trace) := by
    rw [← image_comp]
    exact (hFG.mono hJ).image_eq
  have hcap : F '' K=d '' (G '' K) := by rw [← image_comp]; exact hFG.image_eq
  have hp : b.path=a.path.map d := path_sdil hc ha
  have he : referenceRecord N F b.path=referenceRecord N G a.path := by
    rw [hp]
    exact referenceRecord_map_injective hN hGc hGi hFc hFi hd hi hFG hsupport
  have hcut : b.path.through (F '' N.inner.edge.trace)=(a.path.through (G '' N.inner.edge.trace)).map d := by
    rw [hp,hedge,through_map_injective hd hi hE]
  have hsupport' : (b.path.through (F '' N.inner.edge.trace)).trace⊆F '' K := by
    rw [hcut,hcap]
    exact N17_2Comp.trace_map_subset (hK.image_of_continuousOn hGc) hsupport hd.continuousOn
      (mapsTo_image _ _) ((hK.image_of_continuousOn hGc).image hd).isClosed
  have htime (t : ℝ≥0) : pt (b.η t)=d (pt (a.η (c*t))) := rfl
  have hTl' : ((T/c:ℝ≥0):ℝ≥0∞)≤b.life := by
    change ((T/c:ℝ≥0):ℝ≥0∞)≤a.life/(c:ℝ≥0∞)
    rw [ENNReal.coe_div hc]
    exact ENNReal.div_le_div_right hTl _
  have hbefore' (t : ℝ≥0) (ht : t<T/c) : pt (b.η t)∉F '' N.inner.edge.trace := by
    rw [htime,hedge]
    exact fun hm => hbefore (c*t) (by rw [mul_comm c]; exact (lt_div_iff₀ hcpos).1 ht)
      (hi.mem_set_image.1 hm)
  have hterm' : ((T/c:ℝ≥0):ℝ≥0∞)=b.life ∨ pt (b.η (T/c))∈F '' N.inner.edge.trace := by
    rcases hterm with h|h
    · left
      change ((T/c:ℝ≥0):ℝ≥0∞)=a.life/(c:ℝ≥0∞)
      rw [ENNReal.coe_div hc,h]
    · right
      rw [htime,hedge,mul_comm c,div_mul_cancel₀ _ hc]
      exact mem_image_of_mem d h
  rw [←he]
  exact hR b (T/c) (generated_sdil hc ha) (continuous_dil c hW) (by simp [b,sdil,dilPath,hW0])
    (div_pos hT hcpos) hTl' hbefore' hterm' hsupport'

end IGBlueprint.Lib.N4_1
