import IGBlueprint.Lib.N4_1CanonicalForceBounds
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ProtectedChartGeometry

/-! On the actual closed comparison interval retained force marks lie
between the protected walls, and all remote marks have a uniform gap
from the driver. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.MartChar.RealFlow

theorem ambient_record_force_bounds {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (A : Stage) (w v : Word) (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hl : l<0) (hr : 0<r)
    (eL : Fin v.left.length ↪ Fin w.left.length) (eR : Fin v.right.length ↪ Fin w.right.length)
    (hXL : ∀ i,w.xL (eL i)∈Icc l 0) (hXR : ∀ i,w.xR (eR i)∈Icc 0 r)
    (hLo : ∀ i,i∉range eL → w.xL i≤l) (hRo : ∀ i,i∉range eR → r≤w.xR i)
    (hLe : ∀ i t,t≤T → A.toDrive.left w i t=recordLeft (w.xL i) A.W t)
    (hRe : ∀ i t,t≤T → A.toDrive.right w i t=recordRight (w.xR i) A.W t) :
    (∀ j t,t∈Icc 0 (T:ℝ) → A.toDrive.left w (eL j) t.toNNReal∈Icc
      (gmap (Ito.rpath A.W) t l).re (gmap (Ito.rpath A.W) t r).re) ∧
    (∀ j t,t∈Icc 0 (T:ℝ) → A.toDrive.right w (eR j) t.toNNReal∈Icc
      (gmap (Ito.rpath A.W) t l).re (gmap (Ito.rpath A.W) t r).re) ∧
    ∃ δ>0, (∀ i,i∉range eL → ∀ t∈Icc 0 (T:ℝ), A.toDrive.left w i t.toNNReal+δ≤A.W t.toNNReal) ∧
      ∀ i,i∉range eR → ∀ t∈Icc 0 (T:ℝ), A.W t.toNNReal+δ≤A.toDrive.right w i t.toNNReal := by
  have hf := canonical_force_bounds (hW.comp continuous_real_toNNReal)
    (by simpa [Ito.rpath] using hW0) T.coe_nonneg hl hr p.leftFlow p.rightFlow
  have hL (i : Fin w.left.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      A.toDrive.left w i t.toNNReal = -rightImg (fun s => -Ito.rpath A.W s) (-w.xL i) t := by
    rw [hLe i _ (Real.toNNReal_le_iff_le_coe.2 ht.2)]
    unfold recordLeft
    rw [Real.coe_toNNReal _ ht.1]
  have hR (i : Fin w.right.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      A.toDrive.right w i t.toNNReal = rightImg (Ito.rpath A.W) (w.xR i) t := by
    rw [hRe i _ (Real.toNNReal_le_iff_le_coe.2 ht.2)]
    unfold recordRight
    rw [Real.coe_toNNReal _ ht.1]
  refine ⟨fun j t ht => ?_,fun j t ht => ?_,?_⟩
  · rw [hL _ _ ht]
    have h := hf.2.1 _ (hXL j) t ht
    exact ⟨h.1,h.2.trans (hf.1 t ht).2.le⟩
  · rw [hR _ _ ht]
    have h := hf.2.2.1 _ (hXR j) t ht
    exact ⟨(hf.1 t ht).1.le.trans h.1,h.2⟩
  · obtain ⟨δ,hδ,hsep⟩ := hf.2.2.2
    refine ⟨δ,hδ,fun i hi t ht => ?_,fun i hi t ht => ?_⟩
    · rw [hL i t ht]
      have h := (hsep t ht).1 _ (hLo i hi)
      change δ≤A.W t.toNNReal+rightImg (fun s => -Ito.rpath A.W s) (-w.xL i) t at h
      linarith only [h]
    · rw [hR i t ht]
      have h := (hsep t ht).2 _ (hRo i hi)
      change δ≤rightImg (Ito.rpath A.W) (w.xR i) t-A.W t.toNNReal at h
      linarith only [h]

end IGBlueprint.Lib.N4_1
