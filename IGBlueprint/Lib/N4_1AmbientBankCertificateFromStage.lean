import IGBlueprint.Lib.N4_1AmbientRecordPassiveRead
import IGBlueprint.Lib.N4_1AmbientBankCertificate
import IGBlueprint.Lib.N4_1CanonicalForceBounds

/-! The canonical passive reads set the exact centered bank interval
for the countable certificate on the full physical record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_record_passive_centered_eq {Y : Type} {A : Stage} {T : ℝ≥0}
    (hW : Continuous A.W) {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {x : ℝ} {u : ℝ → ℂ} (hu : IsForwardSol (Ito.rpath A.W) (x:ℂ) T u) :
    ambientRecordPassive R d x-(R d).2 (R d).1.toNNReal=
      (gmap (Ito.rpath A.W) T x).re-A.W T := by
  let W := Ito.rpath A.W
  let V := Ito.rpath (R d).2
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous (R d).2 := by rw [hread]; exact hW.comp (continuous_id.min continuous_const)
  have hV : Continuous V := hVc.comp continuous_real_toNNReal
  have hT : (R d).1.toNNReal=T := by rw [hread]; rfl
  have hpre : EqOn V W (Icc 0 (T:ℝ)) := by
    intro t ht
    change (R d).2 t.toNNReal=A.W t.toNNReal
    rw [hread]
    exact congrArg A.W (min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2))
  have hvt : (R d).2 (R d).1.toNNReal=A.W T := by
    rw [hT,hread]
    change A.W (min T T)=A.W T
    rw [min_self]
  have hv : IsForwardSol V (x:ℂ) (R d).1.toNNReal u := by
    rw [hT]
    refine ⟨hu.1,fun t ht => ⟨(hu.2 t ht).1,?_⟩⟩
    rw [hpre ht]
    exact (hu.2 t ht).2
  rw [ambient_record_passive_read hVc hv,hvt,hT]
  have hv' : IsForwardSol V (x:ℂ) T u := by simpa only [hT] using hv
  unfold gmap
  rw [fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩,
    fwdMap_eq_of_isForwardSol hV hv' ⟨T.coe_nonneg,le_rfl⟩]
  change (u T+(V T:ℂ)).re-A.W T=(u T+(W T:ℂ)).re-A.W T
  rw [hpre ⟨T.coe_nonneg,le_rfl⟩]

theorem ambient_bank_certificate_from_stage {Y : Type} {A : Stage} {T : ℝ≥0}
    {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hl : l<0) (hr : 0<r)
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    (D : ℕ → ℂ) {f : ℂ → ℝ}
    (hlim : ∀ y : ℝ,y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto f (𝓝[H] (y:ℂ)) (𝓝 0)) :
    ambientBankCertificate D
      (ambientRecordPassive R d l-(R d).2 (R d).1.toNNReal)
      (ambientRecordPassive R d r-(R d).2 (R d).1.toNNReal) f := by
  have hWc := hW.comp continuous_real_toNNReal
  have hWz : Ito.rpath A.W 0=0 := by simpa [Ito.rpath] using hW0
  have hl' := ambient_record_passive_centered_eq hW d hread p.leftFlow
  have hr' := ambient_record_passive_centered_eq hW d hread p.rightFlow
  have hbank := (canonical_force_bounds hWc hWz T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T ⟨T.coe_nonneg,le_rfl⟩
  change (Ito.rpath A.W T)∈Ioo (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re at hbank
  rw [hl',hr']
  apply ambient_bank_certificate_of_limits D (by linarith [hbank.1,hbank.2])
  intro y hy
  exact hlim y ⟨by linarith [hy.1],by linarith [hy.2]⟩

end IGBlueprint.Lib.N4_1
