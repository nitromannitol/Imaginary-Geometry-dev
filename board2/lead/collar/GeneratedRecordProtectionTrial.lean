import IGBlueprint.Lib.N4_1ProtectedChartGeometry
import IGBlueprint.Lib.N4_1ClosedHull
import IGBlueprint.Lib.N4_1ProtectedRecord

/-! Every finite generated record contained in the protected closed cap
admits the actual chart geometry, including the true terminal hull. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem generated_record_protection {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hcap : ∀ t∈Icc 0 T, a.η t∈launchClosedCap N A)
    {φ : ℂ → ℂ}
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    Nonempty (ProtectedChartGeometry (fun t : ℝ => a.W t.toNNReal) T (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) := by
  obtain ⟨_,_,_,_,_,hfill,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hh := closed_generating_hull hT hW hW0 (ha.1.mono_horizon hTl)
  have hP : fwdHull (fun t : ℝ => a.W t.toNNReal) T⊆launchClosedCap N A := by
    rw [hh]
    exact (fillH_mono (by rintro _ ⟨t,ht,rfl⟩; exact hcap t ht)).trans hfill
  exact exists_protected_chart_geometry hN hA hx hL hLi hRi hRx
    (hW.comp continuous_real_toNNReal) (by simpa using hW0) hT hP hφ

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.generated_record_protection
