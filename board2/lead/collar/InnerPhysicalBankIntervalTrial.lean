import IGBlueprint.Lib.N4_1ClosedInverseRealContact
import IGBlueprint.Lib.N4_1LaunchCapRealRay

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

/-- Every centered real contact whose physical inverse lies in the
closed inner cap belongs to the protected open bank interval. -/
theorem inner_physical_bank_interval {N : Nest} {A : Launch} (hn : N.valid) (ha : A.valid N)
    {L R x : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T : ℝ≥0} (hK : fwdHull W T⊆launchClosedCap N A)
    {F : ℂ → ℂ} (hFe : EqOn F (fwdMapInv W T) H) (hFc : ContinuousOn F Hbar)
    {v : ℂ} (hv : v∈closure (points N.inner.inside)) {y : ℝ} (hy : F y=localCoord A.embed v) :
    y+W T∈Ioo (gmap W T (A.wall L)).re (gmap W T (A.wall R)).re := by
  obtain ⟨hleft,hright⟩ := launch_cap_real_ray_clear hn ha hx hL hLi hRi hRx hK
  obtain ⟨hleftC,hrightC⟩ := launch_cap_real_ray_clear hn ha hx hL hLi hRi hRx
    (show launchClosedCap N A⊆launchClosedCap N A from subset_rfl)
  have hL' : ¬∃ z≤A.wall L,F y=(z:ℂ) := by
    rintro ⟨z,hz,he⟩
    exact hleftC z hz (subset_closure ⟨v,hv,hy.symm.trans he⟩)
  have hR' : ¬∃ z≥A.wall R,F y=(z:ℂ) := by
    rintro ⟨z,hz,he⟩
    exact hrightC z hz (subset_closure ⟨v,hv,hy.symm.trans he⟩)
  have h := inverse_real_anchor_interval hW hW0 T.coe_nonneg hFe hFc hl hr hleft hright hL' hR'
  simp only [gmap,add_re,ofReal_re,mem_Ioo,add_lt_add_iff_right] at *
  exact h

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.inner_physical_bank_interval
