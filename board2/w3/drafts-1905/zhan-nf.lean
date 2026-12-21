import InteractingSLE.Spec.ZhanGT4.MTildeFrozen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4
open QuantumZipper (IsForwardSol fwdMap)

namespace IGBlueprint.Lib.N3_2

/-- The logarithm of the bare two-driver density factor N^α F^(-λ). -/
def intermediateNFLog (k A A1 O O1 L : ℝ) : ℝ :=
    (6-k)/(2*k)*(Real.log A1+Real.log O1-2*Real.log (A-O))-
      (8-3*k)*(6-k)/(2*k)*L

/-- The protected own-coordinate N,F logarithm has exactly the
Schwarzian cancellation from (4.32)–(4.33) for the small-kappa density. -/
theorem intermediateNF_generator_algebra {k A1 A2 A3 d : ℝ} (hk : k≠0) (hA1 : A1≠0) (hd : d≠0) :
    let u := A2/A1
    let t := A1/d
    let α := (6-k)/(2*k)
    let Λ := (8-3*k)*(6-k)/(2*k)
    α*(u^2/2-4/3*(A3/A1)+6*u*t-6*t^2)+
      k/2*(α*(A3/A1-u^2-2*(u*t-t^2))+(α*(u-2*t))^2)-
      Λ*(u^2/4-A3/A1/6)=0 := by
  dsimp only
  field_simp [hk,hA1,hd]
  ring

/-- The actual logarithmic time derivative of N^α F^(-λ) with the
current driver held fixed. The native Schwarzian rate is the derivative
of the actual double integral in its own coordinate. -/
theorem intermediateNF_time_deriv {W : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ} {a W' : ℝ→ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (Metric.ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈Metric.ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈Metric.ball (y:ℂ) r,dslope (ownExt W W' a φ t) (W t) z≠0)
    {t : ℝ} (ht : t∈Icc b c) {ζ₀ : ℝ} {v₀ : ℝ→ℂ} (hv₀ : IsForwardSol W' ζ₀ (a T) v₀)
    (k : ℝ) :
    let A := fun s=>(ownExt W W' a φ s (W t)).re
    let A1 := fun s=>(deriv (ownExt W W' a φ s) (W t)).re
    let O := frzImg W' a ζ₀
    let O1 := frzImgD W' a ζ₀
    let u := frzA W W' a φ 2 t/frzA W W' a φ 1 t
    let v := frzA W W' a φ 1 t/(A t-O t)
    HasDerivWithinAt (fun s=>intermediateNFLog k (A s) (A1 s) (O s) (O1 s) (frzLogF W W' a φ s))
      ((6-k)/(2*k)*(u^2/2-4/3*(frzA W W' a φ 3 t/frzA W W' a φ 1 t)+6*u*v-6*v^2)-
        (8-3*k)*(6-k)/(2*k)*frzRate W W' a φ t) (Icc b c) t := by
  intro A A1 O O1 u v
  have hAt : A t=frzA W W' a φ 0 t := rfl
  have hA1t : A1 t=frzA W W' a φ 1 t := rfl
  have hA1n := (h.frzA_one_pos (hJ ht)).ne'
  have hO1n := (deriv_fwdMap_real h.contW' hv₀ (h.mapsTo_clock (hJ ht))).2.ne'
  have hgap : A t-O t≠0 := by rw [hAt]; exact sub_ne_zero.mpr (sub_ne_zero.mp (h.frzImg_sub_ne_zero hv₀ (hJ ht))).symm
  obtain ⟨e1,e2⟩ := h.re_dHat_drive hJ hdisj hWm hq0 ht
  have hA := h.hasDerivWithinAt_re_ownExt_box hJ hdisj hWm hq0 ht (hWm t ht)
  have hA1 := h.hasDerivWithinAt_re_deriv_ownExt_box hJ hdisj hWm hq0 ht (hWm t ht)
  rw [e1] at hA
  rw [e2] at hA1
  have hO := (h.hasDerivWithinAt_frzImg hv₀ (hJ ht)).mono hJ
  have hO1 := (h.hasDerivWithinAt_frzImgD hv₀ (hJ ht)).mono hJ
  have hL := (h.hasDerivWithinAt_frzLogF (hJ ht)).mono hJ
  have hlogA := (Real.hasDerivAt_log (show A1 t≠0 from hA1n)).comp_hasDerivWithinAt t hA1
  have hlogO := (Real.hasDerivAt_log (show O1 t≠0 from hO1n)).comp_hasDerivWithinAt t hO1
  have hlogGap := (Real.hasDerivAt_log hgap).comp_hasDerivWithinAt t (hA.sub hO)
  have H := (((hlogA.add hlogO).sub (hlogGap.const_mul 2)).const_mul ((6-k)/(2*k))).sub
    (hL.const_mul ((8-3*k)*(6-k)/(2*k)))
  apply H.congr_deriv
  dsimp [u,v]
  have hgap' : O t-A t≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hgap).symm
  -- All terms come from the same actual chart at the protected driver.
  change (6-k)/(2*k)*((frzA W W' a φ 2 t^2/(2*A1 t)-4/3*frzA W W' a φ 3 t)/A1 t +
    (-2*A1 t^2*O1 t/(O t-A t)^2)/O1 t -
    2*((-3*frzA W W' a φ 2 t-2*A1 t^2/(O t-A t))/(A t-O t)))-
    (8-3*k)*(6-k)/(2*k)*frzRate W W' a φ t=_
  field_simp [hA1n,hO1n,hgap,hgap']
  ring

end IGBlueprint.Lib.N3_2
