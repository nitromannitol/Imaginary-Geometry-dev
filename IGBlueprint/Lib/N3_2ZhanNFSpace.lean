import IGBlueprint.Lib.N3_2ZhanNF
import IGBlueprint.Lib.N3_2ZhanCrossField

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N3_2

/-- The actual own-coordinate space jets of the logarithmic N/F
factor, with the other driver and the integrated Schwarzian frozen. -/
theorem intermediateNF_space {W : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    {a W' : ℝ→ℝ} (h : OwnData W K φ T a W')
    {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (Metric.ball (y:ℂ) (2*r))
      ((fun z=>QuantumZipper.fwdMap W t z+W t) '' K))
    {t : ℝ} (ht : t∈Icc b c) {x O O1 F k : ℝ}
    (hx : (x:ℂ)∈Metric.ball (y:ℂ) r)
    (hA1 : (deriv (ownExt W W' a φ t) x).re≠0)
    (hAO : (ownExt W W' a φ t x).re≠O) :
    let A := fun x : ℝ=>(ownExt W W' a φ t x).re
    let A1 := fun x : ℝ=>(deriv (ownExt W W' a φ t) x).re
    let A2 := fun x : ℝ=>(deriv (deriv (ownExt W W' a φ t)) x).re
    let A3 := fun x : ℝ=>(deriv (deriv (deriv (ownExt W W' a φ t))) x).re
    let L := fun x=>intermediateNFLog k (A x) (A1 x) O O1 F
    let α := (6-k)/(2*k)
    HasDerivAt L (α*(A2 x/A1 x-2*A1 x/(A x-O))) x ∧
      HasDerivAt (deriv L) (α*(A3 x/A1 x-(A2 x/A1 x)^2-
        2*(A2 x/(A x-O)-(A1 x/(A x-O))^2))) x := by
  intro A A1 A2 A3 L α
  have h0 (z : ℝ) (hz : (z:ℂ)∈Metric.ball (y:ℂ) r) : HasDerivAt A (A1 z) z := by
    simpa [A,A1] using h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hz 0
  have h1 (z : ℝ) (hz : (z:ℂ)∈Metric.ball (y:ℂ) r) : HasDerivAt A1 (A2 z) z := by
    simpa [A1,A2] using h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hz 1
  have h2 : HasDerivAt A2 (A3 x) x := by
    simpa [A2,A3] using h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hx 2
  have hL (z : ℝ) (hz : (z:ℂ)∈Metric.ball (y:ℂ) r)
      (h1z : A1 z≠0) (hgz : A z≠O) :
      HasDerivAt L (α*(A2 z/A1 z-2*A1 z/(A z-O))) z := by
    have hl1 := (Real.hasDerivAt_log h1z).comp z (h1 z hz)
    have hl2 := (Real.hasDerivAt_log (sub_ne_zero.mpr hgz)).comp z ((h0 z hz).sub_const O)
    have H := (((hl1.add_const (Real.log O1)).sub (hl2.const_mul 2)).const_mul α).sub_const
      ((8-3*k)*(6-k)/(2*k)*F)
    apply H.congr_deriv
    ring
  have hAt : A1 x≠0 := hA1
  have hgap : A x≠O := hAO
  have hEq : (fun z=>α*(A2 z/A1 z-2*A1 z/(A z-O)))=ᶠ[𝓝 x] deriv L := by
    have he1 := (h1 x hx).continuousAt.eventually_ne hAt
    have he0 := (h0 x hx).continuousAt.eventually_ne hgap
    have hb := Complex.continuous_ofReal.continuousAt (x:=x).eventually (Metric.isOpen_ball.mem_nhds hx)
    filter_upwards [he1,he0,hb] with z hz1 hz0 hz
    exact (hL z hz hz1 hz0).deriv.symm
  refine ⟨hL x hx hAt hgap,?_⟩
  have H := (((h2.div (h1 x hx) hAt).sub
    (((h1 x hx).div ((h0 x hx).sub_const O) (sub_ne_zero.mpr hgap)).const_mul 2)).const_mul α)
  have hfun : (fun z=>α*(A2 z/A1 z-2*(A1 z/(A z-O))))=ᶠ[𝓝 x] deriv L := by
    have hr : (fun z=>α*(A2 z/A1 z-2*(A1 z/(A z-O))))=ᶠ[𝓝 x] (fun z=>α*(A2 z/A1 z-2*A1 z/(A z-O))) :=
      Eventually.of_forall fun z=>by ring
    exact hr.trans hEq
  apply (H.congr_of_eventuallyEq hfun.symm).congr_deriv
  field_simp [hAt,sub_ne_zero.mpr hgap]
  ring

end IGBlueprint.Lib.N3_2
