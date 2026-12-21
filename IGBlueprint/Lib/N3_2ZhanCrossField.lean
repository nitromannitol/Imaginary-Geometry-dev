import IGBlueprint.Lib.N3_2ZhanMarkCalculus
import InteractingSLE.Spec.ZhanGT4.MTildeFrozen

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4

namespace IGBlueprint.Lib.N3_2

/-- The cross-ratio field with the current driver as a free real
coordinate, and the other driver and both force positions frozen. -/
def intermediateCross (A B C O : ℝ) : ℝ := (A-B)*(O-C)/((A-C)*(O-B))

theorem intermediateCross_hasDerivAt {A : ℝ → ℝ} {x a₁ B C O : ℝ}
    (hA : HasDerivAt A a₁ x) (hB : A x≠B) (hC : A x≠C) (hOB : O≠B) :
    HasDerivAt (fun z=>intermediateCross (A z) B C O)
      (intermediateCross (A x) B C O*(a₁/(A x-B)-a₁/(A x-C))) x := by
  unfold intermediateCross
  have H := ((hA.sub_const B).mul_const (O-C)).div
    ((hA.sub_const C).mul_const (O-B)) (mul_ne_zero (sub_ne_zero.mpr hC) (sub_ne_zero.mpr hOB))
  apply H.congr_deriv
  field_simp [sub_ne_zero.mpr hB,sub_ne_zero.mpr hC,sub_ne_zero.mpr hOB] <;> ring

/-- Actual own-coordinate space derivative of the cross ratio on a
protected two-hull box. -/
theorem intermediate_cross_space {W : ℝ → ℝ} {K : Set ℂ} {φ : ℂ → ℂ} {T : ℝ} {a W' : ℝ → ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ}
    (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (Metric.ball (y:ℂ) (2*r)) ((fun z=>QuantumZipper.fwdMap W t z+W t) '' K))
    {t : ℝ} (ht : t∈Icc b c)
    {x B C O : ℝ} (hx : (x:ℂ)∈Metric.ball (y:ℂ) r)
    (hB : (ownExt W W' a φ t x).re≠B)
    (hC : (ownExt W W' a φ t x).re≠C) (hOB : O≠B) :
    let A := fun x : ℝ=>(ownExt W W' a φ t x).re
    let A1 := fun x : ℝ=>(deriv (ownExt W W' a φ t) x).re
    let A2 := fun x : ℝ=>(deriv (deriv (ownExt W W' a φ t)) x).re
    let R := fun x=>intermediateCross (A x) B C O
    let L := fun x=>A1 x/(A x-B)-A1 x/(A x-C)
    HasDerivAt R (R x*L x) x ∧
      HasDerivAt (deriv R)
        (R x*(L x^2+A2 x*(1/(A x-B)-1/(A x-C))-A1 x^2*(1/(A x-B)^2-1/(A x-C)^2))) x := by
  intro A A1 A2 R L
  have hd (z : ℝ) (hz : (z:ℂ)∈Metric.ball (y:ℂ) r) : HasDerivAt A (A1 z) z := by
    simpa [A,A1] using h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hz 0
  have hd' : HasDerivAt A1 (A2 x) x := by
    simpa [A1,A2] using h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hx 1
  have hR := intermediateCross_hasDerivAt (hd x hx) hB hC hOB
  have hL := (hd'.div ((hd x hx).sub_const B) (sub_ne_zero.mpr hB)).sub
    (hd'.div ((hd x hx).sub_const C) (sub_ne_zero.mpr hC))
  have hp := hR.mul hL
  have hEq : (fun z=>R z*L z)=ᶠ[𝓝 x] deriv R := by
    have h1 := (hd x hx).continuousAt.eventually_ne hB
    have h2 := (hd x hx).continuousAt.eventually_ne hC
    have h3 := Complex.continuous_ofReal.continuousAt (x:=x).eventually (Metric.isOpen_ball.mem_nhds hx)
    filter_upwards [h1,h2,h3] with z hzB hzC hz
    exact (intermediateCross_hasDerivAt (hd z hz) hzB hzC hOB).deriv.symm
  refine ⟨hR,(hp.congr_deriv ?_).congr_of_eventuallyEq hEq.symm⟩
  change R x*L x*L x+R x*((A2 x*(A x-B)-A1 x*A1 x)/(A x-B)^2-
    (A2 x*(A x-C)-A1 x*A1 x)/(A x-C)^2)=_
  have hB' : A x-B≠0 := sub_ne_zero.mpr hB
  have hC' : A x-C≠0 := sub_ne_zero.mpr hC
  field_simp [hB',hC'] <;> ring

/-- The time derivative input from (4.19), (4.20), with the driver
coordinate frozen in the generator calculation. -/
theorem intermediateCross_time_deriv {A B C O : ℝ → ℝ} {s dA dB dC dO : ℝ} {J : Set ℝ}
    (hA : HasDerivWithinAt A dA J s) (hB : HasDerivWithinAt B dB J s)
    (hC : HasDerivWithinAt C dC J s) (hO : HasDerivWithinAt O dO J s)
    (hAB : A s≠B s) (hAC : A s≠C s) (hOB : O s≠B s) (hOC : O s≠C s) :
    HasDerivWithinAt (fun t=>intermediateCross (A t) (B t) (C t) (O t))
      (intermediateCross (A s) (B s) (C s) (O s)*
        ((dA-dB)/(A s-B s)+(dO-dC)/(O s-C s)-(dA-dC)/(A s-C s)-(dO-dB)/(O s-B s))) J s := by
  unfold intermediateCross
  have H := ((hA.sub hB).mul (hO.sub hC)).div ((hA.sub hC).mul (hO.sub hB))
    (mul_ne_zero (sub_ne_zero.mpr hAC) (sub_ne_zero.mpr hOB))
  apply H.congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp [sub_ne_zero.mpr hAB,sub_ne_zero.mpr hAC,sub_ne_zero.mpr hOB,sub_ne_zero.mpr hOC]
  ring

end IGBlueprint.Lib.N3_2
