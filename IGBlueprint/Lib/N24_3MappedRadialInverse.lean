import SupercriticalConformalCovariance.GM24.Bridge
import IGBlueprint.Lib.N24_3ClosedDiskConjugacy

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- A target normalized increment whose interior trajectories satisfy
the actual radial ODE is exactly the frozen radial inverse, including
the closed-disk access values. -/
theorem radial_inverse_of_physical_ode {y : PlaneRay} {s t : ℝ} (hst : s< t)
    (hs : reciprocalDisk (y.trace s) s (y.inv s))
    (ht : reciprocalDisk (y.trace t) t (y.inv t))
    (hW : Continuous (y.inward s).W)
    {F : ℂ→ℂ} (hFd : DifferentiableOn ℂ F D) (hFi : InjOn F D)
    (hFD : MapsTo F D D) (hF0 : F 0=0)
    (hFder : deriv F 0=Complex.exp (-((t-s:ℝ):ℂ)))
    (hFc : ContinuousOn F (closure D))
    (hFread : ∀ z∈D,y.inv s (pt (F z))=y.inv t (pt z))
    (hODE : ∀ z∈y.domain t,
      let Y := fun u : ℝ=>physicalRadialRead y (s+u) z
      DiskSol (y.inward s).W (t-s).toNNReal (Y 0) Y) :
    radialDomain (y.inward s).W (t-s).toNNReal=F '' D ∧
      EqOn (radialInv (y.inward s).W (t-s).toNNReal) F (closure D) ∧
      deriv (radialMap (y.inward s).W (t-s).toNNReal) 0=(Real.exp (t-s):ℂ) := by
  let T := (t-s).toNNReal
  let W := (y.inward s).W
  let A := F '' D
  let G := Function.invFunOn F D
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hAo : IsOpen A := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hFd hFi
  have hFbij : BijOn F D A := ⟨fun z hz=>mem_image_of_mem _ hz,hFi,fun z hz=>hz⟩
  have hG := SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn
      (U:=⟨D,isOpen_ball⟩) (V:=⟨A,hAo⟩) (φ:=F) (show
      SupercriticalConformalCovariance.IsConformalBijection F D A from ⟨hFd,hFbij⟩)
  have hFG : LeftInvOn F G A := hFbij.surjOn.rightInvOn_invFunOn
  have hGF : LeftInvOn G F D := hFi.leftInvOn_invFunOn
  have hsol : ∀ z∈A,∃ Y,DiskSol W T z Y ∧ Y T=G z := by
    rintro z ⟨v,hv,rfl⟩
    let w := y.inv t (pt v)
    have hw : w∈y.domain t := ht.1.1.2.2.1.mapsTo (mem_image_of_mem pt hv)
    have hODE' := hODE w hw
    let Y := fun u : ℝ=>physicalRadialRead y (s+u) w
    have hsread := physicalRadialRead_spec hs
      (unboundedComp_anti (trace_mono y hst.le) hw)
    have htread := physicalRadialRead_spec ht hw
    have hY0 : Y 0=F v := by
      rw [show Y 0=physicalRadialRead y s w by dsimp [Y];rw [add_zero]]
      exact OnePoint.coe_injective (hs.1.1.2.2.1.injOn
        (mem_image_of_mem pt hsread.1) (mem_image_of_mem pt (hFD hv))
        (hsread.2.trans (hFread v hv).symm))
    have hYT : Y T=v := by
      rw [show Y T=physicalRadialRead y t w by dsimp [Y];rw [hT];ring_nf]
      exact OnePoint.coe_injective (ht.1.1.2.2.1.injOn
        (mem_image_of_mem pt htread.1) (mem_image_of_mem pt hv) htread.2)
    refine ⟨Y,?_,hYT.trans (hGF hv).symm⟩
    exact ⟨hY0,hODE'.2⟩
  obtain ⟨hA,hmap,hinv⟩ := radial_inverse_identity hW hsol hG.2 hFbij.mapsTo hGF hFc
  have h0A : (0:ℂ)∈A := ⟨0,mem_ball_self one_pos,hF0⟩
  have hGder : deriv G 0=(Real.exp (t-s):ℂ) := by
    have he : G∘F=ᶠ[𝓝 0] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with v hv
      exact hGF hv
    have hc : deriv (G∘F) 0=1 := by rw [he.deriv_eq,deriv_id]
    rw [deriv_comp 0 (by rw [hF0];exact hG.1.differentiableAt (hAo.mem_nhds h0A))
      (hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))),hF0,hFder] at hc
    have hn : Complex.exp (-((t-s:ℝ):ℂ))≠0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hn
    rw [hc,Complex.ofReal_exp,←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  refine ⟨hA,hinv,?_⟩
  rw [hmap.deriv hAo h0A,hGder]

end IGBlueprint.Lib.N24_3
