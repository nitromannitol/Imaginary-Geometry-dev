import IGBlueprint.Lib.N59_2FiniteHydro
import IGBlueprint.RealReadings
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE N5_3LiftDivide

/-- The actual inverse hydro argument is an exact real lift of the
derivative of the selected finite-history hydro chart. -/
theorem finite_hydroArg_lift {A : Curve} (h0 : ∃ x : ℝ,A.start=realPt x)
    (hA : A.trace⊆closure half\{pole}) :
    Lift H (localCoord A.hydroChart) A.hydroArg := by
  obtain ⟨hc,h0',him⟩ := finite_halfCut_properties h0 hA
  have hK : IsHPHull (fillH (A.halfCut.track 1)) :=
    Hydro.isHPHull_fillH_track hc.continuousOn h0'.le
  have hE := finite_halfCut_exterior h0 hA
  have hEo : IsOpen (A.halfCut.exterior 1) := by rw [hE]; exact hK.isOpen
  have hf := finite_halfCut_hydro h0 hA
  have hg := finite_halfCut_mapOut h0 hA
  have hα := (finite_halfCut_arg h0 hA).1
  have hfc := Hydro.isConformalBijection_localCoord hf.1.1
  have hgc : DifferentiableOn ℂ (A.halfCut.g 1) (A.halfCut.exterior 1) := by
    rw [hE]
    exact hg.1.1
  have hInv := (Hydro.isHydro_unique hK hE hf).2 _ hg
  refine ⟨(hα.1.comp hfc.1.continuousOn hfc.2.mapsTo).neg,?_⟩
  intro z hz
  let f := localCoord A.hydroChart
  let g := A.halfCut.g 1
  have he : g ∘ f =ᶠ[𝓝 z] id := (QuantumZipper.isOpen_H.eventually_mem hz).mono (fun w hw => hInv w hw)
  have hder := ((hgc _ (hfc.2.mapsTo hz)).differentiableAt (hEo.mem_nhds (hfc.2.mapsTo hz))).hasDerivAt.comp z
    ((hfc.1 z hz).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  have hP : deriv g (f z)*deriv f z=1 := by
    rw [←hder.deriv,he.deriv_eq]
    exact (hasDerivAt_id z).deriv
  have hG := hα.2 _ (hfc.2.mapsTo hz)
  have hq : ArgOf (0-A.halfCut.argDeriv 1 (f z)) ((1:ℂ)/deriv g (f z)) :=
    argOf_quotient (by simpa using N4_5X.argOf_pos (show (0:ℝ)<1 by norm_num)) hG
  have hdf : (1:ℂ)/deriv g (f z)=deriv f z := by
    apply (div_eq_iff hG.1).2
    rw [mul_comm,hP]
  rw [hdf,zero_sub] at hq
  exact hq

/-- Two composed chart lifts agree on the half-plane when their
calibrations agree at one real access. This is the derivative form of
the real deck comparison, with no ambiguity by full turns. -/
theorem calibrated_compositions_equal {E E' : Set ℂ} {f g T M : ℂ→ℂ}
    {af ag aT aM : ℂ→ℝ} (hE : IsOpen E) (hE' : IsOpen E')
    (hf : DifferentiableOn ℂ f H) (hg : DifferentiableOn ℂ g H)
    (hT : DifferentiableOn ℂ T E) (hM : DifferentiableOn ℂ M H)
    (hmf : MapsTo f H E) (hmM : MapsTo M H H)
    (haf : Lift H f af) (hag : Lift H g ag)
    (haT : Lift E T aT) (haM : Lift H M aM)
    (he : EqOn (g ∘ M) (T ∘ f) H)
    {x : ℝ} {l : ℝ}
    (h₁ : Tendsto (fun z => ag (M z)+aM z) (𝓝[H] (x:ℂ)) (𝓝 l))
    (h₂ : Tendsto (fun z => aT (f z)+af z) (𝓝[H] (x:ℂ)) (𝓝 l)) :
    EqOn (fun z => ag (M z)+aM z) (fun z => aT (f z)+af z) H := by
  have ho := QuantumZipper.isOpen_H
  have hcomp {V W : Set ℂ} (hVo : IsOpen V) (hWo : IsOpen W)
      {j k : ℂ→ℂ} {aj ak : ℂ→ℝ} (hj : DifferentiableOn ℂ j W)
      (hk : DifferentiableOn ℂ k V) (hm : MapsTo k V W)
      (haj : Lift W j aj) (hak : Lift V k ak) :
      Lift V (j ∘ k) (fun z => aj (k z)+ak z) := by
    refine ⟨(haj.1.comp hk.continuousOn hm).add hak.1,fun z hz => ?_⟩
    have hd := ((hj _ (hm hz)).differentiableAt (hWo.mem_nhds (hm hz))).hasDerivAt.comp z
      ((hk z hz).differentiableAt (hVo.mem_nhds hz)).hasDerivAt
    rw [hd.deriv]
    exact N4_5X.argOf_mul (haj.2 _ (hm hz)) (hak.2 z hz)
  have hL := hcomp ho ho hg hM hmM hag haM
  have hR := hcomp ho hE hT hf hmf haT haf
  have hder (z : ℂ) (hz : z∈H) : deriv (g ∘ M) z=deriv (T ∘ f) z := by
    have heq : g ∘ M =ᶠ[𝓝 z] T ∘ f := (ho.eventually_mem hz).mono (fun w hw => he hw)
    exact heq.deriv_eq
  exact arg_lifts_eq_of_boundary_limit (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
    hL.1 hR.1 hL.2 (fun z hz => by rw [hder z hz]; exact hR.2 z hz) (N29_3E.real_mem_closure_H x) h₁ h₂

end IGBlueprint.Lib.N59_2
