import IGBlueprint.Lib.RadSewB

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A conformal chart that satisfies the radial ODE on its own
surviving points is the actual radial map. Surjectivity onto the disk
and endpoint uniqueness prove equality of the entire ODE lifetime
domain, even for non-simple hulls. -/
theorem radial_mapping_identity {W : Angle} {T : ℝ≥0} {A : Set ℂ} {g : ℂ→ℂ}
    (hsol : ∀ z∈A,∃ y,DiskSol W T z y ∧ y T=g z)
    (honto : SurjOn g A D) :
    radialDomain W T=A ∧ EqOn (radialMap W T) g A := by
  have hsub : A⊆radialDomain W T := fun z hz=>by
    obtain ⟨y,hy,_⟩ := hsol z hz
    exact ⟨y,hy⟩
  have hEq : EqOn (radialMap W T) g A := by
    intro z hz
    obtain ⟨y,hy,he⟩ := hsol z hz
    exact (radialMap_eq hy).trans he
  refine ⟨Subset.antisymm ?_ hsub,hEq⟩
  intro z hz
  obtain ⟨w,hw,hwe⟩ := honto (radialMap_mem hz)
  obtain ⟨y,hy⟩ := hz
  obtain ⟨v,hv,hve⟩ := hsol w hw
  have ht : y T=v T := (radialMap_eq hy).symm.trans (hwe.symm.trans hve.symm)
  have he := diskSol_inj hy hv ht (left_mem_Icc.2 T.coe_nonneg)
  rw [hy.1,hv.1] at he
  exact he.symm ▸ hw

/-- The continuous inverse of an actual radial mapping-out chart
agrees on the closed disk with the inverse defined by ODE survival
and radial access limits. -/
theorem radial_inverse_identity {W : Angle} (hW : Continuous W)
    {T : ℝ≥0} {A : Set ℂ} {f g : ℂ→ℂ}
    (hsol : ∀ z∈A,∃ y,DiskSol W T z y ∧ y T=g z)
    (hg : BijOn g A D) (hf : MapsTo f D A)
    (hfg : RightInvOn f g D) (hc : ContinuousOn f (closure D)) :
    radialDomain W T=A ∧ EqOn (radialMap W T) g A ∧
      EqOn (radialInv W T) f (closure D) := by
  obtain ⟨hA,hEq⟩ := radial_mapping_identity hsol hg.surjOn
  have hInt : EqOn (radialInv W T) f D := by
    intro w hw
    have hz : f w∈radialDomain W T := hA.symm ▸ hf hw
    have he : radialMap W T (f w)=w := (hEq (hf hw)).trans (hfg hw)
    calc
      radialInv W T w=radialInv W T (radialMap W T (f w)) := congrArg (radialInv W T) he.symm
      _=f w := radialInv_radialMap hz
  refine ⟨hA,hEq,fun w hw=>?_⟩
  by_cases hwD : w∈D
  · exact hInt hwD
  · apply RadSew.radialInv_eq_limit hW hw hwD
    exact ((hc w hw).mono subset_closure).tendsto.congr'
      (by filter_upwards [self_mem_nhdsWithin (s:=D) (a:=w)] with z hz; exact (hInt hz).symm)

/-- The closed-disk generation assertion follows for the candidate
inverse whose own hull is the filled tip trace. This invokes the
actual frozen radial-domain and inverse definitions. -/
theorem diskGenerated_of_mapping_ode {W : Angle} (hW : Continuous W)
    {T : ℝ≥0} {A : Set ℂ} {f g : ℂ→ℂ}
    (hAo : IsOpen A) (hA0 : 0∈A)
    (hsol : ∀ z∈A,∃ y,DiskSol W T z y ∧ y T=g z)
    (hg : BijOn g A D) (hf : BijOn f D A) (hInv : InvOn g f D A)
    (hc : ContinuousOn f (closure D)) (hd : DifferentiableOn ℂ f D)
    (hder : deriv g 0=(Real.exp T:ℂ))
    (htrace : A=connectedComponentIn (D\radialTip W '' Icc 0 T) 0) :
    diskGenerated W T := by
  obtain ⟨hA,hEq,hF⟩ := radial_inverse_identity hW hsol hg hf.mapsTo hInv.1 hc
  have hFD := hF.mono subset_closure
  refine ⟨hc.congr (fun z hz=>hF hz),hd.congr (fun z hz=>hFD hz),?_,?_,?_,?_⟩
  · rw [hA]
    exact hf.congr hFD.symm
  · rw [hA]
    constructor
    · intro z hz
      rw [hFD hz,hEq (hf.mapsTo hz)]
      exact hInv.1 hz
    · intro z hz
      rw [hEq hz,hFD (hg.mapsTo hz)]
      exact hInv.2 hz
  · rw [hEq.deriv hAo hA0,hder]
  · rw [hA,htrace]

end IGBlueprint.Lib.N24_3
