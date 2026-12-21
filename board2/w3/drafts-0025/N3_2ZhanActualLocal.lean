import IGBlueprint.Lib.N3_2ZhanActualGenerator

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE.ZhanGT4
open QuantumZipper (fwdMap)
namespace IGBlueprint.Lib.N3_2

/-- The differentiability neighborhood required by the actual generator
comes from the protected open box. Each of the three nonconstant
factors is differentiated on the same geometric neighborhood. -/
theorem intermediate_actual_local_jets {W W' a V Q J : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    {t : ℝ} (ht : t∈Icc b c) {x B C O O1 F : ℝ} (hx : (x:ℂ)∈ball (y:ℂ) r)
    (hOB : O≠B) {k weight : ℝ} (hk : 0<k) (hk4 : k<4) (hw : 0≤weight)
    (hP : x≠V t) (hQ : x≠Q t)
    (hA1 : (deriv (ownExt W W' a φ t) x).re≠0)
    (hAO : (ownExt W W' a φ t x).re≠O)
    (hAB : (ownExt W W' a φ t x).re≠B) (hAC : (ownExt W W' a φ t x).re≠C)
    (hR : intermediateCross (ownExt W W' a φ t x).re B C O∈Ioo (0:ℝ) 1) :
    let A := fun x : ℝ=>(ownExt W W' a φ t x).re
    let A1 := fun x : ℝ=>(deriv (ownExt W W' a φ t) x).re
    let R := oneTimeLog k weight V Q J t
    let E := fun z=>Real.log (intermediateV k weight (intermediateCross (A z) B C O))
    let N := fun z=>intermediateNFLog k (A z) (A1 z) O O1 F
    ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ R z ∧ DifferentiableAt ℝ E z ∧ DifferentiableAt ℝ N z := by
  intro A A1 R E N
  have hAc := (h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hx 0).continuousAt
  have hA1c := (h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hx 1).continuousAt
  have hRc := (intermediate_cross_space h hJ hdisj ht hx hAB hAC hOB).1.continuousAt
  have hVs : ContDiffOn ℝ ∞ (intermediateV k weight) (Ioo (0:ℝ) 1) := by
    have hU := (intermediateU_smooth_positive hk hk4 hw).1.mono
      (show Ioo (0:ℝ) 1⊆Ioo (-1:ℝ) 1 from fun z hz=>⟨by linarith [hz.1],hz.2⟩)
    exact (contDiffOn_id.rpow_const_of_ne (fun _ hz=>hz.1.ne') (p:=weight/k)).mul hU
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hx),
    continuous_id.continuousAt.eventually_ne hP,continuous_id.continuousAt.eventually_ne hQ,
    hAc.eventually_ne hAO,hAc.eventually_ne hAB,hAc.eventually_ne hAC,hA1c.eventually_ne hA1,
    hRc.eventually (isOpen_Ioo.mem_nhds hR)] with z hz hp hq hao hab hac ha1 hr
  have hR := (intermediateOneLog_space (k:=k) (ρ:=weight) (Z:=V t-Q t) (A:=J t) hp hq).1.differentiableAt
  have hCross := (intermediate_cross_space h hJ hdisj ht hz hab hac hOB).1.differentiableAt
  have hVD := (hVs.differentiableOn (by simp) _ hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hE := (hVD.comp z hCross).log (intermediateV_pos hk hk4 hw hr).ne'
  have hN := (intermediateNF_space (O1:=O1) (F:=F) (k:=k) h hJ hdisj ht hz ha1 hao).1.differentiableAt
  exact ⟨hR,hE,hN⟩

end IGBlueprint.Lib.N3_2
