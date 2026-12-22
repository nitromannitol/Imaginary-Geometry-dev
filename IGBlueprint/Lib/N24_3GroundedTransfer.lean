import IGBlueprint.Lib.N24_3GroundedPairing
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N24_3PocketInside

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace IGBlueprint.Lib.N24_3
open IGBlueprint SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.Reversal LQGMetric N30_2EnergyTesting N30_2MultiplierRiesz
open InteractingSLE.GFF QuantumZipper QuantumZipper.K3 SmallGammaGeodesics.CC

/-- The exact normalized source and cutoff terms cancel through the
conformal change whenever the regular cutoff discrepancy belongs to
the genuine surviving zero-boundary energy. -/
theorem grounded_transfer_from_energy {c : InteriorChart} (hc : c.good)
    {e e' : PlaneRay} {s t k : ℝ} {m ψ ψ' : ℂ→ℝ} {M : Fld c.U}
    (hm : Harmonic (points c.U) m)
    (hM : e.grounded (Seed.flow k 0 0) m s M)
    (hb' : e'.hasBanks (Seed.flow k 0 0) t)
    (hK : IsClosed (e.trace s)) (hK' : IsClosed (e'.trace t))
    (hKU : e.trace s⊆points c.U) (hK'V : e'.trace t⊆points c.V)
    (hψ : plateau (e.trace s) c.U ψ 1) (hψ' : plateau (e'.trace t) c.V ψ' 1)
    (hV : ZBAdmissible c.V)
    {D : Window} (hD : points D=points c.V\e'.trace t)
    (hDne : (points D).Nonempty)
    (hImage : c.g '' points D=points c.U\e.trace s)
    {v : gradClosure D (zeroSpace D)}
    (hEnergy : EnergyRep v (fun z=>ψ (c.g z)*(e.mean (Seed.flow k 0 0) s (c.g z)-m (c.g z))-
      ψ' z*(e'.mean (Seed.flow k 0 0) t z-c.imageMean k m z)))
    (φ : Test c.V) (hφ : tsupport φ⊆points D) :
    c.write k M φ=against (c.imageMean k m+ψ'*(e'.mean (Seed.flow k 0 0) t-c.imageMean k m)) φ+
      greenCov (points D) (e'.sourceTerm (Seed.flow k 0 0) t (c.imageMean k m) ψ') φ := by
  let p := Seed.flow k 0 0
  let hg := (chart_bijections hc).2
  let χ := confPushTest hg φ
  have hMap : MapsTo c.g (points D) (points c.U\e.trace s) := fun z hz=>
    hImage ▸ mem_image_of_mem _ hz
  have hDV : D≤ c.V := by change points D⊆points c.V;rw [hD];exact diff_subset
  have hOpen := c.U.isOpen.sdiff hK
  have hχ : tsupport χ⊆points c.U\e.trace s := by
    have hsub : tsupport χ⊆c.g '' tsupport φ := by
      change tsupport (confPullFun (Function.invFunOn c.g (points c.V)) c.U φ)⊆_
      -- Outside the compact conformal image the pushed test vanishes.
      have hclosed : IsClosed (c.g '' tsupport φ) :=
        (φ.hasCompactSupport.isCompact.image_of_continuousOn
          (hg.1.continuousOn.mono (hφ.trans hDV))).isClosed
      apply closure_minimal _ hclosed
      intro z hz
      by_cases hzU : z∈points c.U
      · have hz' := hg.2.surjOn.rightInvOn_invFunOn hzU
        have hphi : Function.invFunOn c.g (points c.V) z∈tsupport φ := by
          by_contra hn
          apply hz
          rw [confPullFun_of_mem (show z∈(c.U:Set ℂ) from hzU),image_eq_zero_of_notMem_tsupport hn,mul_zero]
        exact ⟨_,hphi,hz'⟩
      · exact (hz (confPullFun_of_notMem hzU)).elim
    exact hsub.trans (hImage ▸ image_mono hφ)
  obtain ⟨S,hSe,_⟩ := N22_1.sourceTerm_test p s hm hM.1 hK hKU hψ
  obtain ⟨T,hTe,_⟩ := N22_1.sourceTerm_test p t (image_mean_harmonic hc hm k) hb' hK' hK'V hψ'
  let S' := confPushTest (inverse_conformal hg) S
  have hS'e (z : ℂ) (hz : z∈points D) :
      S' z=‖deriv c.g z‖^2*e.sourceTerm p s m ψ (c.g z) := by
    rw [show (S':ℂ→ℝ)=confPullFun c.g c.V S from confPushTest_inverse_eq_confPullFun hg S,
      confPullFun_of_mem (hDV hz),hSe]
  have hSource := grounded_difference_laplacian hc hm hM.1 hb' hψ.1 hψ'.1 hD hMap
    hS'e (fun z _=>congrFun hTe z) hOpen
  let δ := fun z=>ψ (c.g z)*(e.mean p s (c.g z)-m (c.g z))-
      ψ' z*(e'.mean p t z-c.imageMean k m z)
  let φD : Test D := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have hφD : testIncl D c.V φD=φ := by ext z;rw [InteractingSLE.GFF.coe_testIncl hDV];rfl
  have hCancel := grounded_source_cancel hV hDV hDne hEnergy S' T hSource.2 φD
  rw [hφD] at hCancel
  have hCov := N4_1.greenCov_subdomain_transport hg hDV D.isOpen hOpen hImage S' φ
  rw [confPushTest_inverse_right hg S] at hCov
  have hMean := hM.2 ψ hψ χ hχ
  let f := fun z=>m z+ψ z*(e.mean p s z-m z)
  let f' := fun z=>c.imageMean k m z+ψ' z*(e'.mean p t z-c.imageMean k m z)
  have hmean : ContinuousOn (e.mean p s) (points c.U\e.trace s) := by
    intro z hz
    exact (hM.1.1 z hz.2).1.continuousAt.continuousWithinAt
  have hfe : ContinuousOn (fun z=>f (c.g z)) (points D) :=
    ((hm.continuousOn.mono diff_subset).add (hψ.1.continuous.continuousOn.mul
      (hmean.sub (hm.continuousOn.mono diff_subset)))).comp (hg.1.continuousOn.mono hDV) hMap
  have hmean' := image_mean_harmonic hc hm k
  have hcmean' : ContinuousOn (e'.mean p t) (points D) := by
    intro z hz
    have hz' : z∈points c.V\e'.trace t := by rwa [←hD]
    exact (hb'.1 z hz'.2).1.continuousAt.continuousWithinAt
  have hf'e : ContinuousOn f' (points D) :=
    (hmean'.continuousOn.mono hDV).add (hψ'.1.continuous.continuousOn.mul
      (hcmean'.sub (hmean'.continuousOn.mono hDV)))
  let b := fun z=>-chi k*c.a z
  have hb : ContinuousOn b (points D) :=
    (continuousOn_const.mul hc.2.2.2.2.2.2.1).mono hDV
  have hI₁ := N4_6FieldCompose.integrable_mul_test hfe φD
  have hI₂ := N4_6FieldCompose.integrable_mul_test hf'e φD
  have hIb := N4_6FieldCompose.integrable_mul_test hb φD
  have hδInt := N4_6FieldCompose.integrable_mul_test hSource.1.continuousOn φD
  have hFun : ∀ z,(f (c.g z)+b z)*φ z=(f' z+δ z)*φ z := by
    intro z;dsimp [f,f',δ,b,InteriorChart.imageMean];ring
  have hCov' : greenCov (points c.U\e.trace s) S χ=greenCov (points D) S' φ := hCov
  rw [chart_write_apply hc k,hMean,←hSe,hCov',←hTe]
  change against f χ+greenCov (points D) S' φ+∫ z,b z*φ z=_
  unfold against
  rw [integral_mul_confPushTest hg φ f]
  have hInt : (∫ z,f (c.g z)*φ z)+(∫ z,b z*φ z)=
      (∫ z,f' z*φ z)+(∫ z,δ z*φ z) := by
    change (∫ z,f (c.g z)*φD z)+(∫ z,b z*φD z)=(∫ z,f' z*φD z)+(∫ z,δ z*φD z)
    rw [←integral_add hI₁ hIb,←integral_add hI₂ hδInt]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      show f (c.g z)*φ z+b z*φ z=f' z*φ z+δ z*φ z
      rw [←add_mul,←add_mul,hFun]
  have hC : (∫ z,δ z*φ z)+greenCov (points D) S' φ-greenCov (points D) T φ=0 := hCancel
  change (∫ z,f (c.g z)*φ z)+greenCov (points D) S' φ+∫ z,b z*φ z=
    (∫ z,f' z*φ z)+greenCov (points D) T φ
  linarith

end IGBlueprint.Lib.N24_3
