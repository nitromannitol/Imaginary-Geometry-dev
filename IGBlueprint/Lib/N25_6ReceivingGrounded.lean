import IGBlueprint.Lib.N27_5GroundedBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped N25Bank
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N25_6
open N22_1 N25_5BankPairing N25_5BankRead N25_2 N27_5GroundedPotential N30_2EnergyDistribution

/-- At the genuine original-window receiving bank the proper plateau
vanishes. The correction to the original harmonic background is the
same actual Green potential, whose deterministic bank estimate
ensures odd harmonic reflection, including the jump itself. -/
theorem grounded_receiving_oddAcross {e : PlaneRay} {U A : Window}
    (p : Seed) (s : ℝ) (hUne : (points U).Nonempty) (hU : ZBAdmissible U)
    (hAU : A≤U) (hA : points A=points U\e.trace s)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) {M : Fld U} (hM : e.grounded p m s M)
    {r : ℝ} {f : ℂ→ℂ} (hf : BankChartHyp[points A,r,f])
    (hZero : ∀ z∈f '' halfDisk r,ψ z=0) :
    ∃ g : ℂ→ℝ,Harmonic (points A) g∧Represents M (points A) g∧
      OddAcrossHyp[r,(g-m)∘f] := by
  obtain ⟨g,hg,hRep⟩ := grounded_represents_harmonic p s hU hAU hA hm hK hKU hM
  obtain ⟨S,hS,hSA⟩ := sourceTerm_test p s hm hM.1 hK.isClosed hKU hψ
  have hMean : Harmonic (points A) m := hm.mono hAU
  have hDiff : Harmonic (points A) (g-m) := fun z hz=>(hg z hz).sub (hMean z hz)
  have hFc : Harmonic (halfDisk r) ((g-m)∘f) :=
    harmonicOnNhd_comp_holo A.isOpen (isOpen_H.inter isOpen_ball) hDiff hf.2.1 hf.2.2.2.1
  refine ⟨g,hg,hRep,potential_oddAcross hUne hU hAU hf S hFc (fun φ=>?_ )⟩
  let W := bankImage hf
  let ρ := confPushTest (bankBijection hf) φ
  let χ : Test U := (TestFunction.monoCLM ℝ (n₁:=⊤) (n₂:=⊤) (Ω₁:=W) (Ω₂:=U)) ρ
  have hWA : W≤A := image_subset_iff.2 hf.2.2.2.1
  have hWU : W≤U := hWA.trans hAU
  have hχ : (χ:ℂ→ℝ)=ρ := by simp [χ,TestFunction.monoCLM_apply,hWU]
  have hχW : tsupport χ⊆points W := by rw [hχ];exact ρ.tsupport_subset
  have hχA : tsupport χ⊆points A := hχW.trans hWA
  have hZero' : ∀ z∈tsupport χ,ψ z=0 := fun z hz=>hZero z (hχW hz)
  have hAgainst : against (m+ψ*(e.mean p s-m)) χ=∫ z,m z*χ z := by
    unfold against
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      by_cases hz : z∈tsupport χ
      · simp [hZero' z hz]
      · simp [image_eq_zero_of_notMem_tsupport hz]
  have hActual := hM.2 ψ hψ χ (hA ▸ hχA)
  rw [hAgainst,←hS,←hA] at hActual
  have hGreen : ambientCovDist hUne hU hAU S χ=(∫ z,g z*χ z)-(∫ z,m z*χ z) := by
    erw [ambientCovDist_apply hUne hU hAU]
    change greenCov (points A) S χ=_
    linarith [hActual,hRep χ hχA]
  let χA : Test A := ⟨χ,χ.contDiff,χ.hasCompactSupport,hχA⟩
  have hi : Integrable (fun z=>g z*χ z) := integrable_mul_test (continuousOn_of_harmonic hg) χA
  have hj : Integrable (fun z=>m z*χ z) := integrable_mul_test (continuousOn_of_harmonic hMean) χA
  rw [pullAdd_zero_bank hf hAU,hGreen,←integral_sub hi hj]
  simp_rw [←sub_mul]
  rw [hχ]
  exact integral_mul_confPushTest (bankBijection hf) φ (g-m)

end IGBlueprint.Lib.N25_6
