import IGBlueprint.Lib.N27_5GroundedPotential
import IGBlueprint.Lib.N22_1GroundedCorrection

/-! Actual proper-bank calibration from the frozen grounded mean.
On the plateau-one collar the only difference from the full-plane
prescription is the true zero-boundary Green potential. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped N25Bank
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N27_5GroundedBank
open N22_1 N25_5BankPairing N25_5BankRead N25_2 N27_5GroundedPotential
open N30_2EnergyDistribution

/-- The actual harmonic representative of a proper grounded mean has
the same literal bank heights as its whole-plane prescription on
any genuine bank chart in the plateau-one region. -/
theorem grounded_bank_oddAcross {e : PlaneRay} {U A : Window}
    (p : Seed) (s : ℝ) (hUne : (points U).Nonempty) (hU : ZBAdmissible U)
    (hAU : A≤U) (hA : points A=points U\e.trace s)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) {M : Fld U} (hM : e.grounded p m s M)
    {r : ℝ} {f : ℂ→ℂ} (hf : BankChartHyp[points A,r,f])
    (hOne : ∀ z∈f '' halfDisk r,ψ z=1) :
    ∃ g : ℂ→ℝ,Harmonic (points A) g ∧ Represents M (points A) g ∧
      OddAcrossHyp[r,(g-e.mean p s)∘f] := by
  obtain ⟨g,hg,hRep⟩ := grounded_represents_harmonic p s hU hAU hA hm hK hKU hM
  obtain ⟨S,hS,hSA⟩ := sourceTerm_test p s hm hM.1 hK.isClosed hKU hψ
  have hAg : points A⊆e.outside s := by rw [hA];exact sdiff_subset_compl _ _
  have hMean : Harmonic (points A) (e.mean p s) := hM.1.1.mono hAg
  have hDiff : Harmonic (points A) (g-e.mean p s) := fun z hz=>(hg z hz).sub (hMean z hz)
  have hFc : Harmonic (halfDisk r) ((g-e.mean p s)∘f) :=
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
  have hOne' : ∀ z∈tsupport χ,ψ z=1 := fun z hz=>hOne z (hχW hz)
  have hAgainst : against (m+ψ*(e.mean p s-m)) χ=∫ z,e.mean p s z*χ z := by
    unfold against
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      by_cases hz : z∈tsupport χ
      · simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,hOne' z hz,one_mul,add_sub_cancel]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hz]
  have hActual := hM.2 ψ hψ χ (hA ▸ hχA)
  rw [hAgainst,←hS,←hA] at hActual
  have hGreen : ambientCovDist hUne hU hAU S χ=(∫ z,g z*χ z)-(∫ z,e.mean p s z*χ z) := by
    rw [ambientCovDist_apply]
    change greenCov (points A) S χ=_
    linarith [hActual,hRep χ hχA]
  let χA : Test A := ⟨χ,χ.contDiff,χ.hasCompactSupport,hχA⟩
  have hi : Integrable (fun z=>g z*χ z) := integrable_mul_test (continuousOn_of_harmonic hg) χA
  have hj : Integrable (fun z=>e.mean p s z*χ z) := integrable_mul_test (continuousOn_of_harmonic hMean) χA
  rw [pullAdd_zero_bank hf hAU,hGreen,←integral_sub hi hj]
  simp_rw [←sub_mul]
  rw [hχ]
  exact integral_mul_confPushTest (bankBijection hf) φ (g-e.mean p s)

/-- An actual odd harmonic extension gives a zero approach value at each
interior real base point, including the marked tip. -/
theorem oddAcross_base_limit {r : ℝ} {g : ℂ→ℝ}
    (h : OddAcrossHyp[r,g]) {x : ℝ} (hx : x∈Ioo (-r) r) :
    Tendsto g (𝓝[H] (x:ℂ)) (𝓝 0) := by
  obtain ⟨v,hv,hEq,hOdd⟩ := h
  have hxB : (x:ℂ)∈ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hx
  have hzero : v (x:ℂ)=0 := by
    have he := hOdd (x:ℂ) hxB
    have hs : star (x:ℂ)=(x:ℂ) := by simp
    rw [hs] at he
    linarith
  have hcont := (hv (x:ℂ) hxB).1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=H) (a:=(x:ℂ)))
  rw [hzero] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=H) (a:=(x:ℂ)),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB)] with z hz hzB
  exact hEq ⟨hz,hzB⟩

/-- Any calibrated whole-plane bank prescription (with the actual sheet
and derivative correction included) has the same approach value for the
proper mean. The single added term is the genuine grounded potential. -/
theorem grounded_bank_limit {r : ℝ} {g m : ℂ→ℝ} {f : ℂ→ℂ}
    (h : OddAcrossHyp[r,(g-m)∘f]) (a : ℂ→ℝ) {x c : ℝ}
    (hx : x∈Ioo (-r) r)
    (hm : Tendsto (fun z=>m (f z)+a z) (𝓝[H] (x:ℂ)) (𝓝 c)) :
    Tendsto (fun z=>g (f z)+a z) (𝓝[H] (x:ℂ)) (𝓝 c) := by
  have hp := oddAcross_base_limit h hx
  have ht := hp.add hm
  simp only [zero_add] at ht
  refine ht.congr fun z=>?_
  change (g (f z)-m (f z))+(m (f z)+a z)=g (f z)+a z
  ring

end IGBlueprint.Lib.N27_5GroundedBank

#print axioms IGBlueprint.Lib.N27_5GroundedBank.grounded_bank_oddAcross

#print axioms IGBlueprint.Lib.N27_5GroundedBank.oddAcross_base_limit
#print axioms IGBlueprint.Lib.N27_5GroundedBank.grounded_bank_limit
