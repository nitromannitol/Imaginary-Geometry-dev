import IGBlueprint.Lib.N4_1TargetInverse
import IGBlueprint.Lib.N4_1RetargetedFilling
import InteractingSLE.Spec.Sec5.CrossRestartMobius

/-! Every compact subtrace of the protected cap has its filling
carried exactly by the normalized common chart. This applies to
inverse images of arbitrary directed reference prefixes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem targetChange_hull {a : ℝ} (ha : 0<a) {K : Set ℂ} (hK : IsHPHull K)
    (hn : (a:ℂ)∉closure K) : IsHPHull (Sec7.targetChange a '' K) := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hn
  have hdis : Disjoint (ball (Sec5.CrossRestart.mobPole (-1) a:ℂ) δ) K := by
    have he : Sec5.CrossRestart.mobPole (-1) a=a := by simp [Sec5.CrossRestart.mobPole]
    rw [he]
    exact disjoint_left.2 fun z hz hk => hball hz (subset_closure hk)
  have h := Sec5.CrossRestart.isHPHull_image (a := 1) (b := 0) (c := -1) (d := a)
    (by simpa using ha) (by norm_num) hK hδ hdis
  have he : QuantumZipper.CA.realMobius 1 0 (-1) a=Sec7.targetChange a := by
    ext z
    simp [QuantumZipper.CA.realMobius,Sec7.targetChange,sub_eq_add_neg,add_comm]
  rwa [he] at h

theorem protected_chart_filling {C Γ : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hΓ : IsCompact Γ) (hΓC : Γ⊆C) (hΓA : IsHPHull (fillH Γ))
    {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a) {E : Set ℂ} {φ : ℂ → ℂ}
    (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E)
    (hCU : C⊆targetChartDomain a l r E) :
    fillH (targetInitialChart a φ '' Γ)=targetInitialChart a φ '' fillH Γ := by
  let U := targetChartDomain a l r E
  let f := targetInitialChart a φ
  let m := Sec7.targetChange a
  let A := fillH Γ
  let B := m '' A
  let Q := m '' Γ
  have hAC : A⊆C := (fillH_mono hΓC).trans hfillC
  have hneC : (a:ℂ)∉C := fun h => (hCU h).1 rfl
  have hm : ContinuousOn m C := fun z hz =>
    (targetChange_differentiableAt (hCU hz).1).continuousAt.continuousWithinAt
  have hB : IsHPHull B := targetChange_hull ha hΓA
    (fun h => hneC (closure_minimal hAC hC.isClosed h))
  have hQc : IsCompact Q := hΓ.image_of_continuousOn (hm.mono hΓC)
  have hQH : ∀ z∈Q, 0≤z.im := by
    rintro _ ⟨w,hw,rfl⟩
    have h := hCH (hΓC hw)
    change 0≤(m w).im
    rw [Sec7.im_targetChange]
    exact div_nonneg (mul_nonneg ha.le h) (Complex.normSq_nonneg _)
  have hQE : ∀ z∈m '' C, z∉closure E := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hCU hw).2.1
  have hmC : IsCompact (m '' C) := hC.image_of_continuousOn hm
  have hdis : Disjoint (closure E) (closure B) := by
    exact disjoint_left.2 fun z hz hzB => hQE z (closure_minimal (image_mono hAC) hmC.isClosed hzB) hz
  have heq : fillH Q=B :=
    targetChange_filling ha hΓ (fun z hz => hCH (hΓC hz)) (fun h => hneC (hΓC h)) hΓA hB
  have hQcR : ContinuousOn (reflectMapOut φ) Q := by
    intro z hz
    have hclear := hQE z (image_mono hΓC hz)
    rcases lt_or_eq_of_le (hQH z hz) with hp|hp
    · have hd := hφ.1.1.differentiableAt (hE.isOpen.mem_nhds ⟨hp,fun h => hclear (subset_closure h)⟩)
      have he : reflectMapOut φ =ᶠ[𝓝 z] φ := by
        filter_upwards [isOpen_H.mem_nhds hp] with w hw
        exact reflectMapOut_of_pos φ hw
      exact (hd.congr_of_eventuallyEq he).continuousAt.continuousWithinAt
    · have hz' : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hp.symm)
      rw [hz'] at hclear
      obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hclear
      have hD : Disjoint (ball (z.re:ℂ) δ) E :=
        disjoint_left.2 fun w hw hwE => hball hw (subset_closure hwE)
      have hd := (reflectMapOut_protected hE hφ hδ hD).1.differentiableAt (ball_mem_nhds _ (by positivity))
      rw [← hz'] at hd
      exact hd.continuousAt.continuousWithinAt
  have hreal : ∀ z∈Q, z.im=0 → (reflectMapOut φ z).im=0 := by
    intro z hz hzi
    have hz' : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzi)
    have hclear := hQE z (image_mono hΓC hz)
    rw [hz'] at hclear ⊢
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hclear
    have hD : Disjoint (ball (z.re:ℂ) δ) E :=
      disjoint_left.2 fun w hw hwE => hball hw (subset_closure hwE)
    exact (reflectMapOut_protected hE hφ hδ hD).2.2.2.2 _ (mem_ball_self (by positivity)) (ofReal_im _)
  have hh : fillH (reflectMapOut φ '' Q)=φ '' B := by
    have h := mapped_filling hQc hQH (heq.symm ▸ hB) hE
      (by rw [heq]; exact hdis) hφ hQcR (fun z _ hz => reflectMapOut_of_pos φ hz) hreal
    rwa [heq] at h
  let e := affHomeo 1 one_pos (-(reflectMapOut φ 0).re)
  have hf : f=e ∘ reflectMapOut φ ∘ m := by
    ext z
    simp [f,targetInitialChart,e,m,coe_affHomeo,sub_eq_add_neg]
  have hAB : φ '' B=reflectMapOut φ '' B := by
    apply EqOn.image_eq
    intro z hz
    exact (reflectMapOut_of_pos φ (hB.1 hz)).symm
  change fillH (f '' Γ)=f '' A
  have hΓ' : f '' Γ=e '' (reflectMapOut φ '' Q) := by
    simp only [hf,Q,image_image,Function.comp_apply]
  have hA' : f '' A=e '' (reflectMapOut φ '' B) := by
    simp only [hf,B,image_image,Function.comp_apply]
  rw [hΓ',hA']
  change fillH (affHomeo 1 one_pos (-(reflectMapOut φ 0).re) '' (reflectMapOut φ '' Q))=_
  rw [fillH_image_affHomeo,hh,hAB]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.protected_chart_filling
