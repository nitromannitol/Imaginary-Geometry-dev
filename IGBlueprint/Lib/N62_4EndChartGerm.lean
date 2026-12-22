import IGBlueprint.Lib.N62_4PoleGerm
import IGBlueprint.Lib.N62_4GermTransition
import IGBlueprint.Lib.N62_4ExteriorOrder
import IGBlueprint.Lib.N62_4SectorTransition
import IGBlueprint.S62TerminalData

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- The frozen end chart gives an injective analytic coordinate in the
upper reference half-disk and a normalized exchanged germ at the pole. -/
theorem end_chart_germ {F : EndChart} {r : ℝ} {s : Side}
    (hF : F.sector r s pole) :
    InjOn F.coord (halfDisk r) ∧ MapsTo F.coord (halfDisk r) H ∧
    ∃ A : ℂ→ℂ,DifferentiableOn ℂ A (ball 0 r) ∧ A 0=0 ∧
      EqOn A (localCoord (exchange ∘ F.f)) (Hbar∩ball 0 r) ∧
      (∀ z∈ball (0:ℂ) r,A (conj z)=conj (A z)) ∧ 0<deriv A 0 := by
  obtain ⟨hr,hF0,hFc,hFi,hN,hFd,hFm,hArg,hReal⟩ := hF
  have hpt (z : ℂ) (hz : z∈halfDisk r) : pt (F.coord z)=F.f (pt z) := by
    exact N4_5.pt_value' (fun he=>N17_2Comp.pole_not_mem_half (he ▸ hFm ⟨z,hz,rfl⟩))
  have hM : MapsTo F.coord (halfDisk r) H := by
    intro z hz
    obtain ⟨u,hu,he⟩ := hFm ⟨z,hz,rfl⟩
    rw [←hpt z hz] at he
    exact OnePoint.coe_injective he ▸ hu
  have hI : InjOn F.coord (halfDisk r) := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hFi ⟨z,subset_closure hz,rfl⟩ ⟨w,subset_closure hw,rfl⟩
    rw [←hpt z hz,←hpt w hw,he]
  have hreal (x : ℝ) (hx : |x|<r) (hx0 : x≠0) :
      ∃ y : ℝ,y≠0 ∧ F.f (realPt x)=realPt y := by
    have hxabs : |x|∈Ioo 0 r := ⟨abs_pos.mpr hx0,hx⟩
    have h := hReal |x| hxabs
    simp only [if_pos rfl] at h
    have hmem : F.f (realPt x)∈s.opp.physicalRay ∨ F.f (realPt x)∈s.opp.opp.physicalRay := by
      cases s <;> rcases lt_or_gt_of_ne hx0 with hx'|hx'
      · left; simpa [Side.sign,abs_of_neg hx'] using h.1
      · right; simpa [Side.sign,abs_of_pos hx'] using h.2.1
      · right; simpa [Side.sign,abs_of_neg hx'] using h.2.1
      · left; simpa [Side.sign,abs_of_pos hx'] using h.1
    rcases hmem with ⟨y,hy,he⟩|⟨y,hy,he⟩
    · exact ⟨y,fun hz=>by simp [Side.ray,hz] at hy,he.symm⟩
    · exact ⟨y,fun hz=>by simp [Side.ray,hz] at hy,he.symm⟩
  obtain ⟨A,hAd,hA0,hAE,hAs,d,hd,hder⟩ := pole_reflect hr hF0 hFc hFi hFd hFm hreal
  exact ⟨hI,hM,A,hAd,hA0,hAE,hAs,by simpa [hder,Complex.pos_iff] using hd⟩

/-- Two arbitrary frozen end charts give a common physical conjugacy
on a whole exterior, preserving the two real orders. -/
theorem end_charts_exterior {F G : EndChart} {r : ℝ} {s : Side}
    (hF : F.sector r s pole) (hG : G.sector r s pole) :
    ∃ δ>0,∃ R T : ℂ→ℂ,
      DifferentiableOn ℂ R (exterior δ) ∧ InjOn R (exterior δ) ∧
      MapsTo R (exterior δ∩H) (halfDisk r) ∧
      DifferentiableOn ℂ T (exterior δ) ∧ InjOn T (exterior δ) ∧
      MapsTo T (exterior δ∩H) H ∧
      (∀ z∈exterior δ,z.im=0 → (T z).im=0) ∧
      (∀ z∈exterior δ,T (conj z)=conj (T z)) ∧
      StrictMonoOn (fun y : ℝ=>(T y).re) (ofReal ⁻¹' exterior δ) ∧
      (∀ y : ℝ,(y:ℂ)∈exterior δ → ∀ s : Side,y∈s.ray → (T y).re∈s.ray) ∧
      Lift (exterior δ) T (arg ∘ deriv T) ∧
      (∀ y : ℝ,(y:ℂ)∈exterior δ → ContinuousAt (arg ∘ deriv T) y ∧ (arg ∘ deriv T) y=0) ∧
      (∀ z∈exterior δ∩Hbar,pt (R z)∈EndChart.base r ∧ F.f (pt (R z))=pt z ∧
        G.f (pt (R z))=pt (T z) ∧ F.inv r (pt z)=pt (R z) ∧ G.inv r (pt (T z))=pt (R z)) := by
  obtain ⟨hFi,hFm,A,hAd,hA0,hAE,hAs,hAp⟩ := end_chart_germ hF
  obtain ⟨hGi,hGm,B,hBd,hB0,hBE,hBs,hBp⟩ := end_chart_germ hG
  obtain ⟨a,ha,har,d,hd,I,P,hAi,hId,hIm,hIH,hIb,hInv,hPd,hPi,hP,hP0,hPs,hPH,hPb,hExt⟩ :=
    exists_germ_transition hF.1 hAd hBd hA0 hB0 hAp hBp hAs hBs
  have hPR (z : ℂ) (hz : z∈ball (0:ℂ) d) (hreal : z.im=0) : (P z).im=0 := by
    have he := hPs z hz
    rw [conj_eq_iff_im.mpr hreal] at he
    exact conj_eq_iff_im.mp he.symm
  obtain ⟨δ,hδ,hδd,hSign⟩ := exterior_preserves_real_sign hd hPd hPi hP0 hPR hPH
  have hsub : ball (0:ℂ) δ⊆ball 0 d := ball_subset_ball hδd.le
  let R := fun z : ℂ=>I (-z⁻¹)
  let T := fun z : ℂ=>-(P (-z⁻¹))⁻¹
  have hInvExt (z : ℂ) (hz : z∈exterior δ) : A (I (-z⁻¹))=-z⁻¹ := hInv (hsub hz.2)
  have hRi : InjOn R (exterior δ) := by
    intro z hz w hw he
    exact exchange_complex_injective ((hInvExt z hz).symm.trans ((congrArg A he).trans (hInvExt w hw)))
  have hRd : DifferentiableOn ℂ R (exterior δ) := by
    intro z hz
    exact ((hId.differentiableAt (isOpen_ball.mem_nhds (hsub hz.2))).comp z
      (differentiableAt_inv hz.1).neg).differentiableWithinAt
  obtain ⟨hTd,hTi,hTH,hTR,hLift,hAnchor⟩ := exterior_germ_geometry hδ
    (hPi.mono hsub) hP0 (fun z hz=>hPs z (hsub hz))
    (hPH.mono_left (inter_subset_inter_left _ hsub)) (fun z hn hz=>hExt z hn (hsub hz))
  obtain ⟨hRm,hReads⟩ := exterior_sector_reads hF.1 har hδ hF.2.2.2.1 hG.2.2.2.1 hAE hBE
    (hIm.mono_left hsub) (hIH.mono_left (inter_subset_inter_left _ hsub))
    (hIb.mono_left (inter_subset_inter_left _ hsub)) (hInv.mono hsub) (hP.mono hsub)
    (hPi.mono hsub) hP0
  have hTs : ∀ z∈exterior δ,T (conj z)=conj (T z) := by
    intro z hz
    change -(P (-(conj z)⁻¹))⁻¹=conj (-(P (-z⁻¹))⁻¹)
    rw [←map_inv₀,←map_neg,hPs _ (hsub hz.2),map_neg,map_inv₀]
  obtain ⟨hL,hR⟩ := exterior_real_mono hδ hTd (fun z hz=>(hExt z hz.1 (hsub hz.2)).2)
  exact ⟨δ,hδ,R,T,hRd,hRi,hRm,hTd,hTi,hTH,hTR,hTs,exterior_centered_order hδ hL hR hSign,
    hSign,hLift,hAnchor,hReads⟩

end IGBlueprint.Lib.N62_4
