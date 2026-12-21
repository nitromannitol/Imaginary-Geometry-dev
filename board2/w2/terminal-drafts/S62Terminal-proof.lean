import IGBlueprint.RealReadings
import IGBlueprint.S60Shore
import IGBlueprint.Lib.N62_4ActualProbeCompare
import IGBlueprint.Lib.N62_4PoleGerm
import IGBlueprint.Lib.N62_4GermTransition
import IGBlueprint.Lib.N62_4ExteriorOrder
import IGBlueprint.Lib.N62_4SectorTransition
import IGBlueprint.Lib.N62_4SectorField
import IGBlueprint.Lib.N62_4CenteredExterior
import IGBlueprint.Lib.N62_4ProbeCapacity
import IGBlueprint.Lib.N62_4TerminalSelection
import IGBlueprint.Lib.N62_4FarMatchedRead
import IGBlueprint.Lib.N62_4ChartUniform
import IGBlueprint.Lib.N62_4HeldFarCarrier
import IGBlueprint.Lib.N62_4ComparisonCarrier
import IGBlueprint.Lib.N62_4ExteriorCollar
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A held stage has already absorbed the real angle into the
field. Its initial data include all the genuine probes that will
be used for this comparison. Two stages need no joint Markov law. -/

structure HeldStage where
  w : Word
  probes : ℕ → ℝ
  h : HField
  X : Stage

def heldLaw {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (D : Ω → HeldStage) :=
  Conditional P (fun x => ((D x).w,(D x).probes)) (fun x => ((D x).X,(D x).h))
    (fun b J => b.1.ready ∧ J ≪ coupled k b.1)

structure EndChart where
  f : SphereMap
  arg : ℂ → ℝ

namespace EndChart

def base (r : ℝ) := pt '' closure (halfDisk r)
def coord (F : EndChart) := localCoord F.f
def inv (F : EndChart) (r : ℝ) := InverseOn F.f (base r)
def pull (F : EndChart) (k r : ℝ) (h : HField) := coordField (hCap r) F.coord F.arg (chi k) h

/-- The reference chart is centered at 0. Its real s ray
represents the genuine side. At infinity the signs reverse. -/
def sector (F : EndChart) (r : ℝ) (s : Side) (y : Sph) :=
  let R := if y = pole then s.opp else s
  0 < r ∧ F.f (pt 0) = y ∧
  ContinuousOn F.f (base r) ∧ InjOn F.f (base r) ∧
  F.f '' base r ∈ 𝓝[closure half] y ∧
  DifferentiableOn ℂ F.coord (halfDisk r) ∧ MapsTo F.f (pt '' halfDisk r) half ∧
  Lift (halfDisk r) F.coord F.arg ∧
  ∀ v ∈ Ioo (0 : ℝ) r,
    F.f (realPt (s.sign*v)) ∈ R.physicalRay ∧
    F.f (realPt (-s.sign*v)) ∈ R.opp.physicalRay ∧
    Tendsto F.arg (𝓝[halfDisk r] ((s.sign*v : ℝ) : ℂ)) (𝓝 0)

def available (F : EndChart) (D : HeldStage) (s : Side) (r x : ℝ) :=
  x ∈ Ioo 0 r ∧ F.f (realPt (s.sign*x)) ∈ realPt '' range D.probes

def carries (F : EndChart) (D : HeldStage) (r : ℝ) (A : Curve) :=
  A.trace ⊆ F.f '' base r ∧ A.subarc D.X.path

end EndChart

def terminalWeights (D : HeldStage) (s : Side) (g m : ℝ) :=
  D.w.total s = g ∧ D.w.total s.opp = m

def sharedSector (k r : ℝ) (s : Side) (A B : HeldStage) (F G : EndChart) :=
  F.sector r s.opp pole ∧ G.sector r s.opp pole ∧ F.pull k r A.h = G.pull k r B.h ∧
    Ioo 0 r ⊆ closure {x | F.available A s.opp r x ∧ G.available B s.opp r x}

def commonTerminal (r : ℝ) (A B : HeldStage) (F G : EndChart) :=
  ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
    let X := A.X.path.part u 1
    let Y := B.X.path.part v 1
    F.carries A r X ∧ G.carries B r Y ∧
      X.map (F.inv r) = Y.map (G.inv r)

/-- 62.4. Probes in the two systems need only have a common
dense subfamily. Each conditional law is tested separately.
Earlier separated intervals need not be legal. -/
theorem n62_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (A B : Ω → HeldStage)
    (hk : flowing k) (hP : IsProbabilityMeasure P) (ha : heldLaw k P A) (hb : heldLaw k P B) :
    ∀ᵐ x ∂P, ∀ s g m, g ∈ Ioo (-2) (avoid k) → -2 < m →
      terminalWeights (A x) s g m → terminalWeights (B x) s g m →
      (A x).X.life = ⊤ → (B x).X.life = ⊤ →
      ∀ r F G, sharedSector k r s (A x) (B x) F G →
        commonTerminal r (A x) (B x) F G := by
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in
  open scoped ComplexConjugate ComplexOrder in
  have end_chart_germ {F : EndChart} {r : ℝ} {s : Side}
      (hF : F.sector r s pole) :
      InjOn F.coord (halfDisk r) ∧ MapsTo F.coord (halfDisk r) H ∧
      ∃ A : ℂ→ℂ,DifferentiableOn ℂ A (ball 0 r) ∧ A 0=0 ∧
        EqOn A (localCoord (exchange∘F.f)) (Hbar∩ball 0 r) ∧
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
        Lift (exterior δ) T (arg∘deriv T) ∧
        (∀ y : ℝ,(y:ℂ)∈exterior δ → ContinuousAt (arg∘deriv T) y ∧ (arg∘deriv T) y=0) ∧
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
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in
  open scoped ComplexConjugate ComplexOrder in
  have end_charts_exterior {F G : EndChart} {r : ℝ} {s : Side}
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
        Lift (exterior δ) T (arg∘deriv T) ∧
        (∀ y : ℝ,(y:ℂ)∈exterior δ → ContinuousAt (arg∘deriv T) y ∧ (arg∘deriv T) y=0) ∧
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
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in
  open scoped ComplexConjugate ComplexOrder in
  have selected_exterior_field {k r δ : ℝ} (hδ : 0<δ)
      {F G : EndChart} {s : Side} (hF : F.sector r s pole) (hG : G.sector r s pole)
      {R T : ℂ→ℂ}
      (hRd : DifferentiableOn ℂ R (exterior δ)) (hRi : InjOn R (exterior δ))
      (hRm : MapsTo R (exterior δ∩H) (halfDisk r))
      (hTd : DifferentiableOn ℂ T (exterior δ)) (hTi : InjOn T (exterior δ))
      (hTm : MapsTo T (exterior δ∩H) H)
      (hLift : Lift (exterior δ) T (arg∘deriv T))
      (hGround : ∀ y : ℝ,(y:ℂ)∈exterior δ → ContinuousAt (arg∘deriv T) y ∧ (arg∘deriv T) y=0)
      (hRead : ∀ z∈exterior δ∩Hbar,pt (R z)∈EndChart.base r ∧
        F.f (pt (R z))=pt z ∧ G.f (pt (R z))=pt (T z) ∧
        F.inv r (pt z)=pt (R z) ∧ G.inv r (pt (T z))=pt (R z))
      {x y q : ℝ} (hx : (x:ℂ)∈exterior δ) (hq : q∈Ioo 0 r)
      (hFx : F.f (realPt (s.sign*q))=realPt x)
      (hGy : G.f (realPt (s.sign*q))=realPt y)
      {h₁ h₂ : HField} (hField : F.pull k r h₁=G.pull k r h₂) :
      T x=(y:ℂ) ∧
      let W : Window := ⟨exterior δ∩H,(exterior_open δ).inter QuantumZipper.isOpen_H⟩
      restrictField W h₁=pullAdd W T (fun z=>-chi k*(arg∘deriv T) z) h₂ := by
    have hxbar : (x:ℂ)∈Hbar := by simp [Hbar]
    obtain ⟨hRbase,hFroot,hGroot,hInvF,hInvG⟩ := hRead x ⟨hx,hxbar⟩
    have hqbase : realPt (s.sign*q)∈EndChart.base r := by
      refine ⟨(s.sign*q:ℝ),N6_3Nest.cdisk_sub_closure hF.1 ⟨by simp,?_⟩,rfl⟩
      rw [norm_real,Real.norm_eq_abs]
      cases s <;> simp [Side.sign,abs_of_pos hq.1,hq.2.le]
    have hRoot : R x=(s.sign*q:ℝ) :=
      OnePoint.coe_injective (hF.2.2.2.1 hRbase hqbase (hFroot.trans hFx.symm))
    have hTxy : T x=(y:ℂ) := by
      apply OnePoint.coe_injective
      rw [←hGroot,hRoot]
      exact hGy
    obtain ⟨hFi,hFm,A,hAd,hA0,hAE,hAs,hAp⟩ := end_chart_germ hF
    obtain ⟨hGi,hGm,B,hBd,hB0,hBE,hBs,hBp⟩ := end_chart_germ hG
    have hIR : EqOn (F.coord∘R) id (exterior δ∩H) := by
      intro z hz
      change value (F.f (pt (R z)))=z
      rw [(hRead z ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩).2.1,N4_1.value_pt]
    have hTR : EqOn (G.coord∘R) T (exterior δ∩H) := by
      intro z hz
      change value (G.f (pt (R z)))=T z
      rw [(hRead z ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩).2.2.1,N4_1.value_pt]
    refine ⟨hTxy,?_⟩
    exact sector_exterior_field hδ hF.2.2.2.2.2.1 hFi hFm hF.2.2.2.2.2.2.2.1
      hG.2.2.2.2.2.1 hGi hGm hG.2.2.2.2.2.2.2.1 hRd
      (hRi.mono inter_subset_left) hRm hTd (hTi.mono inter_subset_left) hTm hLift hIR hTR
      hx hRoot (hF.2.2.2.2.2.2.2.2 q hq).2.2 (hG.2.2.2.2.2.2.2.2 q hq).2.2
      (hGround x hx).1 (hGround x hx).2 hField
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in
  open scoped ComplexConjugate ComplexOrder in
  have terminal_of_probe_agreement {k : ℝ} {A B : HeldStage} {r : ℝ}
      {F G : EndChart} {s : Side}
      (hF : F.sector r s pole) (hG : G.sector r s pole)
      (ha : A.X.path.Simple) (hb : B.X.path.Simple)
      {E : Set (Word × (Curve × HField))} {j : ℕ} {x y : ℝ}
      (hpa : FarProbeTest k E j A.w x A.X.path A.h)
      (hpb : FarProbeTest k E j B.w y B.X.path B.h)
      (hTraceA : (physicalProbe k A.w x A.h).trace⊆F.f '' EndChart.base r)
      (hTraceB : (physicalProbe k B.w y B.h).trace⊆G.f '' EndChart.base r)
      (hEq : (physicalProbe k A.w x A.h).map (F.inv r)=
        (physicalProbe k B.w y B.h).map (G.inv r)) :
      commonTerminal r A B F G := by
    obtain ⟨u,hu,v,hv,hAT,hBT,he⟩ := sector_holder_tails ha hb hpa.1 hpb.1
      hpa.2.2.2.1 hpb.2.2.2.1 hF.2.2.1 hG.2.2.1
      hF.2.2.2.1 hG.2.2.2.1 hTraceA hTraceB hEq
    exact ⟨u,hu,v,hv,⟨hAT,u,⟨hu.1.le,hu.2.le⟩,1,⟨hu.2.le,le_rfl⟩,rfl⟩,
      ⟨hBT,v,⟨hv.1.le,hv.2.le⟩,1,⟨hv.2.le,le_rfl⟩,rfl⟩,he⟩
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in
  open scoped ComplexConjugate ComplexOrder in
  have exists_held_chart_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
      {A B : Ω→HeldStage} (ha : heldLaw k P A) (hb : heldLaw k P B) :
      ∃ G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve,
      ∃ S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve,
      ∃ E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside,
      ∃ U : Set (Word × (Curve × HField)),MeasurableSet U ∧
        (∀ p∈U,p.1.ready) ∧
        (∀ w,w.ready → ∀ᵐ z ∂paired k w,(w,z)∈U) ∧
        (∀ p∈U,∀ᵐ x ∂gauss,∀ i,(p.1,x)∈diskCodeValid ChartCodeGood primCode i →
          G i (openingWord p.1,E i (x,p.2.2))=S i (x,p.2.1)) ∧
        (∀ i x (L : Launch),L.valid (diskRadiiNest i) →
          EqOn (primCode x) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
          EqOn (fun z=>(logCode x z).im) L.arg (points (diskRadiiNest i).middle.inside) →
          (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
            Tendsto (fun u=>pt (primCode x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
          (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (x,c)=L.segment (diskRadiiNest i) c) ∧
            ∀ h,E i (x,h)=L.localField (diskRadiiNest i) k h) ∧
        (∀ᵐ ω ∂P,
          ((A ω).w.ready ∧ (A ω).X∈PathMeasurable.good ∧
            ((A ω).X.life=⊤ → N4_5I.Good (A ω).X.path) ∧
            FarProbeFamily k U (A ω).w (A ω).probes (A ω).X (A ω).h) ∧
          ((B ω).w.ready ∧ (B ω).X∈PathMeasurable.good ∧
            ((B ω).X.life=⊤ → N4_5I.Good (B ω).X.path) ∧
            FarProbeFamily k U (B ω).w (B ω).probes (B ω).X (B ω).h)) := by
    obtain ⟨G,S,E,U,hU,hReady,hFull,hTest,hCode⟩ := exists_chart_uniform hk.1 h41
    exact ⟨G,S,E,U,hU,hReady,hFull,hTest,hCode,
      (ae_held_far_carrier hk h41 ha hU hFull).and (ae_held_far_carrier hk h41 hb hU hFull)⟩
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in
  open scoped ComplexConjugate ComplexOrder in
  have shared_sector_of_held_samples {k : ℝ} (hk : flowing k)
      {A B : HeldStage} {C : Set (Word × (Curve × HField))}
      (ha : A.w.ready) (hb : B.w.ready)
      (haGood : A.X∈PathMeasurable.good) (hbGood : B.X∈PathMeasurable.good)
      (haS : A.X.path.Simple) (hbS : B.X.path.Simple)
      (haFar : FarProbeFamily k C A.w A.probes A.X A.h)
      (hbFar : FarProbeFamily k C B.w B.probes B.X B.h)
      (haTop : A.X.life=⊤) (hbTop : B.X.life=⊤)
      {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
      {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
      {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
      (hReady : ∀ p∈C,p.1.ready)
      (hTest : ∀ p∈C,∀ᵐ X ∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
        G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
      (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
        EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
        EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
        (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
          Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
        (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
          ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
      {s : Side} {g m r : ℝ} (hg : g∈Ioo (-2) (avoid k)) (hm : -2<m)
      (hwtA : terminalWeights A s g m) (hwtB : terminalWeights B s g m)
      {F F' : EndChart} (hShared : sharedSector k r s A B F F') :
      commonTerminal r A B F F' := by
    obtain ⟨hF,hF',hField,hDense⟩ := hShared
    have hr := hF.1
    have htot (b : Side) : A.w.total b=B.w.total b := by
      cases s <;> cases b <;> first | exact hwtA.1.trans hwtB.1.symm | exact hwtA.2.trans hwtB.2.symm
    obtain ⟨δ,hδ,R,T,hRd,hRi,hRm,hTd,hTi,hTH,hTR,hTs,hOrd,hSign,hLift,hAnchor,hRead⟩ :=
      end_charts_exterior hF hF'
    have hFs (v : ℝ) (hv : v∈Ioo 0 r) : F.f (realPt (s.opp.sign*v))∈s.physicalRay := by
      have hh := hF.2.2.2.2.2.2.2.2 v hv
      cases s <;> simpa [Side.opp] using hh.1
    have hF's (v : ℝ) (hv : v∈Ioo 0 r) : F'.f (realPt (s.opp.sign*v))∈s.physicalRay := by
      have hh := hF'.2.2.2.2.2.2.2.2 v hv
      cases s <;> simpa [Side.opp] using hh.1
    have hDense' : Ioo 0 r⊆closure {v : ℝ | v∈Ioo 0 r ∧
        F.f (realPt (s.opp.sign*v))∈realPt '' range A.probes ∧
        F'.f (realPt (s.opp.sign*v))∈realPt '' range B.probes} := by
      apply hDense.trans
      apply closure_mono
      rintro v ⟨⟨hv,hvF⟩,-,hvG⟩
      exact ⟨hv,hvF,hvG⟩
    obtain ⟨j,hj,hMarksA,hMarksB,t,ht,i,l,hFx,hF'y,hxs,hys,hxFar,hyFar,hTestA,hTestB,hTraceA,hTraceB⟩ :=
      select_terminal_probes haFar hbFar haTop hbTop haGood hbGood
        (hwtA.1.symm ▸ hg) (hwtA.2.symm ▸ hm) (hwtB.1.symm ▸ hg) (hwtB.2.symm ▸ hm)
        hr hF.2.2.1 hF'.2.2.1 hF.2.1 hF'.2.1 hFs hF's hDense'
        hF.2.2.2.2.1 hF'.2.2.2.2.1 δ⁻¹ hr
    let x := A.probes i
    let y := B.probes l
    let a := probeStage k A.w x A.h
    let b := probeStage k B.w y B.h
    let wa := N42_1RootCode.root k A.w x
    let wb := N42_1RootCode.root k B.w y
    let ha' := probeField x A.h
    let hb' := probeField y B.h
    have hxExt : (x:ℂ)∈exterior δ := (exterior_real_iff hδ).mpr (hj.trans hxFar)
    have htr : t∈Ioo 0 r := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hTxy,hPhysicalField⟩ := selected_exterior_field hδ hF hF' hRd hRi hRm hTd hTi hTH
      hLift hAnchor hRead hxExt htr hFx hF'y hField
    obtain ⟨haGen,haTop',haS',haW,ha0,haSimple,hCapA⟩ := far_probe_capacity hTestA
    obtain ⟨hbGen,hbTop',hbS',hbW,hb0,hbSimple,hCapB⟩ := far_probe_capacity hTestB
    obtain ⟨-,-,-,hMapA⟩ := far_test_stage hTestA
    obtain ⟨-,-,-,hMapB⟩ := far_test_stage hTestB
    have hE₁ : (wa,(a.path,ha'))∈C := by
      rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated haGen)]
      exact hTestA.2.2.2.2.2.1
    have hE₂ : (wb,(b.path,hb'))∈C := by
      rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hbGen)]
      exact hTestB.2.2.2.2.2.1
    have hOpen' : openingWord wa=openingWord wb := far_opening_pair hk.1 ha.1 hb.1 hxs hys
      ((hMarksA _ hxFar).2 s) ((hMarksB _ hyFar).2 s) (hMarksA _ hxFar).1 (hMarksB _ hyFar).1 (htot s)
    let O₀ := (fun z : ℂ=>z+x)⁻¹' exterior δ
    let P := fun z : ℂ=>T (z+x)-y
    let μ := fun z : ℂ=>(arg∘deriv T) (z+x)
    obtain ⟨hO₀,hO₀0,hPd,hPi,hPH,hP0,hPR,hPs,hPOrd,hPSide,hμ⟩ :=
      centered_exterior_geometry hTd hTi hTH hTR hTs hOrd hLift hxExt hTxy
    let O₁ := O₀∩{z : ℂ | (j:ℝ)<‖z+x‖}
    let O := O₁∩{z : ℂ | (j:ℝ)<‖T (z+x)‖}
    have hO₁ : IsOpen O₁ := hO₀.inter (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))
    have hTcont : ContinuousOn (fun z : ℂ=>T (z+x)) O₁ :=
      hTd.continuousOn.comp (continuous_id.add continuous_const).continuousOn inter_subset_left
    have hO : IsOpen O := (continuous_norm.comp_continuousOn hTcont).isOpen_inter_preimage hO₁ isOpen_Ioi
    have hOO₀ : O⊆O₀ := fun z hz=>hz.1.1
    have hO0 : (0:ℂ)∈O := by
      refine ⟨⟨hO₀0,?_⟩,?_⟩
      · simpa [norm_real,Real.norm_eq_abs] using hxFar
      · simpa [hTxy,norm_real,Real.norm_eq_abs] using hyFar
    have hOs : MapsTo conj O O := by
      intro z hz
      have he : conj z+(x:ℂ)=conj (z+x) := by simp
      refine ⟨⟨?_,?_⟩,?_⟩
      · change conj z+(x:ℂ)∈exterior δ
        rw [he]
        exact ⟨fun h=>hz.1.1.1 (by simpa using congrArg conj h),
          by rw [←map_inv₀,←map_neg,mem_ball_zero_iff,norm_conj]; exact mem_ball_zero_iff.mp hz.1.1.2⟩
      · change (j:ℝ)<‖conj z+(x:ℂ)‖
        rwa [he,norm_conj]
      · change (j:ℝ)<‖T (conj z+(x:ℂ))‖
        rwa [he,hTs _ hz.1.1,norm_conj]
    have hPp : 0<deriv P 0 := by
      obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO₀ 0 hO₀0
      obtain ⟨d,hd,hder⟩ := N4_6PositiveReal.reflected_deriv_positive (F:=P) (x:=0)
        hε (by simpa using hPd.mono hεO)
        (by simpa using fun z hz hr=> (hPR z (hεO hz)).2 hr)
        (by simpa using hPH.mono_left (inter_subset_inter_left H hεO))
        (by simpa using hPi.mono (inter_subset_left.trans hεO : ball (0:ℂ) ε∩H⊆O₀))
      simpa [hder,Complex.pos_iff] using hd
    let V : Window := ⟨exterior δ∩H,(exterior_open δ).inter QuantumZipper.isOpen_H⟩
    let W : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
    have hX : MapsTo (fun z : ℂ=>z+x) (points W) (points V) := fun z hz=>
      ⟨hz.1.1.1,by change 0<(z+(x:ℂ)).im; simpa using (show 0<z.im from hz.2)⟩
    have hCenteredField := probeField_common_shift (V:=V) (W:=W) (k:=k) (x:=x) (y:=y)
      inter_subset_right inter_subset_right (hTd.mono inter_subset_left) (hTi.mono inter_subset_left)
      hTH (hLift.1.mono inter_subset_left) hX hPhysicalField
    have hPOrd' : StrictMonoOn (fun z : ℝ=>(P z).re) (ofReal ⁻¹' O) := hPOrd.mono (preimage_mono hOO₀)
    have hPReal (v : ℝ) (hv : (v:ℂ)∈O) : P v=((P v).re:ℂ) :=
      Complex.ext rfl (by simp [(hPR v (hOO₀ hv)).2 (ofReal_im v)])
    have hNoMark (v : ℝ) (hv : (v:ℂ)∈O) (hv0 : v≠0) : v∉wa.marks ∧ (P v).re∉wb.marks := by
      have h1 : (j:ℝ)<|v+x| := by simpa [←ofReal_add,norm_real,Real.norm_eq_abs] using hv.1.2
      have h2 : (j:ℝ)<|(P v).re+y| := by
        have he : T ((v:ℂ)+x)=(((P v).re+y:ℝ):ℂ) := by
          rw [Complex.ofReal_add,←hPReal v hv]
          dsimp [P]
          ring
        simpa [he,norm_real,Real.norm_eq_abs] using hv.2
      have hPv : (P v).re≠0 := by
        intro h
        rcases lt_or_gt_of_ne hv0 with hl|hr
        · have hh := hPOrd' hv (show ((0:ℝ):ℂ)∈O by simpa using hO0) hl
          simp [h,hP0] at hh
        · have hh := hPOrd' (show ((0:ℝ):ℂ)∈O by simpa using hO0) hv hr
          simp [h,hP0] at hh
      exact ⟨far_probe_unmarked ha.1 hv0 (hMarksA _ h1).1,
        far_probe_unmarked hb.1 hPv (hMarksB _ h2).1⟩
    have hPhysReal (v : ℝ) (hv : (v:ℂ)∈O) :
        (j:ℝ)<|v+x| ∧ (j:ℝ)<|(P v).re+y| ∧
        ∀ s : Side,v+x∈s.ray → (P v).re+y∈s.ray := by
      have h1 : (j:ℝ)<|v+x| := by simpa [←ofReal_add,norm_real,Real.norm_eq_abs] using hv.1.2
      have he : T ((v:ℂ)+x)=(((P v).re+y:ℝ):ℂ) := by
        rw [Complex.ofReal_add,←hPReal v hv]
        dsimp [P]
        ring
      have h2 : (j:ℝ)<|(P v).re+y| := by simpa [he,norm_real,Real.norm_eq_abs] using hv.2
      refine ⟨h1,h2,?_⟩
      intro s hs
      have hh := hSign (v+x) (by exact_mod_cast hv.1.1) s hs
      push_cast at hh
      rwa [he,ofReal_re] at hh
    have hCumulative (v : ℝ) (hv : (v:ℂ)∈O) (b : Side) (hbv : v∈b.ray) :
        wa.cum b |v|=wb.cum b |(P v).re| := by
      obtain ⟨hfar₁,hfar₂,hSide⟩ := hPhysReal v hv
      have hne : v+x≠0 := fun he=>by simp [he] at hfar₁
      obtain ⟨s,hs⟩ : ∃ s : Side,v+x∈s.ray := by
        rcases lt_or_gt_of_ne hne with h|h
        · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
        · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩
      exact far_matched_cum hk.1 ha.1 hb.1 htot hbv (hPSide v (hOO₀ hv) b hbv) hs (hSide s hs)
        ((hMarksA _ hfar₁).2 s) ((hMarksB _ hfar₂).2 s) (hMarksA _ hfar₁).1 (hMarksB _ hfar₂).1
    have hLocal (z : ℝ) (hz : (z:ℂ)∈O) (b : Side) (hbz : z∈b.ray) :
        ∃ B₀ : Set ℂ,IsOpen B₀ ∧ (z:ℂ)∈B₀ ∧ B₀⊆O ∧
          ∀ v : ℝ,(v:ℂ)∈B₀ → v∈b.ray ∧ v∉wa.marks ∧ wa.cum b |v|=wa.cum b |z| := by
      have hfar := (hPhysReal z hz).1
      have hne : z+x≠0 := fun he=>by simp [he] at hfar
      obtain ⟨s,hs⟩ : ∃ s : Side,z+x∈s.ray := by
        rcases lt_or_gt_of_ne hne with h|h
        · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
        · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩
      let B₀ := (O∩{v : ℂ | 0<b.sign*v.re})∩{v : ℂ | 0<s.sign*(v.re+x)}
      refine ⟨B₀,(hO.inter (isOpen_lt continuous_const (continuous_const.mul continuous_re))).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_re.add continuous_const))),
        ⟨⟨hz,by simpa using hbz⟩,by simpa using hs⟩,fun v hv=>hv.1.1,?_⟩
      intro v hv
      have hvO : (v:ℂ)∈O := hv.1.1
      have hvb : v∈b.ray := by simpa using hv.1.2
      have hvs : v+x∈s.ray := by simpa using hv.2
      have hvNe : v≠0 := fun he=>by simp [Side.ray,he] at hvb
      have hfv := (hPhysReal v hvO).1
      have hvCum := far_probe_cum hk.1 ha.1 (r:=b) (le_of_lt hvb) hvs ((hMarksA _ hfv).2 s) (hMarksA _ hfv).1
      have hzCum := far_probe_cum hk.1 ha.1 (r:=b) (le_of_lt hbz) hs ((hMarksA _ hfar).2 s) (hMarksA _ hfar).1
      exact ⟨hvb,(hNoMark v hvO hvNe).1,hvCum.trans hzCum.symm⟩
    let K₁ := closure half∩(translate (x:ℂ))⁻¹' (F.f '' EndChart.base r)
    let K₂ := closure half∩(translate (y:ℂ))⁻¹' (F'.f '' EndChart.base r)
    let F₁ := F.inv r∘translate x
    let F₂ := F'.inv r∘translate y
    obtain ⟨hK₁,hF₁c⟩ := comparison_compact hF.2.2.1 hF.2.2.2.1
      (N5_2.continuous_translate (x:ℂ)).continuousOn
    obtain ⟨hK₂,hF₂c⟩ := comparison_compact hF'.2.2.1 hF'.2.2.2.1
      (N5_2.continuous_translate (y:ℂ)).continuousOn
    have hF₁i : InjOn F₁ K₁ := by
      intro z hz w hw he
      have h := congrArg F.f he
      change F.f (F.inv r (translate x z))=F.f (F.inv r (translate x w)) at h
      rw [(inv_spec hz.2).2,(inv_spec hw.2).2] at h
      exact N5_2L.translate_injective _ h
    have hF₂i : InjOn F₂ K₂ := by
      intro z hz w hw he
      have h := congrArg F'.f he
      change F'.f (F'.inv r (translate y z))=F'.f (F'.inv r (translate y w)) at h
      rw [(inv_spec hz.2).2,(inv_spec hw.2).2] at h
      exact N5_2L.translate_injective _ h
    have hA : a.path.trace⊆K₁ := by
      intro z hz
      refine ⟨N4_1.trace_path_subset haGen hz,?_⟩
      have h := mem_image_of_mem (translate x) hz
      rw [←N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn,←hMapA] at h
      exact hTraceA h
    have hB : b.path.trace⊆K₂ := by
      intro z hz
      refine ⟨N4_1.trace_path_subset hbGen hz,?_⟩
      have h := mem_image_of_mem (translate y) hz
      rw [←N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn,←hMapB] at h
      exact hTraceB h
    have hPhysical (z : ℂ) (hz : z∈O∩Hbar) : pt z∈K₁ ∧ pt (P z)∈K₂ ∧
        F₁ (pt z)=F₂ (pt (P z)) := by
      have hExt : z+x∈exterior δ∩Hbar := ⟨hz.1.1.1,by change 0≤(z+(x:ℂ)).im; simpa using (show 0≤z.im from hz.2)⟩
      obtain ⟨hR,hFz,hGz,hInvF,hInvG⟩ := hRead _ hExt
      have hPbar : P z∈Hbar := by
        rcases eq_or_lt_of_le (show 0≤z.im from hz.2) with he|he
        · exact ((hPR z (hOO₀ hz.1)).2 he.symm).ge
        · exact QuantumZipper.H_subset_Hbar (hPH ⟨hOO₀ hz.1,he⟩)
      have he : P z+y=T (z+x) := by dsimp [P]; ring
      refine ⟨⟨N1_1.pt_mem_cl hz.2,⟨pt (R (z+x)),hR,hFz⟩⟩,
        ⟨N1_1.pt_mem_cl hPbar,⟨pt (R (z+x)),hR,?_⟩⟩,?_⟩
      · change F'.f (pt (R (z+x)))=pt (P z+y)
        rwa [he]
      · change F.inv r (pt (z+x))=F'.inv r (pt (P z+y))
        rw [he,hInvF,hInvG]
    have hTraceNormA (z : ℂ) (hz : pt z∈a.path.trace) : (j:ℝ)<‖z+x‖ := by
      have hh : pt (z+x)∈(physicalProbe k A.w x A.h).trace := by
        rw [hMapA,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
        exact ⟨pt z,hz,rfl⟩
      by_contra! hn
      exact disjoint_left.mp hTestA.2.2.1 hh ⟨z+x,mem_closedBall_zero_iff.mpr hn,rfl⟩
    have hTraceNormB (z : ℂ) (hz : pt z∈b.path.trace) : (j:ℝ)<‖z+y‖ := by
      have hh : pt (z+y)∈(physicalProbe k B.w y B.h).trace := by
        rw [hMapB,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
        exact ⟨pt z,hz,rfl⟩
      by_contra! hn
      exact disjoint_left.mp hTestB.2.2.1 hh ⟨z+y,mem_closedBall_zero_iff.mpr hn,rfl⟩
    have hPhysicalMatch (z w : ℂ) (hz : pt z∈a.path.trace) (hw : pt w∈b.path.trace)
        (he : F₁ (pt z)=F₂ (pt w)) : z∈O ∧ P z=w := by
      have hNz := hTraceNormA z hz
      have hNw := hTraceNormB w hw
      have hn : z+x≠0 := by intro h; simp [h] at hNz
      have hExt : z+x∈exterior δ := by
        refine ⟨hn,?_⟩
        rw [mem_ball_zero_iff,norm_neg,norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hn) hδ]
        exact hj.trans hNz
      have hzH : z∈Hbar := N1_1.mem_closure_half (N4_1.trace_path_subset haGen hz)
      obtain ⟨hR,hFz,hGz,hInvF,hInvG⟩ := hRead _ ⟨hExt,by change 0≤(z+(x:ℂ)).im; simpa using (show 0≤z.im from hzH)⟩
      change F.inv r (pt (z+x))=F'.inv r (pt (w+y)) at he
      rw [hInvF] at he
      have hh := congrArg F'.f he
      have hmem : pt (w+y)∈F'.f '' EndChart.base r := (hB hw).2
      rw [hGz,(inv_spec hmem).2] at hh
      have he' := OnePoint.coe_injective hh
      exact ⟨⟨⟨hExt,hNz⟩,he'.symm ▸ hNw⟩,sub_eq_iff_eq_add.mpr he'⟩
    have hfa : a.path.finish=pole := by rw [finish_eq_endpoint haGen,Stage.endPoint,if_pos haTop']
    have hfb : b.path.finish=pole := by rw [finish_eq_endpoint hbGen,Stage.endPoint,if_pos hbTop']
    have haN : ¬a.path.trace.Subsingleton := by
      intro h
      have hh := h (show a.path.run 0∈a.path.trace from ⟨0,unitInterval.zero_mem,rfl⟩)
        (show a.path.run 1∈a.path.trace from ⟨1,unitInterval.one_mem,rfl⟩)
      exact zero_ne_one (haS' unitInterval.zero_mem unitInterval.one_mem hh)
    have hbN : ¬b.path.trace.Subsingleton := by
      intro h
      have hh := h (show b.path.run 0∈b.path.trace from ⟨0,unitInterval.zero_mem,rfl⟩)
        (show b.path.run 1∈b.path.trace from ⟨1,unitInterval.one_mem,rfl⟩)
      exact zero_ne_one (hbS' unitInterval.zero_mem unitInterval.one_mem hh)
    have hFinish : F₁ pole=F₂ pole := by
      have hz : pt (0:ℂ)∈EndChart.base r :=
        ⟨0,N6_3Nest.cdisk_sub_closure hr ⟨by simp,by simpa using hr.le⟩,rfl⟩
      change F.inv r pole=F'.inv r pole
      calc
        F.inv r pole = pt 0 := by rw [←hF.2.1]; exact inv_left hF.2.2.2.1 hz
        _ = F'.inv r pole := by rw [←hF'.2.1]; exact (inv_left hF'.2.2.2.1 hz).symm
    have hEq := actual_probe_pair_agreement haGen hbGen haW hbW ha0 hb0 haTop' hbTop'
      haSimple hbSimple haS' hbS' (hReady _ hE₁) (hReady _ hE₂)
      hTestA.2.2.2.2.1 hTestB.2.2.2.2.1 hTestA.2.2.2.2.2.2.2 hTestB.2.2.2.2.2.2.2
      hO hO0 hOs (hPd.mono hOO₀) (hPi.mono hOO₀) hP0 hPp (fun z hz=>hPs z (hOO₀ hz))
      (hPH.mono_left (inter_subset_inter_left _ hOO₀)) (fun z hz=>hPR z (hOO₀ hz)) hPOrd'
      (fun z hz=>hPSide z (hOO₀ hz)) (⟨hμ.1.mono hOO₀,fun z hz=>hμ.2 z (hOO₀ hz)⟩)
      (fun z hz=>by change (arg∘deriv T) (z+x)=0; exact (hAnchor (z+x) (by exact_mod_cast hz.1.1)).2)
      hCenteredField hNoMark hCumulative hLocal hE₁ hE₂ hOpen' hReady hTest hCode
      hK₁ hK₂ hA hB hF₁c hF₁i hF₂c hF₂i hPhysical haN hbN hPhysicalMatch hFinish
    rw [centered_comparison_eq haGen hMapA hF.2.2.1 hF.2.2.2.1 hTraceA,
      centered_comparison_eq hbGen hMapB hF'.2.2.1 hF'.2.2.2.1 hTraceB] at hEq
    exact terminal_of_probe_agreement hF hF' haS hbS hTestA hTestB hTraceA hTraceB hEq
  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 in
  exact by
    letI : IsProbabilityMeasure P := hP
    obtain ⟨G,S,E,U,hU,hReady,hFull,hTest,hCode,hBoth⟩ :=
      exists_held_chart_event hk (n4_1 k hk.1).1 ha hb
    filter_upwards [hBoth] with x hx
    obtain ⟨⟨haR,haG,haS,haF⟩,⟨hbR,hbG,hbS,hbF⟩⟩ := hx
    intro s g m hg hm hwa hwb haTop hbTop r F F' hShared
    exact shared_sector_of_held_samples hk haR hbR haG hbG (haS haTop).1 (hbS hbTop).1
      haF hbF haTop hbTop hReady hTest hCode hg hm hwa hwb hShared

end IGBlueprint
