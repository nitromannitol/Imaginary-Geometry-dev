import IGBlueprint.Lib.N62_4BufferedFieldCharts
import IGBlueprint.Lib.N62_4RoomPair

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw N6_3Nest
open QuantumZipper (H Hbar)

/-- A common grounded window carries one actual common launch whose
inner edge is strictly later than both retained pieces. On the full
closed launch cap its two embeddings are related by the actual window
transition, including their real boundaries. -/
theorem buffered_common_launch {k : ℝ} {K U : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hK0 : (0:ℂ)∈K)
    (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hU : IsOpen U) (hKU : K⊆U)
    {P : ℂ→ℂ} (hPd : DifferentiableOn ℂ P U) (hPi : InjOn P U)
    (hP0 : P 0=0) (hPp : 0<deriv P 0) (hPs : ∀ z∈U,P (conj z)=conj (P z))
    (hPH : MapsTo P (U∩H) H)
    {μ : ℂ→ℝ} (hμ : Lift (U∩H) P μ)
    {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    (hm₁ : ∀ y∈w₁.marks,(y:ℂ)∈K → y=0)
    (hm₂ : ∀ y∈w₂.marks,(y:ℂ)∈P '' K → y=0)
    (hGround : ∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
      ∃ p : ℝ,(p:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (p:ℂ)) (𝓝 0))
    {h₁ h₂ : HField}
    (hField : let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V P μ (chi k) h₂)
    {c₁ c₂ : Curve} (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hW : openingWord w₁=openingWord w₂)
    (hTest₁ : ∀ᵐ X ∂gauss,∀ i,(w₁,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₁,E i (X,h₁))=S i (X,c₁))
    (hTest₂ : ∀ᵐ X ∂gauss,∀ i,(w₂,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₂,E i (X,h₂))=S i (X,c₂))
    (hCode : ∀ i X (L : Launch), L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside), value z∈QuantumZipper.Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {t u : ℝ} (ht : t∈Ico 0 1) (hu : u∈Ico 0 1)
    (hRet₁ : (c₁.part 0 t).trace⊆pt '' K)
    (hRet₂ : (c₂.part 0 u).trace⊆pt '' (P '' K)) :
    ∃ i : DiskRadii,∃ A B : Launch,
      A.valid (diskRadiiNest i) ∧ B.valid (diskRadiiNest i) ∧
      A.segment (diskRadiiNest i) c₁=B.segment (diskRadiiNest i) c₂ ∧
      MapsTo A.embed (closure (onSphere (diskRadiiNest i).outer.inside)) (closure half) ∧
      MapsTo B.embed (closure (onSphere (diskRadiiNest i).outer.inside)) (closure half) ∧
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),
        ∃ v∈U∩Hbar,A.embed z=pt v ∧ B.embed z=pt (P v)) ∧
      (∀ v∈Icc 0 t,c₁.run v∉A.embed '' (diskRadiiNest i).inner.edge.trace) ∧
      (∀ v∈Icc 0 u,c₂.run v∉B.embed '' (diskRadiiNest i).inner.edge.trace) := by
  obtain ⟨L₁,L₂,θ₁,θ₂,r,hr0,hr1,hCov,hLm,hComp,hL₁d,hL₂d,hL₁i,hL₂i,hL₁0,hL₂0,
    hL₁s,hL₂s,hL₁H,hL₂H,hθ₁d,hθ₂d,hExp₁,hExp₂,hθ₁r,hθ₂r,hClear₁,hClear₂,hEqField⟩ :=
    exists_buffered_field_charts hK hKc hK0 hKfull hKs hU hKU hPd hPi hP0 hPp hPs hPH hμ hm₁ hm₂ hGround hField
  have hCov₂ : P '' K⊆L₂ '' closedBall 0 r := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨q,hq,he⟩ := hCov hv
    exact ⟨q,hq,(hComp (closedBall_subset_ball hr1 hq)).trans (congrArg P he)⟩
  obtain ⟨i,X,A,B,hAv,hBv,hSeg,hAE,hBE,hAvoid₁,hAvoid₂,hXGood,hXU⟩ := actual_room_pair
    hw₁ hw₂ hc₁ hc₂ ht₁ ht₂ hW hTest₁ hTest₂ hCode
    hL₁d hL₂d hL₁i hL₂i hL₁0 hL₂0 hL₁s hL₂s hL₁H hL₂H
    hθ₁d hθ₂d hExp₁ hExp₂ hθ₁r hθ₂r hClear₁ hClear₂ hEqField hr0 hr1 ht.2 hu.2
    (hRet₁.trans (image_mono hCov)) (hRet₂.trans (image_mono hCov₂)) ht.1 hu.1
  have hc : (i.1.2.2:ℝ)<1 := by exact_mod_cast i.2.2.2.2
  have hc0 : 0<(i.1.2.2:ℝ) := by
    exact (show 0<(i.1.1:ℝ) by exact_mod_cast i.2.1).trans
      ((show (i.1.1:ℝ)<(i.1.2.1:ℝ) by exact_mod_cast i.2.2.1).trans
        (by exact_mod_cast i.2.2.2.1))
  have hV : MapsTo value (closure (onSphere (diskRadiiNest i).outer.inside)) (ball 0 1∩Hbar) := by
    change MapsTo value (closure (onSphere (hCap (i.1.2.2:ℝ)))) _
    rw [onSphere_hCap,closure_semi hc0]
    rintro _ ⟨q,hq,rfl⟩
    rw [N4_1.value_pt]
    exact ⟨mem_ball_zero_iff.mpr (hq.2.trans_lt hc),hq.1⟩
  have hBar {L : ℂ→ℂ} (hLs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z))
      (hLH : MapsTo L (ball 0 1∩H) H) : MapsTo L (ball 0 1∩Hbar) Hbar := by
    intro z hz
    rcases eq_or_lt_of_le (show 0≤z.im from hz.2) with he|he
    · have h := hLs z hz.1
      rw [conj_eq_iff_im.mpr he.symm] at h
      exact (conj_eq_iff_im.mp h.symm).ge
    · exact QuantumZipper.H_subset_Hbar (hLH ⟨hz.1,he⟩)
  have hRbar : MapsTo (primCode X) (ball 0 1∩Hbar) (ball 0 1∩Hbar) := fun z hz=>
    ⟨hXGood.mapsTo hz.1,hBar (fun z _=>primCode_conj X z) (fun z hz=>chart_code_upper hXU ⟨hz.2,hz.1⟩) hz⟩
  have hL₁bar := hBar hL₁s (fun z hz=>hL₁H ⟨hz.2,hz.1⟩)
  have hL₂bar := hBar hL₂s (fun z hz=>hL₂H ⟨hz.2,hz.1⟩)
  refine ⟨i,A,B,hAv,hBv,hSeg,?_,?_,?_,hAvoid₁,hAvoid₂⟩
  · intro z hz
    rw [hAE hz]
    exact N1_1.pt_mem_cl (hL₁bar (hRbar (hV hz)))
  · intro z hz
    rw [hBE hz]
    exact N1_1.pt_mem_cl (hL₂bar (hRbar (hV hz)))
  · intro z hz
    have h := hRbar (hV hz)
    refine ⟨L₁ (primCode X (value z)),⟨hLm h.1,hL₁bar h⟩,hAE hz,?_⟩
    exact (hBE hz).trans (congrArg pt (hComp h.1))

end IGBlueprint.Lib.N62_4
