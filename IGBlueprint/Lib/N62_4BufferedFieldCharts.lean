import IGBlueprint.Lib.N62_4BufferedCharts
import IGBlueprint.Lib.N62_4DiskFieldMatch

set_option autoImplicit false
noncomputable section
open Set Topology Filter Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- The disk parametrizations of a mark-free retained compact window
can be chosen with normalized holomorphic logarithms and equal actual
field pullbacks. A grounded real point is available in every smaller
opening neighborhood. -/
theorem exists_buffered_field_charts {k : ℝ} {K U : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hK0 : (0:ℂ)∈K)
    (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hU : IsOpen U) (hKU : K⊆U)
    {G : ℂ→ℂ} (hGd : DifferentiableOn ℂ G U) (hGi : InjOn G U)
    (hG0 : G 0=0) (hGp : 0<deriv G 0) (hGs : ∀ z∈U,G (conj z)=conj (G z))
    (hGH : MapsTo G (U∩H) H)
    {μ : ℂ→ℝ} (hμ : Lift (U∩H) G μ)
    {w₁ w₂ : Word}
    (hm₁ : ∀ y∈w₁.marks,(y:ℂ)∈K → y=0)
    (hm₂ : ∀ y∈w₂.marks,(y:ℂ)∈G '' K → y=0)
    (hGround : ∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
      ∃ p : ℝ,(p:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (p:ℂ)) (𝓝 0))
    {h₁ h₂ : HField}
    (hField : let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V G μ (chi k) h₂) :
    ∃ L₁ L₂ θ₁ θ₂ : ℂ→ℂ, ∃ r : ℝ,0≤r ∧ r<1 ∧ K⊆L₁ '' closedBall 0 r ∧
      MapsTo L₁ (ball 0 1) U ∧ EqOn L₂ (G ∘ L₁) (ball 0 1) ∧
      DifferentiableOn ℂ L₁ (ball 0 1) ∧ DifferentiableOn ℂ L₂ (ball 0 1) ∧
      InjOn L₁ (ball 0 1) ∧ InjOn L₂ (ball 0 1) ∧ L₁ 0=0 ∧ L₂ 0=0 ∧
      (∀ z∈ball (0:ℂ) 1,L₁ (conj z)=conj (L₁ z)) ∧
      (∀ z∈ball (0:ℂ) 1,L₂ (conj z)=conj (L₂ z)) ∧
      MapsTo L₁ (halfDisk 1) H ∧ MapsTo L₂ (halfDisk 1) H ∧
      DifferentiableOn ℂ θ₁ (ball 0 1) ∧ DifferentiableOn ℂ θ₂ (ball 0 1) ∧
      (∀ z∈ball (0:ℂ) 1,exp (θ₁ z)=deriv L₁ z) ∧
      (∀ z∈ball (0:ℂ) 1,exp (θ₂ z)=deriv L₂ z) ∧
      (∀ n : ℕ,(iteratedDeriv n θ₁ 0).im=0) ∧
      (∀ n : ℕ,(iteratedDeriv n θ₂ 0).im=0) ∧
      (∀ s,∀ y∈w₁.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₁ u).re → y=0) ∧
      (∀ s,∀ y∈w₂.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₂ u).re → y=0) ∧
      coordField (hCap 1) L₁ (fun z=>(θ₁ z).im) (chi k) h₁=
        coordField (hCap 1) L₂ (fun z=>(θ₂ z).im) (chi k) h₂ := by
  obtain ⟨L₁,L₂,r,hr0,hr1,hCov,hLm,hComp,hL₁d,hL₂d,hL₁i,hL₂i,hL₁0,hL₂0,hL₁p,hL₂p,
    hL₁s,hL₂s,hClear₁,hClear₂⟩ := exists_buffered_charts hK hKc hK0 hKfull hKs
      hU hKU hGd hGi hG0 hGp hGs hm₁ hm₂
  obtain ⟨θ₁,hθ₁d,hExp₁,hθ₁s,hθ₁r⟩ := exists_normalized_log hL₁d hL₁i hL₁p hL₁s
  obtain ⟨θ₂,hθ₂d,hExp₂,hθ₂s,hθ₂r⟩ := exists_normalized_log hL₂d hL₂i hL₂p hL₂s
  have hL₁H : MapsTo L₁ (halfDisk 1) H := fun z hz=>symmetric_disk_upper hL₁d hL₁i hL₁p hL₁s ⟨hz.2,hz.1⟩
  have hL₂H : MapsTo L₂ (halfDisk 1) H := fun z hz=>symmetric_disk_upper hL₂d hL₂i hL₂p hL₂s ⟨hz.2,hz.1⟩
  have hL₁U : MapsTo L₁ (halfDisk 1) (U∩H) := fun z hz=>⟨hLm hz.2,hL₁H hz⟩
  let V := L₁ '' ball (0:ℂ) 1
  have hVo : IsOpen V := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hL₁d hL₁i
  have hV0 : (0:ℂ)∈V := ⟨0,mem_ball_self one_pos,hL₁0⟩
  obtain ⟨p,hp,hlim⟩ := hGround V hVo hV0
  obtain ⟨q,hq,hqp⟩ := hp
  have hqc : conj q∈ball (0:ℂ) 1 := by rwa [mem_ball_zero_iff,norm_conj,←mem_ball_zero_iff]
  have hreal := hL₁s q hq
  rw [hqp,conj_ofReal] at hreal
  have hqConj : conj q=q := hL₁i hqc hq (hreal.trans hqp.symm)
  have hqreal : q=(q.re:ℂ) := Complex.ext rfl (by simpa using conj_eq_iff_im.mp hqConj)
  have hqB : (q.re:ℂ)∈ball (0:ℂ) 1 := hqreal ▸ hq
  have hqP : L₁ q.re=(p:ℂ) := by rw [←hqreal,hqp]
  have hEq := disk_lift_match hU hGd hμ hL₁d hL₂d hθ₁d hθ₂d hExp₁ hExp₂ hθ₁s hθ₂s
    hComp.symm hL₁U hqB hqP hlim
  let W : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
  have hEqField := disk_field_match (V:=W) (k:=k) (show W≤hWin from inter_subset_right)
    (hGd.mono inter_subset_left) (hGi.mono inter_subset_left) hGH hμ.1
    (hL₁d.mono inter_subset_right) (hL₁i.mono inter_subset_right) hL₁U
    (continuous_im.comp_continuousOn (hθ₁d.continuousOn.mono inter_subset_right))
    (hComp.mono inter_subset_right) hEq hField
  exact ⟨L₁,L₂,θ₁,θ₂,r,hr0,hr1,hCov,hLm,hComp,hL₁d,hL₂d,hL₁i,hL₂i,hL₁0,hL₂0,
    hL₁s,hL₂s,hL₁H,hL₂H,hθ₁d,hθ₂d,hExp₁,hExp₂,hθ₁r,hθ₂r,hClear₁,hClear₂,hEqField⟩

end IGBlueprint.Lib.N62_4
