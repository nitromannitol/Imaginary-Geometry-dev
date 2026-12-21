import IGBlueprint.Lib.N62_4ProbeFieldShift
import IGBlueprint.Lib.N62_4ExteriorOrder

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H)
open N4_5X

/-- The actual translated exterior comparison preserves the two local
centered sides as well as the upper half-plane. Its continued angle is
the same exterior angle evaluated in the original physical coordinate. -/
theorem centered_exterior_geometry {δ x y : ℝ} {T : ℂ→ℂ} {θ : ℂ→ℝ}
    (hTd : DifferentiableOn ℂ T (exterior δ)) (hTi : InjOn T (exterior δ))
    (hTm : MapsTo T (exterior δ∩H) H)
    (hTr : ∀ z∈exterior δ,z.im=0 → (T z).im=0)
    (hTs : ∀ z∈exterior δ,T (conj z)=conj (T z))
    (hOrd : StrictMonoOn (fun x : ℝ=>(T x).re) (ofReal ⁻¹' exterior δ))
    (hθ : Lift (exterior δ) T θ)
    (hx : (x:ℂ)∈exterior δ) (hxy : T x=(y:ℂ)) :
    let O := (fun z : ℂ=>z+x)⁻¹' exterior δ
    let P := fun z : ℂ=>T (z+x)-y
    IsOpen O ∧ (0:ℂ)∈O ∧
      DifferentiableOn ℂ P O ∧ InjOn P O ∧ MapsTo P (O∩H) H ∧ P 0=0 ∧
      (∀ z∈O,(P z).im=0 ↔ z.im=0) ∧
      (∀ z∈O,P (conj z)=conj (P z)) ∧
      StrictMonoOn (fun z : ℝ=>(P z).re) (ofReal ⁻¹' O) ∧
      (∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray → (P z).re∈s.ray) ∧
      Lift O P (fun z=>θ (z+x)) := by
  let X := fun z : ℂ=>z+x
  let O := X⁻¹' exterior δ
  let P := fun z : ℂ=>T (z+x)-y
  have hXd : Differentiable ℂ X := differentiable_id.add_const _
  have hO := (exterior_open δ).preimage hXd.continuous
  have h0 : (0:ℂ)∈O := by change 0+(x:ℂ)∈exterior δ; simpa using hx
  have hPd : DifferentiableOn ℂ P O := (hTd.comp hXd.differentiableOn (fun _ h=>h)).sub_const _
  have hPi : InjOn P O := fun z hz w hw he=>
    add_right_cancel (hTi hz hw (show T (X z)=T (X w) from by change T (X z) - (y:ℂ) = T (X w) - (y:ℂ) at he; linear_combination he))
  have hPm : MapsTo P (O∩H) H := by
    intro z hz
    have hh : X z∈H := by change 0<(z+(x:ℂ)).im; simpa using (show 0<z.im from hz.2)
    change 0<(T (X z)-(y:ℂ)).im
    simpa using (show 0<(T (X z)).im from hTm ⟨hz.1,hh⟩)
  have hP0 : P 0=0 := by simp [P,hxy]
  have hReal (z : ℂ) (hz : z∈O) (he : z.im=0) : (P z).im=0 := by
    change (T (X z)-(y:ℂ)).im=0
    simp [hTr _ hz (by simp [X,he])]
  have hMono : StrictMonoOn (fun z : ℝ=>(P z).re) (ofReal ⁻¹' O) := by
    intro z hz w hw he
    have hz' : ((z+x:ℝ):ℂ)∈exterior δ := by
      change (z:ℂ)+(x:ℂ)∈exterior δ at hz
      simpa only [ofReal_add] using hz
    have hw' : ((w+x:ℝ):ℂ)∈exterior δ := by
      change (w:ℂ)+(x:ℂ)∈exterior δ at hw
      simpa only [ofReal_add] using hw
    have hh := hOrd hz' hw' (add_lt_add_left he x)
    push_cast at hh
    change (T (z+x)-(y:ℂ)).re < (T (w+x)-(y:ℂ)).re
    simpa using hh
  have hSym : ∀ z∈O,P (conj z)=conj (P z) := by
    intro z hz
    change T (conj z+(x:ℂ))-y=conj (T (z+x)-y)
    rw [show conj z+(x:ℂ)=conj (z+x) by simp,hTs _ hz,map_sub,conj_ofReal]
  have hRealBack (z : ℂ) (hz : z∈O) (he : (P z).im=0) : z.im=0 := by
    have hconj : conj z∈O := by
      change conj z+(x:ℂ)∈exterior δ
      rw [show conj z+(x:ℂ)=conj (z+x) by simp]
      refine ⟨fun h=>hz.1 (by simpa using congrArg conj h),?_⟩
      rw [←map_inv₀,←map_neg,mem_ball_zero_iff,norm_conj]
      exact mem_ball_zero_iff.mp hz.2
    have hh : P (conj z)=P z := (hSym z hz).trans (conj_eq_iff_im.mpr he)
    exact conj_eq_iff_im.mp (hPi hconj hz hh)
  refine ⟨hO,h0,hPd,hPi,hPm,hP0,fun z hz=>⟨hRealBack z hz,hReal z hz⟩,hSym,hMono,?_,?_⟩
  · intro z hz s hs
    cases s
    · have hzneg : z<0 := by simpa [Side.sign,Side.ray] using hs
      have h := hMono hz (show ((0:ℝ):ℂ)∈O by simpa using h0) hzneg
      change 0<(-1:ℝ)*(P z).re
      have hh : (P z).re<0 := by simpa only [ofReal_zero,hP0,zero_re] using h
      linarith
    · have hzpos : 0<z := by simpa [Side.sign,Side.ray] using hs
      have h := hMono (show ((0:ℝ):ℂ)∈O by simpa using h0) hz hzpos
      change 0<(1:ℝ)*(P z).re
      simpa only [ofReal_zero,hP0,zero_re,one_mul] using h
  · refine ⟨hθ.1.comp hXd.continuous.continuousOn (fun _ h=>h),?_⟩
    intro z hz
    have hT := (hTd.differentiableAt ((exterior_open δ).mem_nhds hz)).hasDerivAt
    have hD := ((hT.comp z ((hasDerivAt_id z).add_const (x:ℂ))).sub_const (y:ℂ)).deriv
    rw [show deriv P z=deriv T (X z) by simpa [P,X] using hD]
    exact hθ.2 _ hz

end IGBlueprint.Lib.N62_4
