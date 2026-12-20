import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N4_1Meas

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N15_4
open IGBlueprint
open QuantumZipper (H Hbar)

/-- A finite simple chart access yields the exact spherical crosscut and an
open receiving tube whose finite closed-half-plane points obey the strict
physical height constraint. -/
theorem crosscut_tube {γ : ℝ→ℂ} (hγ : ContinuousOn γ unitInterval) (hi : InjOn γ unitInterval)
    (h0 : γ 0=0) {p : ℝ} (h1 : γ 1=(p:ℂ)) (hH : MapsTo γ (Ioo 0 1) H)
    {F : ℂ→ℂ} (hF : ContinuousOn F Hbar) {h H₀ : ℝ} (hh : h<H₀)
    (hpre : ∀ s∈unitInterval,(F (γ s)).im ≤ h) :
    ∃ c : Curve,Crosscut half c ∧ c.start=pt 0 ∧ c.finish=realPt p ∧
      ∃ T : Region,IsOpen T ∧ c.trace⊆T ∧ T⊆pt '' (univ : Set ℂ) ∧
        ∀ z∈Hbar,pt z∈T → (F z).im<H₀ := by
  have hγH : MapsTo γ unitInterval Hbar := by
    intro s hs
    rcases hs.1.eq_or_lt with he|hpos
    · rw [←he,h0]; simp [Hbar]
    rcases hs.2.eq_or_lt with he|hlt
    · rw [he,h1]; simp [Hbar]
    · exact le_of_lt (show 0<(γ s).im from hH ⟨hpos,hlt⟩)
  let R : RawCurve := ⟨fun s=>pt (γ s),OnePoint.continuous_coe.comp (continuousOn_iff_continuous_restrict.1 hγ)⟩
  let c := Curve.ofRaw R
  have hRi : Function.Injective R := fun s t he=>Subtype.ext (hi s.property t.property (OnePoint.coe_injective he))
  have hc0 : c.start=pt 0 := by rw [N4_3Rep.start_ofRaw]; exact congrArg pt h0
  have hc1 : c.finish=realPt p := by rw [N4_3Rep.finish_ofRaw]; exact congrArg pt h1
  have hc : Crosscut half c := by
    refine ⟨N4_5B.simple_ofRaw hRi,?_,?_,?_⟩
    · change (Curve.ofRaw R).openTrace⊆half
      rw [N4_5B.openTrace_ofRaw hRi]
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨γ s,hH hs,rfl⟩
    · rw [hc0]; exact N17_2Far.pt_real_mem 0
    · rw [hc1]; exact N17_2Far.pt_real_mem p
  have hFc : Continuous (fun z : Hbar => (F z).im) :=
    continuous_im.comp (continuousOn_iff_continuous_restrict.1 hF)
  have hOpen : IsOpen {z : Hbar | (F z).im<H₀} := isOpen_lt hFc continuous_const
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.1 hOpen
  let T : Region := pt '' O
  refine ⟨c,hc,hc0,hc1,T,OnePoint.isOpenMap_coe O hO,?_,image_mono (subset_univ _),?_⟩
  · change (Curve.ofRaw R).trace⊆T
    rw [N4_1.trace_ofRaw]
    rintro _ ⟨s,rfl⟩
    refine ⟨γ s,?_,rfl⟩
    have he : (⟨γ s,hγH s.property⟩ : Hbar) ∈ {z : Hbar | (F z).im<H₀} := (hpre s s.property).trans_lt hh
    rw [←hEq] at he
    exact he
  · intro z hz hzT
    obtain ⟨w,hw,he⟩ := hzT
    have hzO : z∈O := OnePoint.coe_injective he ▸ hw
    have hmem : (⟨z,hz⟩ : Hbar)∈Subtype.val ⁻¹' O := hzO
    rw [hEq] at hmem
    exact hmem

end IGBlueprint.Lib.N15_4
