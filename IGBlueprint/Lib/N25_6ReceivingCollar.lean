import IGBlueprint.Lib.N25_6ReceivingArg
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N7_1Curve

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper
local notation "QH" => QuantumZipper.H

/-- The repaired receiving condition yields a reflected conformal
germ after exchanging the pole to zero. No boundary injectivity of
the original full chart is used. -/
theorem receiving_reflection {F : SphereMap} {A : Region} {p : Sph} {x : ℝ}
    (hF : ChordChart F A p (realPt x)) (hA : A⊆half)
    (hreal : ∀ᶠ u in 𝓝 (0:ℝ),∃ v : ℝ,F (exchange (realPt u))=realPt v) :
    ∃ R>0,∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G (ball 0 R) ∧
      EqOn G (localCoord (F ∘ exchange)) (Hbar∩ball 0 R) ∧ G 0=(x:ℂ) ∧
      0<(deriv G 0).re ∧ (deriv G 0).im=0 ∧
      (∀ z∈QH∩ball 0 R,deriv G z=deriv (localCoord F) (-z⁻¹)/(z^2))∧
      (∀ z∈ball 0 R,z.im=0→(G z).im=0) := by
  obtain ⟨R,hR,hRreal⟩ := Metric.eventually_nhds_iff.1 hreal
  let ψ := localCoord (F ∘ exchange)
  let U := QH∩ball (0:ℂ) R
  let K := Hbar∩ball (0:ℂ) R
  have hζ (z : ℂ) (hz : z∈U) : exchange (pt z)∈half :=
    N17_2Raw.mapsTo_exchange_half (N1_1.pt_mem_half_iff.2 hz.1)
  have hz0 (z : ℂ) (hz : z∈U) : z≠0 := by
    intro he
    have hh : 0<z.im := hz.1
    simpa [he] using hh
  have hφ (z : ℂ) (hz : z∈U) : F (exchange (pt z))∈half :=
    hA (hF.1.1.2.2.1.mapsTo (hζ z hz))
  have hfin (z : ℂ) (hz : z∈K) : F (exchange (pt z))≠pole := by
    rcases (show 0≤z.im from hz.1).eq_or_lt with he|hi
    · have hzr : z=(z.re:ℂ) := Complex.ext rfl (by simp [he.symm])
      obtain ⟨v,hv⟩ := hRreal (y:=z.re) (by
        rw [dist_zero_right,Real.norm_eq_abs]
        have hn := hz.2
        rw [hzr,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hn
        exact hn)
      rw [hzr,show pt (z.re:ℂ)=realPt z.re from rfl,hv]
      exact OnePoint.coe_ne_infty _
    · exact fun h=>N17_2Comp.pole_not_mem_half (h ▸ hφ z ⟨hi,hz.2⟩)
  have hψc : ContinuousOn ψ K := by
    have hmaps : MapsTo (exchange ∘ pt) K (closure half) :=
      fun z hz=>N17_2Raw.mapsTo_exchange (N1_1.pt_mem_cl hz.1)
    have hc := hF.1.2.comp (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).continuousOn hmaps
    exact fun z hz=>ContinuousAt.comp_continuousWithinAt (g:=value) (f:=fun w=>F (exchange (pt w))) (x:=z)
      (N4_5.continuousAt_value (hfin z hz)) (hc z hz)
  have hExpr : EqOn ψ (fun z=>localCoord F (-z⁻¹)) U := by
    intro z hz
    unfold ψ localCoord
    simp only [Function.comp_apply]
    rw [N17_2Raw.exchange_pt (hz0 z hz)]
    simp
  have hder (z : ℂ) (hz : z∈U) :
      HasDerivAt (fun z=>localCoord F (-z⁻¹))
        (deriv (localCoord F) (-z⁻¹)/(z^2)) z := by
    have hE : exchange (pt z)=pt (-z⁻¹) := by
      rw [N17_2Raw.exchange_pt (hz0 z hz)]
      simp
    have hh : pt (-z⁻¹)∈half := by simpa using hE ▸ hζ z hz
    have hFd : DifferentiableAt ℂ (localCoord F) (-z⁻¹) :=
      hF.1.1.2.2.2.2 _ hh (by
        have he := hφ z hz
        rw [hE] at he
        exact fun h=>N17_2Comp.pole_not_mem_half (h ▸ he))
    have hd := hFd.hasDerivAt.comp z ((hasDerivAt_inv (hz0 z hz)).neg)
    exact hd.congr_deriv (by simp [div_eq_mul_inv])
  have hψd : DifferentiableOn ℂ ψ U :=
    DifferentiableOn.congr (fun z hz=>(hder z hz).differentiableAt.differentiableWithinAt) hExpr
  have hψm : MapsTo ψ U QH := by
    intro z hz
    obtain ⟨v,hv,he⟩ := hφ z hz
    change value (F (exchange (pt z)))∈QH
    rw [←he,N4_1.value_pt]
    exact hv
  have hψi : InjOn ψ U := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply N7_1C.exchange_injective
    apply hF.1.1.2.2.1.injOn (hζ z hz) (hζ w hw)
    exact ((N4_5.pt_value' (hfin z ⟨(show 0<z.im from hz.1).le,hz.2⟩)).symm.trans (congrArg pt he)).trans
      (N4_5.pt_value' (hfin w ⟨(show 0<w.im from hw.1).le,hw.2⟩))
  have hψreal : ∀ z∈ball (0:ℂ) R,z.im=0→(ψ z).im=0 := by
    intro z hz hi
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hi])
    obtain ⟨v,hv⟩ := hRreal (y:=z.re) (by
      rw [dist_zero_right,Real.norm_eq_abs]
      rw [he,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hz
      exact hz)
    rw [he]
    change (value (F (exchange (realPt z.re)))).im=0
    rw [hv]
    change (value (pt (v:ℂ))).im=0
    rw [N4_1.value_pt]
    simp
  obtain ⟨G,hG,hGi,hGe⟩ := N4_5U.exists_univalent_reflection hψd hψi hψm hψc hψreal
  have hG0 : G 0=(x:ℂ) := by
    rw [hGe ⟨by simp [Hbar],mem_ball_self hR⟩]
    change value (F (exchange (pt 0)))=_
    rw [N17_2Ends.exchange_pt_zero,hF.2.2]
    rfl
  have hGreal : ∀ z∈ball (0:ℂ) R,z.im=0→(G z).im=0 := fun z hz h=>
    (hGe ⟨h.ge,hz⟩) ▸ hψreal z hz h
  have hGm : MapsTo G (ball 0 R∩QH) QH := fun z hz=>
    (hGe ⟨(show 0<z.im from hz.2).le,hz.1⟩) ▸ hψm ⟨hz.2,hz.1⟩
  obtain ⟨d,hd,hde⟩ := N4_6PositiveReal.reflected_deriv_positive (x:=0) (by simpa using hR)
    (by simpa using hG) (by simpa using hGreal) (by simpa using hGm)
    (by simpa using hGi.mono (show ball 0 R∩QH⊆ball 0 R from inter_subset_left))
  have hde' : deriv G (0:ℂ)=(d:ℂ) := by simpa using hde
  refine ⟨R,hR,G,hG,hGe,hG0,by simpa [hde'] using hd,by simp [hde'],?_,hGreal⟩
  intro z hz
  have hEq : G=ᶠ[𝓝 z](fun z=>localCoord F (-z⁻¹)) := by
    filter_upwards [(QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hz] with w hw
    exact (hGe ⟨(show 0<w.im from hw.1).le,hw.2⟩).trans (hExpr hw)
  exact ((hder z hz).congr_of_eventuallyEq hEq).deriv

/-- Every repaired chart, including an anticipatively chosen one,
has the exact full-turn difference of the two horizontal end limits. -/
theorem receiving_horizontal_limits {F : SphereMap} {A : Region} {p : Sph}
    {x : ℝ} {α : ℂ→ℝ}
    (hF : ChordChart F A p (realPt x)) (hA : A⊆half)
    (hreal : ∀ᶠ u in 𝓝 (0:ℝ),∃ v : ℝ,F (exchange (realPt u))=realPt v)
    (hα : Lift QH (localCoord F) α) :
    ∃ a : ℝ,Tendsto (fun t : ℝ=>α (t+Complex.I)) atTop (𝓝 a) ∧
      Tendsto (fun t : ℝ=>α (t+Complex.I)) atBot (𝓝 (a-fullTurn)) := by
  obtain ⟨R,hR,G,hG,-,-,hd,hdim,hchain,_⟩ := receiving_reflection hF hA hreal
  obtain ⟨a,-,ha⟩ := receiving_arg_inverted hR hα hG hd hdim hchain
  obtain ⟨ht,hb,hat,hab⟩ := inverted_horizontal R hR
  exact receiving_arg_horizontal hR ha ht hb hat hab

end IGBlueprint.Lib.N25_6
