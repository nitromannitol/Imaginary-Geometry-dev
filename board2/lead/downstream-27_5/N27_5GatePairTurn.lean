import IGBlueprint.Lib.N27_5GateBaseSecant
import IGBlueprint.Lib.N27_5LocalMatch
import IGBlueprint.Lib.N27_5OpeningComposition
import IGBlueprint.Lib.N5_3LiftTransport

/-! The common transition's derivative integer is the same integer
for the whole pair lift, including every real directed secant
after the two launches. Compose the actual individual carrying
clock with the reference graph clock using this exact equality. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N27_5GatePairTurn
open N4_2 N5_3LiftBase N27_5OpeningComposition

/-- The divided difference depends only on the actual open
chart. This includes the diagonal derivative. -/
theorem dd_eqOn {U : Set ℂ} (ho : IsOpen U) {f g : ℂ→ℂ}
    (he : EqOn f g U) {z w : ℂ} (hz : z∈U) (hw : w∈U) :
    dd f z w=dd g z w := by
  by_cases h : z=w
  · subst w
    simp only [dd,if_pos rfl]
    exact he.deriv ho hz
  · simp only [dd,if_neg h,he hz,he hw]

/-- The literal integer chosen on the diagonal persists on the
whole pair domain of the preconnected actual opening. -/
theorem composed_pair_lift {U : Set ℂ} (ho : IsOpen U) (hU : IsPreconnected U)
    {F f T : ℂ→ℂ} (hF : DifferentiableOn ℂ F H)
    (hT : DifferentiableOn ℂ T U) (hi : InjOn T U)
    (hMap : MapsTo T U H) (he : EqOn (F∘T) f U)
    {B C D : ℂ→ℂ→ℝ}
    (hBc : ContinuousOn (Function.uncurry B) (U×ˢ U))
    (hCc : ContinuousOn (Function.uncurry C) (H×ˢ H))
    (hDc : ContinuousOn (Function.uncurry D) (U×ˢ U))
    (hB : ∀ z∈U,∀ w∈U,ArgOf (B z w) (dd f z w))
    (hC : ∀ z∈H,∀ w∈H,ArgOf (C z w) (dd F z w))
    (hD : ∀ z∈U,∀ w∈U,ArgOf (D z w) (dd T z w))
    {z₀ : ℂ} (hz₀ : z₀∈U) {j : ℤ}
    (h0 : B z₀ z₀=C (T z₀) (T z₀)+D z₀ z₀+(j:ℝ)*fullTurn) :
    ∀ z∈U,∀ w∈U,B z w=C (T z) (T w)+D z w+(j:ℝ)*fullTurn := by
  let A (p : ℂ×ℂ) := C (T p.1) (T p.2)+D p.1 p.2+(j:ℝ)*fullTurn
  have hPair : ContinuousOn (fun p : ℂ×ℂ=>(T p.1,T p.2)) (U×ˢ U) :=
    (hT.continuousOn.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hT.continuousOn.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hAc : ContinuousOn A (U×ˢ U) :=
    ((hCc.comp hPair (fun p hp=>⟨hMap hp.1,hMap hp.2⟩)).add hDc).add_const _
  have hArg (p : ℂ×ℂ) (hp : p∈U×ˢ U) : ArgOf (A p) (dd f p.1 p.2) := by
    have h := argOf_add_deck (N27_2.arg_mul (hC _ (hMap hp.1) _ (hMap hp.2))
      (hD _ hp.1 _ hp.2)) j
    rw [←N5_3LiftTransport.dd_comp (hT.differentiableAt (ho.mem_nhds hp.2))
      (hF.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hMap hp.2)))
      (fun hn=>hi.ne hp.1 hp.2 hn),dd_eqOn ho he hp.1 hp.2] at h
    exact h
  have h := arg_lifts_eqOn (hU.prod hU) hBc hAc
    (fun p hp=>hB _ hp.1 _ hp.2) hArg (show (z₀,z₀)∈U×ˢ U from ⟨hz₀,hz₀⟩) h0
  exact fun z hz w hw=>h (show (z,w)∈U×ˢ U from ⟨hz,hw⟩)

/-- The two local directed graph reads carry the original
physical weighted secants with exactly the common gate angle.
The derivative integer is absorbed once, in the reference
angle of the same common field. -/
theorem carries_through_gate {C C₀ : GateChart}
    {a b v : Passage} {k s t u θ : ℝ} (j : ℤ)
    (hCarry : C₀.carries k a s b t)
    (hbOffset : b.offset= -θ*chi k)
    (hvOffset : v.offset= -(θ-(j:ℝ)*fullTurn)*chi k)
    (hGate : v.gateArc u)
    {J : Set ℝ} (hJ : J∈𝓝 t) (hJI : J⊆b.I)
    (R : ℝ→ℝ) (hR : R t=u) (hRm : StrictMonoOn R J)
    (hRc : ContinuousOn R J) (hRI : MapsTo R J v.I)
    (hPos : ∀ q∈J,v.pos (R q)∈points C.cap ∧
      C.map (v.pos (R q))=C₀.map (b.pos q))
    (D : ℂ→ℂ→ℝ)
    (hSec : ∀ q∈J,∀ w∈J,q<w→
      b.arg q w+D (b.pos q) (b.pos w)=v.arg (R q) (R w))
    (hTurns : ∀ q∈J,∀ w∈J,q<w→
      C₀.turn (b.pos q) (b.pos w)=C.turn (v.pos (R q)) (v.pos (R w))+
        D (b.pos q) (b.pos w)+(j:ℝ)*fullTurn) :
    C.carries k a s v u := by
  obtain ⟨_,I,hI,hIa,S,hS,hSI,hSm,hSc,hCP,hCA⟩ := hCarry
  have hSJ : S ⁻¹' J∈𝓝 s :=
    (hSc.continuousAt hI).preimage_mem_nhds (hS.symm ▸ hJ)
  let L := I∩S ⁻¹' J
  refine ⟨hGate,L,inter_mem hI hSJ,fun q hq=>hIa hq.1,R∘S,by simp [Function.comp_apply,hS,hR],
    fun q hq=>hRI hq.2,?_ ,?_ ,?_ ,?_⟩
  · intro q hq w hw hlt
    exact hRm hq.2 hw.2 (hSm hq.1 hw.1 hlt)
  · exact hRc.comp (hSc.mono inter_subset_left) inter_subset_right
  · intro q hq
    exact ⟨(hPos _ hq.2).1,(hPos _ hq.2).2.trans (hCP q hq.1).2⟩
  · intro q hq w hw hlt
    have h₀ := hCA q hq.1 w hw.1 hlt
    have h₁ := hSec (S q) hq.2 (S w) hw.2 (hSm hq.1 hw.1 hlt)
    have h₂ := hTurns (S q) hq.2 (S w) hw.2 (hSm hq.1 hw.1 hlt)
    change a.offset+chi k*a.arg q w=
      v.offset+chi k*(v.arg (R (S q)) (R (S w))+C.turn (v.pos (R (S q))) (v.pos (R (S w))))
    rw [h₀,hbOffset,hvOffset,h₂]
    have hh := congrArg (fun z : ℝ=>chi k*z) h₁
    linarith

end IGBlueprint.Lib.N27_5GatePairTurn

#print axioms IGBlueprint.Lib.N27_5GatePairTurn.composed_pair_lift
#print axioms IGBlueprint.Lib.N27_5GatePairTurn.carries_through_gate
