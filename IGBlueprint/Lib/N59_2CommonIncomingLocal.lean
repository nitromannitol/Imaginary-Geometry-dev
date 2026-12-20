import IGBlueprint.Lib.N59_2ExposedSlit
import IGBlueprint.Lib.N59_2MatchedSuffix

set_option autoImplicit false
noncomputable section
open Set Topology Filter Function
namespace IGBlueprint.Lib.N59_2

/-- Two matching terminal suffixes give exact local agreement of their
complete old traces, since their compact earlier prefixes avoid the
common tip and the transition is locally injective. -/
theorem local_trace_agreement_of_suffix {A B : Curve} {P : SphereMap}
    (ha : A.exposedTip) (hb : B.exposedTip) (hPtip : P A.finish=B.finish)
    {a b : ℝ} (haI : a∈Ico (0:ℝ) 1) (hbI : b∈Ico (0:ℝ) 1)
    (he : P '' (A.run '' Icc a 1)=B.run '' Icc b 1)
    {U : Set Sph} (hU : IsOpen U) (hpU : A.finish∈U)
    (hPc : ContinuousOn P U) (hPi : InjOn P U)
    (hAU : A.run '' Icc a 1⊆U) :
    ∃ N : Set Sph,IsOpen N ∧ A.finish∈N ∧ N⊆U ∧
      ∀ p∈N,p∈A.trace ↔ P p∈B.trace := by
  let C := A.run '' Icc 0 a
  let D := B.run '' Icc 0 b
  have hC : IsClosed C := (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
  have hD : IsClosed D := (isCompact_Icc.image (N17_2Window.continuous_run B)).isClosed
  have htip (X : Curve) (hX : X.exposedTip) {s : ℝ} (hs : s∈Ico (0:ℝ) 1) : X.finish∉X.run '' Icc 0 s := by
    rintro ⟨t,ht,he⟩
    have hmem : t∈X.times X.finish := ⟨⟨ht.1,ht.2.trans hs.2.le⟩,he⟩
    rw [hX.2.2.1] at hmem
    have ht1 : t=1 := hmem
    linarith [ht.2,hs.2]
  have htipC : A.finish∉C := htip A ha haI
  have htipD : B.finish∉D := htip B hb hbI
  let N := (U∩P ⁻¹' Dᶜ)∩Cᶜ
  have hN : IsOpen N := (hPc.isOpen_inter_preimage hU hD.isOpen_compl).inter hC.isOpen_compl
  have hpN : A.finish∈N := ⟨⟨hpU,show P A.finish∉D from hPtip.symm ▸ htipD⟩,htipC⟩
  refine ⟨N,hN,hpN,fun p hp => hp.1.1,?_⟩
  intro p hp
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hta : a<t := by
      by_contra! h
      exact hp.2 ⟨t,⟨ht.1,h⟩,rfl⟩
    have hh : P (A.run t)∈P '' (A.run '' Icc a 1) := ⟨_,⟨t,⟨hta.le,ht.2⟩,rfl⟩,rfl⟩
    rw [he] at hh
    obtain ⟨v,hv,hve⟩ := hh
    exact ⟨v,⟨hbI.1.trans hv.1,hv.2⟩,hve⟩
  · rintro ⟨v,hv,hve⟩
    have hbv : b<v := by
      by_contra! h
      exact hp.1.2 ⟨v,⟨hv.1,h⟩,hve⟩
    have hh : P p∈B.run '' Icc b 1 := ⟨v,⟨hbv.le,hv.2⟩,hve⟩
    rw [←he] at hh
    obtain ⟨q,hq,hqp⟩ := hh
    have heq : q=p := hPi (hAU hq) hp.1.1 hqp
    obtain ⟨t,ht,hqt⟩ := hq
    exact ⟨t,⟨haI.1.trans ht.1,ht.2⟩,hqt.trans heq⟩

end IGBlueprint.Lib.N59_2
