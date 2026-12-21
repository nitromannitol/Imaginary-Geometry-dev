import IGBlueprint.Lib.N62_4RoomPair
import IGBlueprint.Lib.N62_4SuffixMap
import IGBlueprint.Lib.N62_4LaunchProper

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4

/-- A common launch extending two actual restart pieces gives longer
equal full prefixes in the original comparison coordinate. The start
clocks of the restart are allowed to differ. -/
theorem extend_from_restart_launch {N : Nest} (hN : N.valid) {A B : Launch}
    (hA : A.valid N) (hB : B.valid N)
    {c d c₁ c₂ : Curve} (hc : c.Simple) (hd : d.Simple)
    (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    (hseg : A.segment N c₁=B.segment N c₂)
    {F G : SphereMap} {K L : Set Sph} (hK : IsCompact K) (hL : IsCompact L)
    (hFc : ContinuousOn F K) (hGc : ContinuousOn G L)
    (hcK : c₁.trace⊆K) (hdL : c₂.trace⊆L)
    (hFi : InjOn F c₁.trace) (hGi : InjOn G c₂.trace)
    (hcN : ¬c₁.trace.Subsingleton) (hdN : ¬c₂.trace.Subsingleton)
    (hAm : MapsTo A.embed (closure (onSphere N.outer.inside)) K)
    (hBm : MapsTo B.embed (closure (onSphere N.outer.inside)) L)
    (hcoord : EqOn (F ∘ A.embed) (G ∘ B.embed) (closure (onSphere N.outer.inside)))
    {s₁ s₂ p q : ℝ} (hs₁ : s₁∈Ioo (0:ℝ) 1) (hs₂ : s₂∈Ioo (0:ℝ) 1)
    (hp : p∈Ico s₁ 1) (hq : q∈Ico s₂ 1)
    (hpre : c.part 0 s₁=d.part 0 s₂)
    (hEq₁ : c₁.map F=c.part s₁ 1) (hEq₂ : c₂.map G=d.part s₂ 1)
    {t u : ℝ} (ht : t∈Ico 0 1) (hu : u∈Ico 0 1)
    (hpoint₁ : F (c₁.run t)=c.run p) (hpoint₂ : G (c₂.run u)=d.run q)
    (havoid₁ : ∀ v∈Icc 0 t,c₁.run v∉A.embed '' N.inner.edge.trace)
    (havoid₂ : ∀ v∈Icc 0 u,c₂.run v∉B.embed '' N.inner.edge.trace) :
    ∃ b e,p<b ∧ b≤1 ∧ q<e ∧ e≤1 ∧ c.part 0 b=d.part 0 e := by
  obtain ⟨v,w,htv,hv,huw,hw,hEq⟩ := launch_agreement_extends hN hA hB hc₁ hc₂ ht₁ ht₂ hseg
    ht.2 hu.2 havoid₁ havoid₂ hK hL hFc hGc hAm hBm hcoord
  obtain ⟨b,hpb,hb,hpart₁⟩ := suffix_mapped_cut hc (N4_1.isCompact_trace _)
    (Subset.rfl : c₁.trace⊆c₁.trace) (hFc.mono hcK) hFi hcN ⟨hs₁.1.le,hs₁.2⟩ hp hEq₁ ht.1 htv hv hpoint₁
  obtain ⟨e,hqe,he,hpart₂⟩ := suffix_mapped_cut hd (N4_1.isCompact_trace _)
    (Subset.rfl : c₂.trace⊆c₂.trace) (hGc.mono hdL) hGi hdN ⟨hs₂.1.le,hs₂.2⟩ hq hEq₂ hu.1 huw hw hpoint₂
  refine ⟨b,e,hpb,hb,hqe,he,?_⟩
  rw [←N14_1.join_prefix_tail hc hs₁.1 (hp.1.trans_lt hpb) hb,
    ←N14_1.join_prefix_tail hd hs₂.1 (hq.1.trans_lt hqe) he,hpre,←hpart₁,←hpart₂,hEq]

end IGBlueprint.Lib.N62_4
