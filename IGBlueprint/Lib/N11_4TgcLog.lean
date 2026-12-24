import IGBlueprint.Lib.N11_4TglOrd

/-! # Two cuts which differ near the ends only (node 11.4)

`log_move`: `X` and `X' = R ∪ N'` are closed, `R ⊆ X` contains the wall, `N'` lies in a set `V` such that the half plane without `V` is connected; every common point of `N'` and `R`
is joined with the wall in `X` over `V`. Then two points off `V` which `X` does not separate are not separated by `X'`. Proof: Eilenberg's criterion; near the ends a logarithm
on `X` is, up to a constant, the one on `V` and the wall, which does not see the difference. `comp_move`: the same for components of the half plane. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgk IGBlueprint.Lib.N11_4Tgl

theorem wall_conn : IsPreconnected (halfᶜ : Set Sph) :=
  IGBlueprint.R11w.Rrd.below_conn.subset_closure (fun _ hq h1 => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq (subset_closure h1)) IGBlueprint.R11w.Rrd.compl_below

/-- **The two points stay together.** -/
theorem log_move {X R N' V U : Set Sph} (hX : IsClosed X) (hR : IsClosed R) (hN : IsClosed N') (hV : IsClosed V) (wR : halfᶜ ⊆ R) (RX : R ⊆ X) (NV : N' ⊆ V)
    (cV : IsPreconnected (half \ V)) (link : ∀ z ∈ N' ∩ R, ∃ S : Set Sph, IsPreconnected S ∧ z ∈ S ∧ (S ∩ halfᶜ).Nonempty ∧ S ⊆ X ∧ S ⊆ V ∪ halfᶜ)
    (hU : IsOpen U) (cU : IsPreconnected U) (UX : Disjoint U X) {p q : Sph} (hp : p ∈ U) (hq : q ∈ U) (pV : p ∉ V) (qV : q ∉ V) :
    ∃ C : Set Sph, IsPreconnected C ∧ p ∈ C ∧ q ∈ C ∧ Disjoint C (R ∪ N') := by
  have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hW : IsClosed (halfᶜ : Set Sph) := ho.isClosed_compl
  have inh : ∀ {p : Sph}, p ∈ U → p ∈ half := fun {p} hp => by
    by_contra k; exact disjoint_left.1 UX hp (RX (wR k))
  obtain ⟨P, -, rfl⟩ := inh hp
  obtain ⟨Q, -, rfl⟩ := inh hq
  obtain ⟨l, cl, el⟩ := sep_log hX hU cU UX hp hq
  obtain ⟨m, cm, em⟩ := sep_log (X := V ∪ halfᶜ) (hV.union hW) (ho.sdiff hV) cV
    (disjoint_left.2 fun z hz k => k.elim hz.2 fun k => k hz.1) ⟨inh hp, pV⟩ ⟨inh hq, qV⟩
  have pole_w : pole ∈ (halfᶜ : Set Sph) := N17_2Comp.pole_not_mem_half
  have same : ∀ {S : Set Sph}, IsPreconnected S → S ⊆ X → S ⊆ V ∪ halfᶜ → ∀ {z w : Sph}, z ∈ S → w ∈ S → l z - m z = l w - m w := fun {S} hS s1 s2 {z w} hz hw => by
    refine int_const hS (k := fun z => l z - m z) ((cl.mono s1).sub (cm.mono s2)) (fun x hx => ?_) hz hw
    show Complex.exp (l x - m x) = 1
    rw [Complex.exp_sub, el x (s1 hx), em x (s2 hx), div_self]
    rw [← el x (s1 hx)]; exact Complex.exp_ne_zero _
  set c := l pole - m pole with hc
  have onW : ∀ w ∈ (halfᶜ : Set Sph), l w = m w + c := fun w hw => by
    have := same wall_conn (wR.trans RX) subset_union_right hw pole_w
    rw [← hc] at this; rw [← this]; ring
  have onN : ∀ z ∈ N' ∩ R, l z = m z + c := fun z hz => by
    obtain ⟨S, h1, h2, ⟨w, hw, hw'⟩, h3, h4⟩ := link z hz
    have a1 := same h1 h3 h4 h2 hw
    have a2 := onW w hw'
    have : l z = m z + (l z - m z) := by ring
    rw [this, a1, a2]; ring
  have expc : Complex.exp c = 1 := by
    have h1 := el pole (RX (wR pole_w))
    have h2 := em pole (Or.inr pole_w)
    rw [hc, Complex.exp_sub, h1, h2, div_self]
    rw [← h1]; exact Complex.exp_ne_zero _
  classical
  set k : Sph → ℂ := fun w => if w ∈ R then l w else m w + c with hk
  have k1 : EqOn k l R := fun w hw => ite_eq_left hw
  have k2 : EqOn k (fun w => m w + c) N' := fun w hw => by
    by_cases h : w ∈ R
    · rw [k1 h]; exact onN w ⟨hw, h⟩
    · exact ite_eq_right h
  refine log_sep (hR.union hN) (l := k) ?_ ?_ ?_ ?_
  · rintro (h | h)
    exacts [disjoint_left.1 UX hp (RX h), pV (NV h)]
  · rintro (h | h)
    exacts [disjoint_left.1 UX hq (RX h), qV (NV h)]
  · exact ((cl.mono RX).congr k1).union_of_isClosed (((cm.mono (NV.trans subset_union_left)).add continuousOn_const).congr k2) hR hN
  · rintro w (h | h)
    · rw [k1 h]; exact el w (RX h)
    · rw [k2 h]
      show Complex.exp (m w + c) = _
      rw [Complex.exp_add, em w (Or.inl (NV h)), expc, mul_one]

/-- **Components of the half plane.** -/
theorem comp_move {X R N' V A D : Set Sph} (hX : IsClosed X) (hR : IsClosed R) (hN : IsClosed N') (hV : IsClosed V) (wR : halfᶜ ⊆ R) (RX : R ⊆ X) (NV : N' ⊆ V)
    (cV : IsPreconnected (half \ V)) (link : ∀ z ∈ N' ∩ R, ∃ S : Set Sph, IsPreconnected S ∧ z ∈ S ∧ (S ∩ halfᶜ).Nonempty ∧ S ⊆ X ∧ S ⊆ V ∪ halfᶜ)
    (oA : IsOpen A) (cA : IsPreconnected A) (AX : Disjoint A X) (hD : ∃ z, D = connectedComponentIn (R ∪ N')ᶜ z) {q : Sph} (qA : q ∈ A) (qD : q ∈ D) (qV : q ∉ V) :
    A \ V ⊆ D := by
  rintro p ⟨hp, pV⟩
  obtain ⟨C, c1, c2, c3, c4⟩ := log_move hX hR hN hV wR RX NV cV link oA cA AX hp qA pV qV
  obtain ⟨z, rfl⟩ := hD
  rw [connectedComponentIn_eq qD]
  exact c1.subset_connectedComponentIn c3 (fun w hw => disjoint_left.1 c4 hw) c2

end IGBlueprint.Lib.N11_4Tgc
