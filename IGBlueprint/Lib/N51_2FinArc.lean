import IGBlueprint.Lib.N51_1FinTreBdy

/-!
# Node 51.2: two branches agree up to the first visit of the arc between their targets

`sv_const`: the component of a target does not change along a connected set off the past.
`couple`: if `T` misses a connected set `S` which contains both targets up to the time `t`, then `T.part 0 t` is a
beginning of the other branch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Sv Cell exists_cell)
open IGBlueprint.Lib.N51_1Fin.Tre (Av closed_trace split_prefix trace_past)

local notation "I" => unitInterval

theorem sv_const {C S : Set Sph} (hC : IsClosed C) (hS : IsPreconnected S) (hh : S ⊆ closure half) (hd : Disjoint S C)
    {x y : Sph} (hx : x ∈ S) (hy : y ∈ S) : Sv C x = Sv C y := by
  have h1 : ∀ z ∈ S, Cell C z (Sv C z) := fun z hz => exists_cell hC (hh hz) (disjoint_left.1 hd hz)
  refine hS.induction₂ (fun a b => Sv C a = Sv C b) (fun z hz => ?_) (fun a b c _ _ _ h h' => h.trans h')
    (fun a b _ _ h => h.symm) hx hy
  obtain ⟨N, h2, h3, h4⟩ := (h1 z hz).near
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h2.mem_nhds h3), self_mem_nhdsWithin] with q hq hqS
  refine ((h1 z hz).eq_of hC (hh hqS) (disjoint_left.1 hd hqS) ?_).symm
  rw [mem_closure_iff]
  intro O hO hqO
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (hh hqS) _ (hO.inter h2) ⟨hqO, hq⟩
  exact ⟨p, hp.1, h4 ⟨hp.2, hp'⟩⟩

theorem av_of_conn {B : Curve} {S : Set Sph} (hS : IsPreconnected S) (hh : S ⊆ closure half) (hd : Disjoint S B.trace)
    {x y : Sph} (hx : x ∈ S) (hy : y ∈ S) : Av x y B := by
  have hC := closed_trace B
  have h1 := exists_cell hC (hh hx) (disjoint_left.1 hd hx)
  have h2 := exists_cell hC (hh hy) (disjoint_left.1 hd hy)
  refine ⟨disjoint_left.1 hd hx, disjoint_left.1 hd hy, Sv B.trace x, ?_, h1.mem_closure, ?_⟩
  · obtain ⟨z, hz, e⟩ := h1.comp
    exact ⟨z, h1.sub hz, e⟩
  · rw [sv_const hC hS hh hd hx hy]
    exact h2.mem_closure

/-- **Two branches with the same split agree before the visit of a connected set which contains both targets.** -/
theorem couple {T T' : Curve} {x y : Sph} (h : T'.toSplit half x y = T.toSplit half x y) {S : Set Sph}
    (hS : IsPreconnected S) (hh : S ⊆ closure half) (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht : t ∈ I)
    (hd : ∀ s ∈ Icc 0 t, T.run s ∉ S) : (T.part 0 t).Prefix T' := by
  refine split_prefix h ⟨t, ht, rfl⟩ (av_of_conn hS hh ?_ hx hy)
  rw [trace_past T ht, disjoint_right]
  rintro _ ⟨s, hs, rfl⟩
  exact hd s hs

end IGBlueprint.Lib.N51_2Fin
