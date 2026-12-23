import IGBlueprint.Lib.N49_5FinCutB
import IGBlueprint.Lib.N49_5FinSiz
import IGBlueprint.Lib.N57_2FinGlw
import IGBlueprint.Lib.N57_2FinHol
import IGBlueprint.Lib.N57_2FinUnq

/-!
# Node 49.5: complements of bands

`out_conn`: the part of a band behind a contact has a connected complement. `mv_hole`: `mv` keeps this.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (band_closed comp_adh jan_all south_out lower_conn open_half disk_conn disk_open of_rim rim_of prec_trans)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {c w : Sph} {u v : ℂ} {μ : ℝ}

theorem lower_open : IsOpen (closure half)ᶜ := isClosed_closure.isOpen_compl

/-- The rim of the part behind a contact. -/
theorem out_rim (h : Two Z) (hc : c ∈ Z.contacts) (h1 : ∀ s, c ≠ (Z s).finish) : w ∈ (Zo Z c).rim ↔ ∃ s, (Z s).precedes c w := by
  have h2 : ∀ s, (Zo Z c s).trace = {p | (Z s).precedes c p} := fun s => (h.tail hc h1 s).2.2.2.1
  constructor
  · intro hw
    obtain ⟨s, hs⟩ := of_rim hw
    rw [h2 s] at hs; exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩; exact rim_of (s := s) (by rw [h2 s]; exact hs)

/-- **The part behind a contact has a connected complement.** -/
theorem out_conn (h : Z.ordered X) (hc : c ∈ Z.contacts) (h0 : c ≠ X.finish) (h1 : c ≠ X.start) : IsPreconnected (Zo Z c).closedᶜ := by
  have hP := pre_of_ordered h
  have hT := two_of hP
  have hf : ∀ s, c ≠ (Z s).finish := fun s => by rw [(h.1 s).2.2]; exact h1
  have hdj := (N57_2Fin.cut h hc (S := ∅) isPreconnected_empty (empty_subset _)).1
  have hsp := N57_2Fin.cover_split h hc
  set N := N57_2Fin.Near Z c with hN
  have hfar : (Zo Z c).closed = insert c (N57_2Fin.Far Z c) := by
    ext w
    constructor
    · rintro (hw | hw)
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
        have := (hT.disk_out hc hf).1 hC
        exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨C, ⟨this.1, this.2 .left⟩, hwC⟩))
      · by_cases hwc : w = c
        · exact Or.inl hwc
        · exact Or.inr (Or.inr ⟨(out_rim hT hc hf).1 hw, hwc⟩)
    · rintro (rfl | hw | hw)
      · exact Or.inr ((out_rim hT hc hf).2 ⟨.left, hc.1, hc.1, le_rfl⟩)
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
        exact Or.inl (mem_iUnion₂.2 ⟨C, (hT.disk_out hc hf).2 ⟨hC.1, fun s => N57_2Fin.prec_side h hc hC.1.2.1 hC.2⟩, hwC⟩)
      · exact Or.inr ((out_rim hT hc hf).2 hw.1)
  have hst : X.finish ∈ Z.rim := Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, (h.1 .left).2.1⟩
  have hsm : ∀ s, ∀ w ∈ (Z s).trace, (Z s).precedes X.finish w := fun s w hw => (N57_2Fin.start_last h hw).2
  have hsN : X.finish ∈ N := Or.inr ⟨⟨.left, hsm _ _ hc.1⟩, fun e => h0 e.symm⟩
  have hcn : c ∉ N := by
    rintro (hw | hw)
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
      exact disjoint_left.1 (N57_2Fin.disk_rim h hC.1) hwC (Or.inl hc.1)
    · exact hw.2 rfl
  -- the near part is connected
  have near : IsPreconnected N := by
    have hwalk : ∀ s, ∀ w, (Z s).precedes w c → w ≠ c → {p | (Z s).precedes p w} ⊆ N ∧ IsPreconnected {p | (Z s).precedes p w} ∧
        X.finish ∈ {p | (Z s).precedes p w} ∧ w ∈ {p | (Z s).precedes p w} := fun s w hw hne =>
      ⟨fun p hp => Or.inr ⟨⟨s, prec_trans hp hw⟩, fun e => hne (prec_eq hw (by rw [mem_singleton_iff.1 e] at hp; exact hp))⟩,
        (N57_2Fin.tail_conn (h.1 s).1 hw.1).1, hsm s w hw.1, ⟨hw.1, hw.1, le_rfl⟩⟩
    refine isPreconnected_of_forall X.finish fun w hw => ?_
    rcases hw with hw | hw
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
      have hl : (Z .left).precedes C.leave c := prec_trans (hC.1.2.2.1 .left) hC.2
      have hle := N57_2Fin.enter_front hC.1
      have hlne : C.leave ≠ c := fun e => by
        have h3 := prec_eq (hC.1.2.2.1 .left) (by rw [e]; exact hC.2)
        exact disk_ne hC.1 h3
      obtain ⟨a1, a2, a3, a4⟩ := hwalk .left _ hl hlne
      have h2 : IsPreconnected (insert C.leave C.U) :=
        (disk_conn hC.1).isPreconnected.subset_closure (subset_insert _ _) (insert_subset (frontier_subset_closure hle.2) subset_closure)
      refine ⟨{p | (Z .left).precedes p C.leave} ∪ insert C.leave C.U, union_subset a1 (insert_subset (a1 a4) fun p hp =>
        Or.inl (mem_iUnion₂.2 ⟨C, hC, hp⟩)), Or.inl a3, Or.inr (Or.inr hwC), IsPreconnected.union C.leave a4 (Or.inl rfl) a2 h2⟩
    · obtain ⟨⟨s, hs⟩, hne⟩ := hw
      obtain ⟨a1, a2, a3, a4⟩ := hwalk s w hs hne
      exact ⟨_, a1, a3, a4, a2⟩
  have hco : IsConnected Z.closedᶜ := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hsc : X.finish ∈ closure Z.closedᶜ := by
    have : X.finish ∈ frontier Z.closed := by rw [N57_2Fin.rim_eq h]; exact hst
    rw [← frontier_compl] at this; exact frontier_subset_closure this
  have h3 : IsPreconnected (insert X.finish Z.closedᶜ) :=
    hco.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hsc subset_closure)
  have h4 := IsPreconnected.union X.finish (Or.inl rfl) hsN h3 near
  convert h4 using 1
  ext w
  rw [mem_compl_iff, hfar]
  constructor
  · intro hw
    by_cases hZ : w ∈ Z.closed
    · exact Or.inr ((hsp ⟨hZ, fun e => hw (Or.inl e)⟩).resolve_right fun h => hw (Or.inr h))
    · exact Or.inl (Or.inr hZ)
  · intro hw hw'
    have h5 : w ∈ N ∨ w ∉ Z.closed := by
      rcases hw with (rfl | hw) | hw; exacts [Or.inl hsN, Or.inr hw, Or.inl hw]
    rcases h5 with h5 | h5
    · rcases hw' with rfl | hw'
      · exact hcn h5
      · exact disjoint_left.1 hdj h5 hw'
    · refine h5 ?_
      rcases hw' with rfl | hw' | hw'
      · exact walk_closed .left hc.1
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw'
        exact Or.inl (mem_iUnion₂.2 ⟨C, hC.1, hwC⟩)
      · exact Or.inr (N57_2Fin.T_rim.2 hw'.1)

theorem Near.mono {η η' : ℝ} (h : Near u v η) (hu : u ∈ H) (hle : η ≤ η') (h1 : η' ≤ 1) : Near u v η' :=
  ⟨h.1.trans_le hle, h1, h.2.2.trans (by
    have := dual_im hu
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle this.le) (by norm_num))⟩

/-- **`mv` makes no holes.** -/
theorem mv_hole (hu : u ∈ H) (hv : v ∈ H) {K : Set Sph} (hK : IsClosed K) (hm : 0 < μ) (h1 : μ ≤ 1) (hs : K ⊆ Reg μ)
    (hN : Near u v (μ / 8)) (hN' : Near v u (μ / 8)) (hc : IsPreconnected Kᶜ) : IsPreconnected (mv v u '' K)ᶜ := by
  have e2 : μ / 8 ≤ μ / 2 := by linarith
  have n1 := hN'.mono hv (show μ / 8 ≤ μ by linarith) h1
  have n2 := hN.mono hu e2 (by linarith)
  have hKc : IsClosed (mv v u '' K) := (hK.isCompact.image_of_continuousOn ((mv_cont hv n1).mono hs)).isClosed
  have hKr : mv v u '' K ⊆ Reg (μ / 2) := by rintro _ ⟨x, hx, rfl⟩; exact mv_reg hv hu n1 (hs hx)
  have hL : (closure half)ᶜ ⊆ (mv v u '' K)ᶜ := compl_subset_compl.2 fun x hx => (hKr hx).1
  refine isPreconnected_of_forall (north (-1)) fun p hp => ?_
  set W := connectedComponentIn (mv v u '' K)ᶜ p with hW
  have hpW : p ∈ W := mem_connectedComponentIn hp
  by_cases hq : north (-1) ∈ W
  · exact ⟨W, connectedComponentIn_subset _ _, hq, hpW, isPreconnected_connectedComponentIn⟩
  exfalso
  have hWo : IsOpen W := hKc.isOpen_compl.connectedComponentIn
  have hWh : W ⊆ half := by
    refine open_half hWo fun x hx => ?_
    by_contra hn
    refine hq ?_
    rw [hW, connectedComponentIn_eq hx]
    exact lower_conn.subset_connectedComponentIn hn hL south_out
  have hfr : ∀ x ∈ closure W, x ∉ W → x ∈ mv v u '' K := fun x hx hn => by
    by_contra h2
    exact hn (comp_adh hx h2 hp)
  have hWr : closure W ⊆ Reg (μ / 2) := fun x hx => (reg_iff (half_pos hm)).2 ⟨closure_mono hWh hx,
    dom_ge hWo hWh (half_pos hm) (by linarith) (fun y hy => ((reg_iff (half_pos hm)).1 (hKr (hfr y (frontier_subset_closure hy)
      (by rw [hWo.frontier_eq] at hy; exact hy.2)))).2) x hx⟩
  have hinv : ∀ x ∈ closure W, mv v u (mv u v x) = x := fun x hx => mv_inv hu hv n2 (hWr hx)
  -- the image is open
  have hO : IsOpen (mv u v '' W) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hWr (subset_closure hx)
    have h2 := mv_reg hu hv n2 hx'
    have h3 : mv u v x ∈ Reg (μ / 8) := reg_mono (by linarith) h2
    have h4 := mv_at h3.2.1 (slit_at hv hN' h3).1
    have h5 : mv u v x ∈ half := (mv_half hu hv n2 hx').2 (hWh hx)
    have h6 : ∀ᶠ y in 𝓝 (mv u v x), μ / 8 ≤ ‖N59_2Fin.ex y‖ :=
      ((N59_2Fin.continuousAt_ex h3.2.1).norm.eventually (lt_mem_nhds (show μ / 8 < _ by have := h2.2.2; linarith))).mono fun _ h => h.le
    filter_upwards [h6, N17_2Far.isOpen_half.mem_nhds h5, isOpen_ne.mem_nhds h3.2.1,
      h4.preimage_mem_nhds (hWo.mem_nhds (show mv v u (mv u v x) ∈ W by rw [hinv x (subset_closure hx)]; exact hx))] with y y1 y2 y3 y4
    exact ⟨_, y4, mv_inv hv hu hN' ⟨subset_closure y2, y3, y1⟩⟩
  have hoff : ∀ x ∈ closure W, mv u v x ∈ K → x ∉ W := fun x hx h2 h3 =>
    connectedComponentIn_subset _ _ h3 ⟨_, h2, hinv x hx⟩
  have h7 := hc.subset_of_closure_inter_subset hO ⟨mv u v p, fun h => hoff p (subset_closure hpW) h hpW, mem_image_of_mem _ hpW⟩ fun y hy => by
    have h8 : closure (mv u v '' W) ⊆ mv u v '' closure W := closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn ((mv_cont hu n2).mono hWr)).isClosed
    obtain ⟨x, hx, rfl⟩ := h8 hy.1
    by_cases hxW : x ∈ W
    · exact mem_image_of_mem _ hxW
    · obtain ⟨k, hk, e⟩ := hfr x hx hxW
      refine absurd ?_ hy.2
      rw [← e, mv_inv hv hu n1 (hs hk)]; exact hk
  have h9 : north (-1) ∈ mv u v '' W := h7 fun h => south_out (hs h).1
  obtain ⟨x, hx, e⟩ := h9
  exact south_out (e ▸ mv_mem hu hv n2 (hWr (subset_closure hx)))

end IGBlueprint.Lib.N49_5Fin
