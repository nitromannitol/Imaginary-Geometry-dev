import IGBlueprint.Lib.N64_8FinPrs

/-!
# Node 64.8: the lift of the later path

`ki`: the radial time of a time of the lift. `tl`: the later radial path in the chart of the region of the target. `lift_ex`: the later path lifts
continuously through the pair of the two charts, because it does at the times of a dense set and the pair is injective on a compact set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_3Fin (toH toD pt_toD toH_toD toD_toH norm_toD continuous_toH continuousOn_toD toH_mem_half toD_mem_D)
open IGBlueprint.Lib.N57_2Fin (Kap)

local notation "I" => unitInterval

/-! ### The inverse clock -/

/-- The radial time. -/
def ki (κ : ℝ≥0 → ℝ) (τ : ℝ) : ℝ≥0 := Classical.epsilon fun v => κ v = τ

section Clock
variable {r : Radial} {κ : ℝ≥0 → ℝ} (k : Kap r κ)
include k

theorem ki_eq (v : ℝ≥0) : ki κ (κ v) = v := k.mono.injective (Classical.epsilon_spec (p := fun w => κ w = κ v) ⟨v, rfl⟩)
theorem k_ki {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) : κ (ki κ τ) = τ := Classical.epsilon_spec (k.surj τ hτ)

theorem ki_lt {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) {v : ℝ≥0} : ki κ τ < v ↔ τ < κ v := by
  rw [← k.mono.lt_iff_lt, k_ki k hτ]
theorem lt_ki {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) {v : ℝ≥0} : v < ki κ τ ↔ κ v < τ := by
  rw [← k.mono.lt_iff_lt, k_ki k hτ]

theorem ki_cont : ContinuousOn (ki κ) (Ico (0:ℝ) 1) := by
  intro τ hτ
  refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ((lt_ki k hτ).1 hv)), self_mem_nhdsWithin] with t h1 h2 using (lt_ki k h2).2 h1
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ((ki_lt k hτ).1 hv)), self_mem_nhdsWithin] with t h1 h2 using (ki_lt k h2).2 h1

theorem ki_lim : Tendsto (ki κ) (𝓝[Ico (0:ℝ) 1] 1) atTop := by
  refine Filter.tendsto_atTop.2 fun v => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (k.lt v)), self_mem_nhdsWithin] with t h1 h2 using ((lt_ki k h2).2 h1).le

end Clock

/-! ### The tail in the chart of the target -/

/-- The later radial path in the chart of the time `s`. -/
def tl (r : Radial) (κ : ℝ≥0 → ℝ) (s : ℝ≥0) (τ : ℝ) : ℂ := if τ < 1 then (r.rest s).tip (ki κ τ - s) else 0

section Tail
variable {r : Radial} {κ : ℝ≥0 → ℝ} (hw : Whole r) (hA : AllGen r.W) (k : Kap r κ) (s : ℝ≥0)
include hw hA k

theorem tl_cont : ContinuousOn (tl r κ s) (Icc 0 1) := by
  have hr := N61_2Fin.whole_rest hw hA s
  have h1 : ContinuousOn (fun τ => (r.rest s).tip (ki κ τ - s)) (Ico 0 1) :=
    (hr.tip_cont.comp (by fun_prop : Continuous fun v : ℝ≥0 => v - s)).comp_continuousOn (ki_cont k)
  intro τ hτ
  rcases hτ.2.lt_or_eq with h2 | h2
  · have h3 : ContinuousWithinAt (tl r κ s) (Ico 0 1) τ :=
      (h1 τ ⟨hτ.1, h2⟩).congr (fun t ht => ite_eq_left ht.2) (ite_eq_left h2)
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h2), self_mem_nhdsWithin] with t h4 h5 using ⟨h5.1, h4⟩
  · subst h2
    show Tendsto (tl r κ s) (𝓝[Icc 0 1] 1) (𝓝 (tl r κ s 1))
    rw [show tl r κ s 1 = 0 from ite_eq_right (lt_irrefl _)]
    have h3 : Tendsto (fun τ => (r.rest s).tip (ki κ τ - s)) (𝓝[Ico (0:ℝ) 1] 1) (𝓝 0) := by
      have h5 : Tendsto (fun v : ℝ≥0 => v - s) atTop atTop := Filter.tendsto_atTop.2 fun v => by
        filter_upwards [eventually_ge_atTop (v + s)] with t ht using le_tsub_of_add_le_right ht
      exact hr.lim.comp (h5.comp (ki_lim k))
    intro N hN
    have h4 := h3 hN
    rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h4 ⊢
    obtain ⟨O, hO, h4⟩ := h4
    refine ⟨O, hO, fun t ht => ?_⟩
    show tl r κ s t ∈ N
    unfold tl
    split_ifs with h5
    · exact h4 ⟨ht.1, ht.2.1, h5⟩
    · exact mem_of_mem_nhds hN

omit hw hA in
theorem tl_at {v : ℝ≥0} : tl r κ s (κ v) = (r.rest s).tip (v - s) := by
  unfold tl; rw [ite_eq_left (k.lt v), ki_eq k]

omit hw in
theorem tl_start : tl r κ s (κ s) = cis (r.W s) := by
  rw [tl_at k, tsub_self]
  have h1 := N49_3Fin.tip_zero (W := RadSew.shiftW r.W s) (N28_1Fin.allGen_shift hA s)
  rw [show (r.rest s).tip 0 = radialTip (RadSew.shiftW r.W s) 0 from rfl, h1]
  unfold RadSew.shiftW; rw [add_zero]

omit k in
/-- The later path is the image of the later path in the chart. -/
theorem inv_tl {v : ℝ≥0} (hv : s ≤ v) : r.inv s ((r.rest s).tip (v - s)) = r.tip v := by
  have h2 := RadSew.radialTip_add hA.cont (s := s) (r := v - s) (hw.gen s).1 ((N61_2Fin.whole_rest hw hA s).gen (v - s)).1
  rw [add_tsub_cancel_of_le hv] at h2
  exact h2.symm

omit k in
theorem map_tl {v : ℝ≥0} (hv : s ≤ v) (hd : r.tip v ∈ r.dom s) : r.g s (r.tip v) = (r.rest s).tip (v - s) := by
  have h1 := inv_tl hw hA s hv
  have hr := N61_2Fin.whole_rest hw hA s
  have hy : (r.rest s).tip (v - s) ∈ D := by
    by_contra hn
    have h4 : (r.rest s).tip (v - s) ∈ circle := mem_sphere_zero_iff_norm.2 (le_antisymm (hr.tip_mem _) (not_lt.1 fun h => hn (mem_ball_zero_iff.2 h)))
    have h5 := N23_1.radialInv_circle_mem_frontier hA.cont (hw.gen s) h4
    have hUo : IsOpen (radialDomain r.W s) := RadGen.isOpen_radialDomain (RadSew.contW hA.cont s)
    rw [hUo.frontier_eq] at h5
    refine h5.2 ?_
    rw [show radialInv r.W s ((r.rest s).tip (v - s)) = _ from h1]; exact hd
  rw [← h1]; exact (hw.gen s).2.2.2.1.1 hy

end Tail

/-! ### The lift -/

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
include h k

/-- The visits of the region of the exit. -/
theorem visits {s : ℝ≥0} (hs : κ s ∈ Ico a b) : closure {τ ∈ Ioo (κ s) b | X τ ∈ U ∧ et F X τ ∈ H \ fillH (Kt F X a (κ s))} = Icc (κ s) b := by
  apply Subset.antisymm
  · exact closure_minimal (fun τ hτ => Ioo_subset_Icc_self hτ.1) isClosed_Icc
  · rw [← closure_Ico hs.2.ne]
    refine closure_minimal (fun τ hτ => ?_) isClosed_closure
    have hτI : τ ∈ Ico a b := ⟨hs.1.trans hτ.1, hτ.2⟩
    obtain ⟨v, rfl⟩ := h.time_of k hτI
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨x, hx, hxU, hxe⟩ := h.visit k hτI (t := min b (κ v + ε)) (lt_min hτ.2 (by linarith)) (min_le_left _ _)
    refine ⟨x, ⟨⟨hτ.1.trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩, hxU, hxe.1, fun hn => hxe.2 ?_⟩, ?_⟩
    · exact fillH_mono (image_mono (Icc_subset_Icc_right hτ.1)) hn
    · rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
      linarith [hx.2.trans_le (min_le_right _ _)]

/-- **The lift.** -/
theorem lift_ex {ρ s : ℝ≥0} (hs : κ s = tm a b ρ) : ∃ β : ℝ → Sph, ContinuousOn β (Icc (κ s) b) ∧ ∀ τ ∈ Icc (κ s) b, β τ ∈ closure half ∧
    F ((raw F X a b).f ρ (β τ)) = X τ ∧ Gs u r F (raw F X a b) ρ s (β τ) = pt (tl r κ s τ) := by
  have hsI := h.hsI hs
  have hv := h.raw_valid
  set Φ : Sph → Sph × Sph := fun y => (F ((raw F X a b).f ρ y), Gs u r F (raw F X a b) ρ s y) with hΦ
  set Ψ : ℝ → Sph × Sph := fun τ => (X τ, pt (tl r κ s τ)) with hΨ
  have hΦc : ContinuousOn Φ (closure half) := (h.chord (ρ := ρ) hs).1.2.prodMk (h.gs_cont k hs)
  have hΨc : ContinuousOn Ψ (Icc (κ s) b) := h.Xc.continuousOn.prodMk (OnePoint.continuous_coe.comp_continuousOn
    ((tl_cont h.whole h.gen k s).mono (Icc_subset_Icc (kap_nonneg k s) h.hb)))
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  -- the visits
  have h1 : MapsTo Ψ {τ ∈ Ioo (κ s) b | X τ ∈ U ∧ et F X τ ∈ H \ fillH (Kt F X a (κ s))} (Φ '' closure half) := by
    rintro τ ⟨hτ, hU, he⟩
    have hτI : τ ∈ Ico a b := ⟨hsI.1.trans hτ.1.le, hτ.2⟩
    obtain ⟨v, rfl⟩ := h.time_of k hτI
    rw [← h.track_eq hs, ← fx_image hv] at he
    obtain ⟨z, hz, e⟩ := he
    refine ⟨pt z, subset_closure ⟨z, hz, rfl⟩, Prod.ext ?_ ?_⟩
    · show F ((raw F X a b).f ρ (pt z)) = X (κ v)
      rw [f_eq hv ρ (show (0:ℝ) < z.im from hz).le, e, h.F_et hτI]
    · show Gs u r F (raw F X a b) ρ s (pt z) = pt (tl r κ s (κ v))
      have e2 : qq u F (pt (et F X (κ v))) = r.tip v := by
        show toD u (coverIn u (F (pt (et F X (κ v))))) = _
        rw [h.F_et hτI, h.PX k, toD_toH h.hu (h.whole.tip_mem v)]
      have h2 : r.tip v ∈ r.dom s := by
        rw [← e2]; exact (h.q_dom k hs (e ▸ fx_H hv ρ hz)).2 ⟨z, hz, e⟩
      rw [h.gs_half k hs hz, e, e2, map_tl h.whole h.gen s (k.mono.lt_iff_lt.1 hτ.1).le h2, tl_at k]
  have h2 : MapsTo Ψ (Icc (κ s) b) (Φ '' closure half) := by
    have h3 := h.visits k hsI
    have h4 := h1.closure_of_continuousOn (by rw [h3]; exact hΨc)
    rw [h3, (hK.image_of_continuousOn hΦc).isClosed.closure_eq] at h4
    exact h4
  -- the inverse of the pair
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding ((closure half).domRestrict Φ) :=
    (continuousOn_iff_continuous_domRestrict.1 hΦc).isClosedEmbedding (injOn_iff_injective.1 (h.pair_inj k hs))
  have hex : ∀ τ : Icc (κ s) b, ∃ y : closure half, Φ y = Ψ τ := fun τ => by
    obtain ⟨y, hy, e⟩ := h2 τ.2; exact ⟨⟨y, hy⟩, e⟩
  choose β' hβ' using hex
  have hc' : Continuous β' := by
    refine hemb.isEmbedding.continuous_iff.2 ?_
    have : (closure half).domRestrict Φ ∘ β' = (Icc (κ s) b).domRestrict Ψ := funext hβ'
    rw [this]; exact continuousOn_iff_continuous_domRestrict.1 hΨc
  classical
  refine ⟨fun τ => if hτ : τ ∈ Icc (κ s) b then β' ⟨τ, hτ⟩ else pole, ?_, fun τ hτ => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : (Icc (κ s) b).domRestrict (fun τ => if hτ : τ ∈ Icc (κ s) b then (β' ⟨τ, hτ⟩ : Sph) else pole) = fun τ => (β' τ : Sph) :=
      funext fun τ => dite_eq_left τ.2
    rw [this]; exact continuous_subtype_val.comp hc'
  · have e := hβ' ⟨τ, hτ⟩
    simp only [dite_eq_left hτ]
    exact ⟨(β' ⟨τ, hτ⟩).2, congrArg Prod.fst e, congrArg Prod.snd e⟩

end Box

end IGBlueprint.Lib.N64_8Fin
