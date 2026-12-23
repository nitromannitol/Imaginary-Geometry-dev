import IGBlueprint.Lib.N51_1FinCel
import IGBlueprint.Lib.N49_2FinMkrLnk

/-!
# Node 51.1, `FarStep`: the geometry of the far cells

`dom_eq_of_past`: the cut to `u` determines the domains of the radial path to `u` up to the cut. `dom_far`: if the cut to `u` separates
`v`, it also determines the domains of the path to `v` as long as they contain `u`. `cell_off`: the domain of the path to `v` at the first
time at which `u` is lost does not meet the closure of the cell of `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (toH toD toD_toH toH_toD norm_tip continuous_toH)
open IGBlueprint.Lib.N47_2Fin (Whole clk clk_mem)
open IGBlueprint.Lib.N49_1Fin (Ur Ur_inj dom_maps drv_eq)
open IGBlueprint.Lib.N49_2Fin (Oth)
open IGBlueprint.Lib.N33_1Fin (hd)

variable {u v : ℂ} {r r' : Radial}

theorem ur_eq (u : ℂ) (r : Radial) (t : ℝ≥0) : toH u '' r.dom t = Ur u r t := by unfold Ur; rw [image_image]; rfl

theorem mem_ur (u : ℂ) (h : Tame r) (t : ℝ≥0) : pt u ∈ Ur u r t := by
  rw [← ur_eq, ← toH_zero u]; exact mem_image_of_mem _ (zero_dom h t)

/-- The arc is read from its image in the half-plane. -/
theorem arc_back (hu : u ∈ H) (hr : Whole r) (hA : N23_1Fin.AllGen r.W) (T : ℝ≥0) :
    ((r.arc T).map (diskToHalf u)).map (roundIn u) = r.arc T := by
  have hc : (r.arc T).trace ⊆ closure disc := by
    rw [hr.arc_trace]
    rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
    exact N47_2Fin.mem_cdisc.2 (norm_tip hA s)
  rw [N17_2Chart.map_map N47_2Fin.compact_cdisc isClosed_closure.isCompact hc (N59_2Fin.continuous_diskToHalf u hu).continuousOn
    (L := closure half) (fun x hx => N47_2Fin.image_dth hu ▸ mem_image_of_mem _ hx) (N47_2Fin.continuousOn_roundIn hu),
    show (r.arc T).map (roundIn u ∘ diskToHalf u) = (r.arc T).map id from
      N17_2Chart.map_congr (g := id) hc fun x hx => N47_2Fin.roundIn_dth hu hx, N1_1.map_id]

/-- **The cut determines the domains of the path.** -/
theorem dom_eq_of_past (hu : u ∈ H) (hr : Whole r) (hr' : Whole r') (hA : N23_1Fin.AllGen r.W) (hA' : N23_1Fin.AllGen r'.W)
    (h : Tame r) (h' : Tame r') {T T' : ℝ≥0}
    (he : (r.arc T).map (diskToHalf u) = (r'.arc T').map (diskToHalf u)) {t : ℝ≥0} (ht : t ≤ T) : r.dom t = r'.dom t := by
  have e : r.arc T = r'.arc T' := by rw [← arc_back hu hr hA T, he, arc_back hu hr' hA' T']
  rcases (zero_le : 0 ≤ t).eq_or_lt with h0 | h0
  · rw [← h0]; exact (N24_2Fin.dom_zero r.W).trans (N24_2Fin.dom_zero r'.W).symm
  have hT : 0 < T := h0.trans_le ht
  have h1 := hr.arc_part hT ht
  have hT' : 0 < T' := by
    refine lt_of_le_of_ne zero_le fun h2 => ?_
    obtain ⟨x, hx, hne⟩ := hr.moves hT
    have key : ∀ y ≤ T, pt (r.tip y) = pt (r'.tip 0) := fun y hy => by
      rw [← hr.arc_run hT hy, e, ← h2]
      have h3 : ((r'.arc 0).run (clk r T (y/T))) ∈ (r'.arc 0).trace := ⟨_, clk_mem _ _, rfl⟩
      rw [hr'.arc_trace] at h3
      obtain ⟨_, ⟨s, hs, rfl⟩, h4⟩ := h3
      rw [← h4, le_antisymm hs.2 hs.1]
    exact hne (OnePoint.coe_injective ((key x hx.2).trans (key 0 zero_le).symm))
  have hT1 : (0:ℝ) < T' := hT'
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one (N47_2Fin.continuous_clk (r := r') T').continuousOn
    (show clk r T (t/T) ∈ Icc (clk r' T' 0) (clk r' T' 1) by
      rw [hr'.clk_one hT']
      refine ⟨?_, (clk_mem _ _).2⟩
      have h3 : clk r' T' 0 = 0 := by
        unfold clk
        rw [projIcc_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ unitInterval)]
        exact congrArg Subtype.val (N4_3Rep.Phi_zero _ (hr'.arc_ne hT'))
      rw [h3]; exact (clk_mem _ _).1)
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ≥0, (t' : ℝ) = T' * x := ⟨(T' * x).toNNReal, Real.coe_toNNReal _ (mul_nonneg T'.coe_nonneg hx.1)⟩
  have h2 := hr'.arc_part (v := t') hT' (by rw [← NNReal.coe_le_coe, ht']; exact mul_le_of_le_one_right hT1.le hx.2)
  rw [ht', mul_div_cancel_left₀ _ hT1.ne', hxe, ← e, ← h1] at h2
  have h3 : r'.trace t' = r.trace t := by
    have := congrArg Curve.trace h2
    rw [hr'.arc_trace, hr.arc_trace] at this
    exact OnePoint.coe_injective.image_injective this
  have h4 : r.dom t = r'.dom t' := by rw [h.dom_eq, h'.dom_eq, h3]
  have h5 : t = t' := (dom_maps h.cset.1 h'.cset.1 h4).1
  rw [h4, h5]

/-- **The cut to `u` determines the path to `v` as long as the targets are together.** -/
theorem dom_far (hu : u ∈ H) (hv : v ∈ H) {a a' b b' : Radial} {T T' : ℝ≥0} (ha : Whole a) (ha' : Whole a') (hA : N23_1Fin.AllGen a.W)
    (hA' : N23_1Fin.AllGen a'.W) (ta : Tame a) (ta' : Tame a') (tb : Tame b) (tb' : Tame b') (O : Oth v u b a) (O' : Oth u v a' b')
    (he : (a.arc T).map (diskToHalf u) = (a'.arc T').map (diskToHalf u)) (hn : pt v ∉ Ur u a T) {t : ℝ≥0} (ht : pt u ∈ Ur v b t) :
    b.dom t = b'.dom t := by
  obtain ⟨s, hs⟩ := O t ht
  have h1 : pt v ∈ Ur u a s := by rw [hs]; exact mem_ur v tb t
  have h2 : s ≤ T := by
    by_contra hc
    exact hn (by
      unfold Ur at h1 ⊢
      exact image_mono (image_mono (N21_3.radialDomain_anti (not_le.1 hc).le)) h1)
  have h3 : Ur u a' s = Ur v b t := by rw [← hs]; unfold Ur; rw [dom_eq_of_past hu ha ha' hA hA' ta ta' he h2]
  obtain ⟨t', ht'⟩ := O' s (by rw [h3, ← hs]; exact h1)
  have h4 : b'.dom t' = b.dom t := Ur_inj hv (ht'.trans h3)
  rw [(dom_maps tb'.cset.1 tb.cset.1 h4).1] at h4
  exact h4.symm

theorem ur_sub (hu : u ∈ H) (h : Tame r) (t : ℝ≥0) : Ur u r t ⊆ half := by
  rw [← ur_eq]; rintro _ ⟨z, hz, rfl⟩; exact N49_3Fin.toH_mem_half hu (dom_sub h t hz)

theorem open_ur (hu : u ∈ H) (h : Tame r) (t : ℝ≥0) : IsOpen (Ur u r t) := by
  have ho : IsOpen (r.dom t) := RadGen.isOpen_radialDomain (h.cset.1.comp continuous_real_toNNReal).continuousOn
  have e : Ur u r t = half ∩ toD u ⁻¹' r.dom t := by
    rw [← ur_eq]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 := dom_sub h t hz
      refine ⟨N49_3Fin.toH_mem_half hu h1, ?_⟩
      show toD u (toH u z) ∈ r.dom t
      rw [toD_toH hu (le_of_lt (N33_1Fin.mem_D.1 h1))]; exact hz
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, toH_toD hu (subset_closure h1)⟩
  rw [e]
  exact ((N49_3Fin.continuousOn_toD hu).mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half ho

theorem conn_ur (h : Tame r) (hu : u ∈ H) (t : ℝ≥0) : IsPreconnected (Ur u r t) := by
  rw [← ur_eq, h.dom_eq]
  exact isPreconnected_connectedComponentIn.image _ (continuous_toH hu).continuousOn

/-- **The far domain does not meet the cell.** `S` is the first time at which `u` is lost. -/
theorem cell_off (hu : u ∈ H) (hv : v ∈ H) {a b : Radial} {T S : ℝ≥0} (hB : N23_1Fin.AllGen b.W) (ta : Tame a) (tb : Tame b)
    (O : Oth v u b a) (hn : pt v ∉ Ur u a T) (hS : pt u ∉ Ur v b S) (hl : ∀ t < S, pt u ∈ Ur v b t) :
    Disjoint (Ur v b S) (closure (Ur u a T)) := by
  have hcomp : ∀ t, Ur v b t = connectedComponentIn (half \ toH v '' b.trace t) (pt v) := fun t => by
    have h0 : (0 : ℂ) ∈ D \ b.trace t := by
      have := zero_dom tb t
      rw [tb.dom_eq] at this
      exact connectedComponentIn_subset _ _ this
    have hE : ∀ z ∈ b.trace t, ‖z‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact norm_tip hB s
    rw [← ur_eq, tb.dom_eq, N49_3Fin.comp_toH hv hE h0, toH_zero]
  have h1 : ∀ t < S, Ur u a T ⊆ Ur v b t := fun t ht => by
    obtain ⟨s, hs⟩ := O t (hl t ht)
    rw [← hs]
    have h2 : pt v ∈ Ur u a s := by rw [hs]; exact mem_ur v tb t
    have h3 : s ≤ T := by
      by_contra hc
      exact hn (image_mono (image_mono (N21_3.radialDomain_anti (not_le.1 hc).le)) h2)
    exact image_mono (image_mono (N21_3.radialDomain_anti h3))
  have h2 : ∀ s < S, toH v (b.tip s) ∉ Ur u a T := fun s hs h => by
    have h3 := h1 s hs h
    rw [hcomp] at h3
    exact (connectedComponentIn_subset _ _ h3).2 ⟨_, ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩
  have hS0 : S ≠ 0 := by
    rintro rfl
    refine hS ?_
    rw [← ur_eq, show b.dom 0 = D from N24_2Fin.dom_zero b.W]
    exact ⟨hd v u, N33_1Fin.mem_D.2 (hd_lt hv hu), toH_hd hv hu⟩
  have h3 : toH v (b.tip S) ∉ Ur u a T := fun h => by
    have hc : Continuous fun s => toH v (b.tip s) := (continuous_toH hv).comp tb.tip
    have h4 := (open_ur hu ta T).preimage hc
    have h5 : S ∈ closure (Iio S) := by
      rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hS0⟩]; exact mem_Iic.2 le_rfl
    obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 h5 _ h4 h
    exact h2 s hs' hs
  have h4 : Ur u a T ⊆ half \ toH v '' b.trace S := fun x hx => ⟨ur_sub hu ta T hx, by
    rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases hs.2.lt_or_eq with h5 | h5
    · exact h2 s h5 hx
    · rw [h5] at hx; exact h3 hx⟩
  refine Disjoint.closure_right (Set.disjoint_left.2 fun x hx hx' => hS ?_) (open_ur hv tb S)
  rw [hcomp] at hx ⊢
  have h5 := (conn_ur ta hu T).subset_connectedComponentIn hx' h4
  rw [← connectedComponentIn_eq hx] at h5
  exact h5 (mem_ur u ta T)

end IGBlueprint.Lib.N51_1Fin
