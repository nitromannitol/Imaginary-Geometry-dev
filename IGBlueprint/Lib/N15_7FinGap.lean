import IGBlueprint.Lib.N15_7FinArc

/-!
# Node 15.7: a pocket of the inner path is one component between the two paths

Let `c` be a simple chord off the negative axis, `p` its left pocket, and let the simple chord `y` be
read in the chart of `p`. A right pocket `q` of `y` is carried to one component between `y.map p.chart`
and `c` (**`exists_gap`**). The part of `c` on its frontier is the image of the base of `q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_7Fin

open IGBlueprint IGBlueprint.Lib.N6_6Region
open IGBlueprint.Lib.N15_5Fin (Open)
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-! ### Exchanging the ends of a chart -/

theorem bij_exchange : BijOn exchange half half :=
  ⟨N17_2Raw.mapsTo_exchange_half, N7_1C.exchange_injective.injOn, fun x hx =>
    ⟨exchange x, N17_2Raw.mapsTo_exchange_half hx, N3_2.exchange_exchange x⟩⟩

theorem chart_exchange {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) :
    StripChart (f ∘ exchange) U y x := by
  obtain ⟨⟨⟨⟨hH, hU, hbij, -, hdiff⟩, hcont⟩, hf0, hf1⟩, hinj⟩ := hf
  have hcont' : ContinuousOn (f ∘ exchange) (closure half) :=
    hcont.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  refine ⟨⟨⟨⟨hH, hU, hbij.comp bij_exchange, hcont'.mono subset_closure,
    fun z hz hne => ?_⟩, hcont'⟩, ?_, ?_⟩,
    hinj.comp N7_1C.exchange_injective.injOn N17_2Raw.mapsTo_exchange⟩
  · have hzH : z ∈ QuantumZipper.H := N4_5.mem_H_of_pt hz
    have hne0 : ∀ w ∈ QuantumZipper.H, w ≠ 0 := by
      rintro w hw rfl
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)
    have hnear : ∀ᶠ w in 𝓝 z, localCoord (f ∘ exchange) w = localCoord f (-w⁻¹) := by
      filter_upwards [N4_5.isOpen_QH.mem_nhds hzH] with w hw
      show value (f (exchange (pt w))) = value (f (pt (-w⁻¹)))
      rw [N6_3.exchange_pt (hne0 w hw)]
    have hz' : pt (-z⁻¹) ∈ half := by
      rw [← N6_3.exchange_pt (hne0 z hzH)]
      exact N17_2Raw.mapsTo_exchange_half hz
    have hne' : f (pt (-z⁻¹)) ≠ pole := by
      rw [← N6_3.exchange_pt (hne0 z hzH)]
      exact hne
    have hc : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z :=
      (differentiableAt_inv (hne0 z hzH)).neg
    exact (DifferentiableAt.comp z (g := localCoord f) (hdiff _ hz' hne') hc).congr_of_eventuallyEq
      hnear
  · show f (exchange (pt 0)) = y
    rw [N7_1C.exchange_zero]
    exact hf1
  · show f (exchange pole) = x
    rw [N7_1C.exchange_pole]
    exact hf0

/-! ### Components -/

/-- A region which is relatively closed in a set is a component of it. -/
theorem component_of {U A : Region} (hU : IsRegion U) (hUA : U ⊆ A) (hcl : closure U ∩ A ⊆ U)
    (hA : A ⊆ half) {z : ℂ} (hz : pt z ∈ U) :
    U = pt '' connectedComponentIn (pt ⁻¹' A) z := by
  have hcont : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hrange : ∀ {S : Region}, S ⊆ half → pt '' (pt ⁻¹' S) = S := fun hS =>
    image_preimage_eq_of_subset (hS.trans (image_subset_range _ _))
  have hzA : z ∈ pt ⁻¹' A := hUA hz
  have hUc : IsPreconnected (pt ⁻¹' U) := by
    rw [← (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.isPreconnected_image]
    show IsPreconnected (pt '' (pt ⁻¹' U))
    rw [hrange (hUA.trans hA)]
    exact hU.2.isPreconnected
  refine Subset.antisymm ?_ ?_
  · rw [← hrange (hUA.trans hA)]
    exact image_mono (hUc.subset_connectedComponentIn hz (preimage_mono hUA))
  · have h : IsPreconnected (pt '' connectedComponentIn (pt ⁻¹' A) z) :=
      isPreconnected_connectedComponentIn.image _ hcont.continuousOn
    refine h.subset_of_closure_inter_subset hU.1
      ⟨pt z, mem_image_of_mem _ (mem_connectedComponentIn hzA), hz⟩ ?_
    rintro w ⟨hw, v, hv, rfl⟩
    exact hcl ⟨hw, connectedComponentIn_subset (pt ⁻¹' A) z hv⟩

variable {c y : Curve} {p q : Pocket}

/-! ### The free side -/

/-- What the chart of the left pocket does. -/
structure Left (c : Curve) (p : Pocket) : Prop where
  pocket : p.ofChord c
  side : p.side = .left
  good : Good c
  zero : p.chart (pt 0) = pt 0
  pole : p.chart pole = pole
  arc : p.chart '' Side.right.physicalRay = c.openTrace
  shore : p.chart '' Side.left.physicalRay ⊆ Side.left.physicalRay
  onto : ∀ x : ℝ, x < 0 → ∃ t : ℝ, t < 0 ∧ p.chart (realPt t) = realPt x
  off : ∀ x : ℝ, x < 0 → realPt x ∉ c.trace

theorem left_of (hc : Open .left c) (hp : p.ofChord c) (hs : p.side = .left) : Left c p := by
  obtain ⟨h0, h1⟩ := N3_2.free_ends hc.2.2 hc.1 hc.2.1 hp hs
  have hfl := N14_1.first_last hc.1 hc.2.1.1 hc.2.1.2.1 hp (by rw [hs]; exact hc.2.2)
  have hb := N14_1.base_eq' hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.2 hp hs
  have hneg : ∀ x : ℝ, x < 0 → x ∈ Side.left.ray := fun x hx => by
    show 0 < (-1 : ℝ) * x
    linarith
  refine ⟨hp, hs, ⟨hc.1, hc.2.1⟩, h0, h1, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · have h := hp.2.2.2.2.2.2.2.1
    rw [Pocket.arc, hfl.1, hfl.2, N1_1.part_zero_one, hs] at h
    exact h
  · have h := hb.subset
    rw [Pocket.base, bank, hs] at h
    exact h
  · have h : realPt x ∈ p.base := by rw [hb]; exact ⟨x, hneg x hx, rfl⟩
    rw [Pocket.base, bank, hs] at h
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h
    have ht' : 0 < (-1 : ℝ) * t := ht
    exact ⟨t, by linarith, e⟩
  · exact Set.disjoint_left.1 hc.2.2 h (hneg x hx)

namespace Left

variable (h : Left c p)
include h

theorem cont : ContinuousOn p.chart (closure half) := h.pocket.2.2.2.2.1.1.1.2

theorem inj : InjOn p.chart (closure half) := h.pocket.2.2.2.2.1.2

theorem inside {z : Sph} (hz : z ∈ half) : p.chart z ∈ half ∧ p.chart z ∉ c.trace :=
  dom_in h.pocket (by rw [← N9_8.image_half h.pocket]; exact mem_image_of_mem _ hz)

theorem right {z : Sph} (hz : z ∈ Side.right.physicalRay) : p.chart z ∈ c.trace :=
  image_mono Ioo_subset_Icc_self (h.arc.subset (mem_image_of_mem _ hz))

theorem pre_inside {z : Sph} (hz : z ∈ closure half) (hh : p.chart z ∈ half)
    (hn : p.chart z ∉ c.trace) : z ∈ half := by
  rcases N5_2Fin.closure_half_cases' hz with e | rfl | ⟨t, rfl⟩
  · exact e
  · rw [h.pole] at hh
    exact absurd hh N17_2Comp.pole_not_mem_half
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨x, -, hx⟩ := h.shore ⟨realPt t, ⟨t, by show 0 < (-1 : ℝ) * t; linarith, rfl⟩, rfl⟩
      rw [← hx] at hh
      exact absurd hh (N15_6P.realPt_not_half x)
    · refine absurd ?_ hn
      rw [show realPt 0 = pt 0 by simp [realPt], h.zero, ← h.good.2.1]
      exact N9_8.run_mem_trace c 0
    · exact absurd (h.right ⟨t, by show 0 < (1 : ℝ) * t; linarith, rfl⟩) hn

/-- The path read in the chart. -/
theorem trace_map (hy : Good y) : (y.map p.chart).trace = p.chart '' y.trace :=
  N19_2.trace_map_eq hy.2.2.2 h.cont

theorem mem_map (hy : Good y) {z : Sph} (hz : z ∈ closure half) :
    p.chart z ∈ (y.map p.chart).trace ↔ z ∈ y.trace := by
  rw [h.trace_map hy]
  exact ⟨fun ⟨w, hw, e⟩ => h.inj (hy.2.2.2 hw) hz e ▸ hw, mem_image_of_mem _⟩

/-- The image of the disk of a pocket. -/
theorem image_region (hq : q.ofChord y) : IsRegion (p.chart '' onSphere q.dom) := by
  have hn : IGBlueprint.pole ∉ onSphere p.dom := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  exact (N17_2Comp.stripChart_comp hn h.pocket.2.2.2.2.1 hq.2.2.2.2.1
    ((dom_in hq).trans sdiff_subset)).1.1.1.2.1

theorem image_closed (hq : q.ofChord y) {z : Sph} (hz : z ∈ closure (p.chart '' onSphere q.dom)) :
    ∃ w ∈ closure (onSphere q.dom), p.chart w = z := by
  have hct := h.cont.mono (closure_mono ((dom_in hq).trans sdiff_subset))
  exact closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hct).isClosed hz

theorem image_in (hy : Good y) (hq : q.ofChord y) :
    p.chart '' onSphere q.dom ⊆ half \ (c.trace ∪ (y.map p.chart).trace) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨h1, h2⟩ := dom_in hq hw
  refine ⟨(h.inside h1).1, ?_⟩
  rintro (hh | hh)
  · exact (h.inside h1).2 hh
  · exact h2 ((h.mem_map hy (subset_closure h1)).1 hh)

/-- The image of a pocket disk is a component of the complement of both paths. -/
theorem image_rel (hy : Good y) (hq : q.ofChord y) :
    closure (p.chart '' onSphere q.dom) ∩ (half \ (c.trace ∪ (y.map p.chart).trace)) ⊆
      p.chart '' onSphere q.dom := by
  rintro z ⟨hz, hh, hn⟩
  obtain ⟨w, hw, rfl⟩ := h.image_closed hq hz
  rw [mem_union, not_or] at hn
  have hwc : w ∈ closure half := closure_mono ((dom_in hq).trans sdiff_subset) hw
  have hwh := h.pre_inside hwc hh hn.1
  exact mem_image_of_mem _ (dom_closed hq ⟨hw, hwh, fun e => hn.2 ((h.mem_map hy hwc).2 e)⟩)

/-- On the left the second path alone bounds the image. -/
theorem image_rel_left (hy : Good y) (hq : q.ofChord y) (hs : q.side = .left) :
    closure (p.chart '' onSphere q.dom) ∩ (half \ (y.map p.chart).trace) ⊆
      p.chart '' onSphere q.dom := by
  rintro z ⟨hz, hh, hn⟩
  obtain ⟨w, hw, rfl⟩ := h.image_closed hq hz
  rcases closed_cases hq hw with h1 | h1 | ⟨t, -, rfl⟩
  · exact mem_image_of_mem _ h1
  · have h2 := hq.2.2.2.2.2.1 h1
    rw [hs] at h2
    obtain ⟨x, -, hx⟩ := h.shore (mem_image_of_mem _ h2)
    rw [← hx] at hh
    exact absurd hh (N15_6P.realPt_not_half x)
  · exact absurd ((h.mem_map hy (hy.2.2.2 (N9_8.run_mem_trace y t))).2 (N9_8.run_mem_trace y t)) hn

end Left

/-! ### The component between the two paths -/

theorem finite_compl (A B : Curve) :
    pt ⁻¹' (half \ (A.trace ∪ B.trace)) = QuantumZipper.H \ (A.finiteTrace ∪ B.finiteTrace) := by
  ext z
  exact and_congr N17_2Chart.mem_half Iff.rfl

theorem finite_compl_one (A : Curve) :
    pt ⁻¹' (half \ A.trace) = QuantumZipper.H \ A.finiteTrace := by
  ext z
  exact and_congr N17_2Chart.mem_half Iff.rfl

theorem closure_pt {S : Set ℂ} {z : ℂ} (hz : z ∈ closure S) : pt z ∈ closure (pt '' S) :=
  image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)

/-- Two pocket disks on different sides are different. -/
theorem dom_sides {q' : Pocket} (hq : q.ofChord y) (hq' : q'.ofChord y) (hs : q.side = .right)
    (hs' : q'.side = .left) {w : Sph} (hw : w ∈ onSphere q.dom) (hw' : w ∈ onSphere q'.dom) :
    False := by
  have he := region_eq (dom_region hq) (dom_region hq') (dom_in hq) (dom_in hq') (dom_closed hq)
    (dom_closed hq') ⟨w, hw, hw'⟩
  have hb : q.chart (realPt 1) ∈ q.base :=
    ⟨_, ⟨1, by rw [hs]; show 0 < (1 : ℝ) * 1; norm_num, rfl⟩, rfl⟩
  have hcl := base_closure hq hb
  rw [he] at hcl
  have hn : q.chart (realPt 1) ∉ y.trace := disjoint_left.1 hq.2.2.2.2.2.2.1 hb
  obtain ⟨x, hx, hxe⟩ := hq.2.2.2.2.2.1 hb
  rw [hs] at hx
  have hx0 : 0 < (1 : ℝ) * x := hx
  rw [← hxe] at hcl hn
  rcases closed_cases hq' hcl with h | h | ⟨t, -, ht⟩
  · exact N15_6P.realPt_not_half x (dom_in hq' h).1
  · obtain ⟨x', hx', e⟩ := hq'.2.2.2.2.2.1 h
    rw [hs'] at hx'
    have hx1 : 0 < (-1 : ℝ) * x' := hx'
    have := N4_5D.realPt_inj e
    linarith
  · exact hn (ht ▸ N9_8.run_mem_trace y t)

/-- **The image of a right pocket is a component between the two paths.** -/
theorem between_component (h : Left c p) (hy : Good y) (hq : q.ofChord y) (hs : q.side = .right) :
    ∃ V ∈ InteractingSLE.betweenComponents c.finiteTrace (y.map p.chart).finiteTrace,
      p.chart '' onSphere q.dom = pt '' V := by
  have hreg := h.image_region hq
  have hin := h.image_in hy hq
  obtain ⟨_, w, hw, rfl⟩ := hreg.2.nonempty
  obtain ⟨hw1, hw2⟩ := dom_in hq hw
  obtain ⟨z, hzH, hze⟩ := (h.inside hw1).1
  have hzU : pt z ∈ p.chart '' onSphere q.dom := ⟨w, hw, hze.symm⟩
  have hcomp := component_of hreg hin (h.image_rel hy hq) sdiff_subset hzU
  rw [finite_compl] at hcomp
  have hzA : z ∈ QuantumZipper.H \ (c.finiteTrace ∪ (y.map p.chart).finiteTrace) := by
    rw [← finite_compl]; exact hin hzU
  refine ⟨_, ⟨z, hzA, ?_, ?_, rfl⟩, hcomp⟩
  · -- not on the right of `c`
    rintro ⟨-, x, hx, hxc, hxcl⟩
    have e := component_of (dom_region h.pocket) (dom_in h.pocket) (dom_closed h.pocket)
      sdiff_subset (z := z) (by
        rw [← N9_8.image_half h.pocket]; exact ⟨w, hw1, hze.symm⟩)
    rw [finite_compl_one] at e
    have hxd : realPt x ∈ closure (onSphere p.dom) := by rw [e]; exact closure_pt hxcl
    rcases closed_cases h.pocket hxd with h1 | h1 | ⟨t, -, ht⟩
    · exact N15_6P.realPt_not_half x (dom_in h.pocket h1).1
    · obtain ⟨x', hx', e'⟩ := h.pocket.2.2.2.2.2.1 h1
      rw [h.side] at hx'
      have hx1 : 0 < (-1 : ℝ) * x' := hx'
      have := N4_5D.realPt_inj e'
      linarith
    · exact hxc (show realPt x ∈ c.trace from ht ▸ N9_8.run_mem_trace c t)
  · -- not on the left of the second path
    rintro ⟨hzL, x, hx, hxL, hxcl⟩
    obtain ⟨t, ht, hte⟩ := h.onto x hx
    have htc : realPt t ∈ closure half := N9_8.realPt_mem_closure_half t
    have hty : realPt t ∉ y.trace := fun e => hxL (by
      show realPt x ∈ (y.map p.chart).trace
      rw [← hte]; exact (h.mem_map hy htc).2 e)
    obtain ⟨q', hq'⟩ := N6_6Pocket.exists_ispec hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hty
    have hs' : q'.side = .left := N6_6.side_eq_of_sign (N6_6.ispec_sign hq')
      (show 0 < Side.left.sign * t by show 0 < (-1 : ℝ) * t; linarith)
    have hreg' := h.image_region hq'.1
    have hin' : p.chart '' onSphere q'.dom ⊆ half \ (y.map p.chart).trace :=
      (h.image_in hy hq'.1).trans (sdiff_subset_sdiff_right subset_union_right)
    -- the component of the complement of the second path at `z`
    have hW : IsRegion (pt '' connectedComponentIn (QuantumZipper.H \ (y.map p.chart).finiteTrace) z) := by
      have ho : IsOpen (QuantumZipper.H \ (y.map p.chart).finiteTrace) :=
        N4_5.isOpen_QH.sdiff (N9_8.isClosed_finiteTrace _)
      exact ⟨OnePoint.isOpenMap_coe _ ho.connectedComponentIn,
        (isConnected_connectedComponentIn_iff.2 hzL).image _ OnePoint.continuous_coe.continuousOn⟩
    have hWin : pt '' connectedComponentIn (QuantumZipper.H \ (y.map p.chart).finiteTrace) z ⊆
        half \ (y.map p.chart).trace := by
      rintro _ ⟨v, hv, rfl⟩
      have := connectedComponentIn_subset _ _ hv
      rw [← finite_compl_one] at this
      exact this
    have hWcl : closure (pt '' connectedComponentIn (QuantumZipper.H \ (y.map p.chart).finiteTrace) z) ∩
        (half \ (y.map p.chart).trace) ⊆
        pt '' connectedComponentIn (QuantumZipper.H \ (y.map p.chart).finiteTrace) z := by
      rintro v ⟨hv, hvA⟩
      obtain ⟨u, -, rfl⟩ := hvA.1
      have huA : u ∈ QuantumZipper.H \ (y.map p.chart).finiteTrace := by
        rw [← finite_compl_one]; exact hvA
      have huc : u ∈ closure (connectedComponentIn (QuantumZipper.H \ (y.map p.chart).finiteTrace) z) := by
        rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.closure_eq_preimage_closure_image]
        exact hv
      have hP : IsPreconnected (insert u
          (connectedComponentIn (QuantumZipper.H \ (y.map p.chart).finiteTrace) z)) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset huc subset_closure)
      exact mem_image_of_mem _ (hP.subset_connectedComponentIn
        (mem_insert_of_mem _ (mem_connectedComponentIn hzL))
        (insert_subset huA (connectedComponentIn_subset _ _)) (mem_insert _ _))
    have hcl' : realPt x ∈ closure (p.chart '' onSphere q'.dom) := by
      rw [← hte]
      exact (h.cont.mono (closure_mono ((dom_in hq'.1).trans sdiff_subset))).image_closure
        (mem_image_of_mem _ (base_closure hq'.1 hq'.2.1))
    have he := region_at hreg' hW hin' hWin (h.image_rel_left hy hq'.1 hs') hWcl hxL hcl'
      (closure_pt hxcl)
    have hzW : pt z ∈ p.chart '' onSphere q'.dom := by
      rw [he]; exact mem_image_of_mem _ (mem_connectedComponentIn hzL)
    obtain ⟨w', hw', e'⟩ := hzW
    have hww : w' = w := h.inj (subset_closure (dom_in hq'.1 hw').1) (subset_closure hw1)
      (e'.trans hze)
    exact dom_sides hq hq'.1 hs hs' hw (hww ▸ hw')

end IGBlueprint.Lib.N15_7Fin
