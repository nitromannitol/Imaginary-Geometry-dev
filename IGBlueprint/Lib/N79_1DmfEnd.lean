import IGBlueprint.Lib.N79_1DmfOrd
import IGBlueprint.Lib.N79_1DmfCmp

/-!
# Node 79.1, line 2 of a grown cut: `DiskStep`

`diskStep_of`: `DiskStep` from `SideStep`. The region is `region_read`, the marks and their order `bow_read`, the chart is injective on the closed half plane since the closed
disk lies in `Xset` (`injX_fin`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint N79_1Rul N79_1Dlv Set Filter Topology
open IGBlueprint.Root79Tail (Grown Closes Xset closedStrip)
open scoped Real Classical

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- The closed disk lies in the part of the closed strip on which the closed map is injective. -/
theorem read_injOn (hS : SideStep) (R : Rest I J A B C T Φ Φc) {D : Chamber} (hD : D ∈ J.disks C true) : InjOn (read Φc) (closure D.U) := by
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have hlid := disk_lid mJ hD (disk_far R hD)
  obtain ⟨G, hG⟩ := R.ordI
  have inj := Root79TailDeep.injX_fin Root79XCover.xsideFin R.grown R.closes R.pre hG (Root79TailDeep.lineFinite_of R.traceI)
  have mem : ∀ x ∈ closure D.U, ∃ w ∈ Xset I J Φ B, x = pt w := by
    intro x hx
    have h1 := hlid hx
    rw [lid_eq J mJ] at h1
    obtain ⟨w, hw, rfl⟩ := h1
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    have h2 : D.U ⊆ pt '' (J.openStrip ∩ Φ ⁻¹' Root79Tail.between I B) := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := N79_1RulMov.disk_sub hD hy
      obtain ⟨z', hz', e⟩ := hD.2.2.1 hy
      obtain rfl : z' = z := OnePoint.coe_injective e
      exact ⟨z', ⟨hz, between_of hS R hz hz'⟩, rfl⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact closure_mono h2 hx
  intro x hx y hy e
  obtain ⟨w, hw, rfl⟩ := mem x hx
  obtain ⟨v, hv, rfl⟩ := mem y hy
  exact congrArg pt (inj hw hv (OnePoint.coe_injective e))

/-- The holomorphic part of the chart. -/
theorem chart_read (hS : SideStep) (R : Rest I J A B C T Φ Φc) {D : Chamber} (hD : D ∈ J.disks C true) :
    StripChart (read Φc ∘ D.chart) (N79_1Dlv.image Φc D).U (N79_1Dlv.image Φc D).enter (N79_1Dlv.image Φc D).leave := by
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have hfar := disk_far R hD
  have hlid := disk_lid mJ hD hfar
  have hinj := read_injOn hS R hD
  have hcont : ContinuousOn (read Φc) (closure D.U) := (cont_lid R.closes mJ).mono hlid
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩, h9⟩ := chart_strip hD.2.1
  have him : MapsTo D.chart (closure half) (closure D.U) := fun x hx => chart_image hD.2.1 ⟨x, hx, rfl⟩
  obtain ⟨⟨z0, hz0, e0⟩, -, -⟩ := region_read hS R hD
  have oU : IsOpen (read Φc '' D.U) := by
    have oS : IsOpen (I.strip \ ((I.pieces B true).1.trace ∪ (I.pieces B true).2.trace)) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)).sdiff ((isClosed_trace _).union (isClosed_trace _))
    rw [e0]; exact oS.connectedComponentIn
  have RD := QGrow.read_facts I J Φ R.grown.markI R.grown.markJ R.grown.outer R.grown.reads.1 R.grown.reads.2.1
  have dΦ : DifferentiableOn ℂ Φ J.openStrip := RD.differentiableOn
  refine ⟨⟨⟨⟨h1, ⟨oU, h2.2.image _ (hcont.mono subset_closure)⟩, ?_, hcont.comp h4 fun x hx => subset_closure (h3.mapsTo hx), ?_⟩, hcont.comp h6 him⟩, ?_, ?_⟩,
    hinj.comp h9 him⟩
  · exact BijOn.comp ⟨mapsTo_image _ _, hinj.mono subset_closure, Subset.rfl⟩ h3
  · intro z hz _
    have hzD : D.chart (pt z) ∈ D.U := h3.mapsTo hz
    obtain ⟨w, hw, e⟩ := N79_1RulMov.disk_sub hD hzD
    have hne : D.chart (pt z) ≠ pole := fun h => hfar (h ▸ subset_closure hzD)
    have d1 := h5 z hz hne
    have vw : localCoord D.chart z = w := by show value (D.chart (pt z)) = w; rw [← e]; rfl
    have So : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
    have hw : w ∈ J.openStrip := hw
    have d2 : DifferentiableAt ℂ Φ (localCoord D.chart z) := by rw [vw]; exact dΦ.differentiableAt (So.mem_nhds hw)
    have ev : ∀ᶠ v in 𝓝 z, localCoord (read Φc ∘ D.chart) v = Φ (localCoord D.chart v) := by
      have : ∀ᶠ v in 𝓝 z, localCoord D.chart v ∈ J.openStrip := d1.continuousAt.eventually_mem (by rw [vw]; exact So.mem_nhds hw)
      exact this.mono fun v hv => R.closes.eq hv
    exact (d2.comp z d1).congr_of_eventuallyEq ev
  · show read Φc (D.chart (pt 0)) = read Φc D.enter
    rw [h7]
  · show read Φc (D.chart pole) = read Φc D.leave
    rw [h8]

/-- Points of the joined pieces of `J` are read on the joined pieces of `I`. -/
theorem second_read (R : Rest I J A B C T Φ Φc) (HI : Held I B) (HJ : Held J C) {x : Sph} (hx : x ∈ (J.pieces C true).2.trace) :
    read Φc x ∈ (I.pieces B true).2.trace := by
  have st : ∀ {K : AnnularCut} {X : Curve}, Held K X → (AnnularCut.liftShift X 1).start = pt (((K.driver + fullTurn : ℝ) : ℂ) * Complex.I) := by
    intro K X H
    refine (N53_2Fin.start_map_on (cont_deck 1).continuousOn).trans ?_
    rw [H.start]
    show pt (deck 1 _) = _
    congr 1; unfold deck; push_cast; ring
  have jI := (line_spec I.force (I.driver + fullTurn)).2.1.trans (st HI).symm
  have jJ := (line_spec J.force (J.driver + fullTurn)).2.1.trans (st HJ).symm
  have shift : ∀ {X : Curve} {z : ℂ}, pt z ∈ X.trace → pt (deck 1 z) ∈ (AnnularCut.liftShift X 1).trace := fun {X z} h => by
    rw [shift_trace]; exact ⟨_, h, rfl⟩
  have onB : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → pt (value (B.run u)) ∈ B.trace := fun {u} hu => by rw [← HI.fin u hu]; exact ⟨u, hu, rfl⟩
  show _ ∈ (Curve.join _ _).trace
  rw [N7_3Fin.trace_join jI]
  have hx' : x ∈ (Curve.join _ _).trace := hx
  rw [N7_3Fin.trace_join jJ] at hx'
  rcases hx' with h | h
  · obtain ⟨y, hy, rfl⟩ := (N79_1RulHld.line_trace J.force (J.driver + fullTurn)).1 h
    rw [uIcc_of_ge HJ.high.le] at hy
    show pt (Φc (y * Complex.I)) ∈ _
    rcases (Root79Stays.arm_sets R.grown R.closes).2 y hy with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
    · left
      rw [N79_1RulHld.line_trace, uIcc_of_ge HI.high.le]
      exact ⟨s, hs, by rw [e]⟩
    · right
      obtain ⟨t, ht, htA⟩ := R.pre
      have hT := R.grown.time
      have hTu : T * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hT.1.le hu.1, (mul_le_of_le_one_right hT.1.le hu.2).trans hT.2.le⟩
      have h1 := deck_add 1 (value ((A.part 0 T).run u))
      rw [Int.cast_one, one_mul] at h1
      rw [e, ← h1, N48_3Fin.part_run A ⟨hT.1.le, hT.2.le⟩ hu, ← htA, N48_3Fin.part_run B ht hTu]
      exact shift (onB (unitInterval.mul_mem ht hTu))
  · right
    rw [shift_trace] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := h
    have hz : value (C.run u) ∈ closedStrip J.modulus := by
      have h1 := HJ.lid ⟨u, hu, rfl⟩
      rw [lid_eq J HJ.pos] at h1
      obtain ⟨z, hz, e⟩ := h1
      rw [← e]; exact hz
    have hC : read Φc (C.run u) ∈ B.trace := by
      obtain ⟨T₀, hT₀, e⟩ := R.rest
      have h1 : read Φc (C.run u) ∈ (C.map (read Φc)).trace := by
        rw [N61_3Fin.map_trace ((cont_lid R.closes HJ.pos).mono HJ.lid)]
        exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [← e, N60_4Fin.part_tr B hT₀.1 hT₀.2.le le_rfl] at h1
      exact image_mono (Icc_subset_Icc hT₀.1 le_rfl) h1
    rw [HJ.fin u hu]
    show pt (Φc (deck 1 (value (C.run u)))) ∈ _
    rw [turn_closed R hz]
    exact shift hC

theorem first_read (R : Rest I J A B C T Φ Φc) (HI : Held I B) (HJ : Held J C) {x : Sph} (hx : x ∈ (J.pieces C true).1.trace) :
    read Φc x ∈ (I.pieces B true).1.trace := by
  obtain ⟨θ, hθ, -, e⟩ := bow_read R HI HJ
  obtain ⟨s, hs, rfl⟩ := bow_trace HJ.low HJ.start HJ.fin hx
  have h1 := (bow_clock HI.low.ne' HI.simple HI.start HI.fin HI.base).1 _ (hθ hs)
  show pt (Φc (zig J.force J.driver C s)) ∈ (bow I.force I.driver B).trace
  rw [e s hs, ← h1]
  exact ⟨_, N15_3G1Cut.firstTime_mem _ _, rfl⟩

/-- The first joined piece visits two points of a closed disk in the same order in `I` as in `J`. -/
theorem order_read (R : Rest I J A B C T Φ Φc) (HI : Held I B) (HJ : Held J C) {x y : Sph} (hx : x ∈ (J.pieces C true).1.trace) (hy : y ∈ (J.pieces C true).1.trace)
    (hne : read Φc x ≠ read Φc y) (h : (J.pieces C true).1.firstTime {x} < (J.pieces C true).1.firstTime {y}) :
    (I.pieces B true).1.firstTime {read Φc x} < (I.pieces B true).1.firstTime {read Φc y} := by
  obtain ⟨θ, hθ, θm, e⟩ := bow_read R HI HJ
  obtain ⟨s, hs, rfl⟩ := bow_trace HJ.low HJ.start HJ.fin hx
  obtain ⟨s', hs', rfl⟩ := bow_trace HJ.low HJ.start HJ.fin hy
  obtain ⟨-, mJ⟩ := bow_clock HJ.low.ne' HJ.simple HJ.start HJ.fin HJ.base
  obtain ⟨rI, mI⟩ := bow_clock HI.low.ne' HI.simple HI.start HI.fin HI.base
  have e1 : read Φc (pt (zig J.force J.driver C s)) = pt (zig I.force I.driver B (θ s)) := congrArg pt (e s hs)
  have e2 : read Φc (pt (zig J.force J.driver C s')) = pt (zig I.force I.driver B (θ s')) := congrArg pt (e s' hs')
  rw [e1, e2] at hne ⊢
  have hss : s ≤ s' := by
    by_contra hn
    exact absurd h (not_lt.2 (mJ hs' hs (not_le.1 hn).le))
  refine lt_of_le_of_ne (mI (hθ hs) (hθ hs') (θm hs hs' hss)) fun h1 => hne ?_
  have h1 : (bow I.force I.driver B).firstTime {pt (zig I.force I.driver B (θ s))} = (bow I.force I.driver B).firstTime {pt (zig I.force I.driver B (θ s'))} := h1
  rw [← rI _ (hθ hs), h1, rI _ (hθ hs')]

/-- **`DiskStep` from `SideStep`.** -/
theorem diskStep_of (hS : SideStep) : DiskStep := by
  intro I J A B C T Φ Φc R D hD
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  obtain ⟨GI, hGI⟩ := R.ordI
  obtain ⟨GJ, hGJ⟩ := R.ordJ
  have HI := held_of R.grown.markI R.grown.sepI hGI R.traceI
  have HJ := held_of R.grown.markJ R.grown.sepJ hGJ R.traceJ
  have hfar := disk_far R hD
  have hlid := disk_lid mJ hD hfar
  have hch := chart_read hS R hD
  obtain ⟨hcomp, hgap, hcl⟩ := region_read hS R hD
  obtain ⟨ce, cl⟩ := N79_1Rul.Nea.ends_closure hD.2.1
  have hin : N79_1Dlv.image Φc D ∈ I.disks B true := by
    have he : D.enter ∈ (J.pieces C true).1.trace ∩ (J.pieces C true).2.trace := hD.2.2.2.1
    refine ⟨hcomp, ⟨_, hch⟩, hgap, ⟨first_read R HI HJ he.1, second_read R HI HJ he.2⟩, ?_⟩
    rcases hD.2.2.2.2 with h | ⟨h, h'⟩
    · exact Or.inl ((edge_iff R.closes mJ (hlid cl)).1 h)
    · refine Or.inr ⟨⟨first_read R HI HJ h.1, second_read R HI HJ h.2⟩, order_read R HI HJ he.1 h.1 (fun h1 => ?_) h'⟩
      have h2 := read_injOn hS R hD ce cl h1
      rw [h2] at h'
      exact lt_irrefl _ h'
  refine ⟨hin, hfar, hch, fun h => ⟨hin, ?_⟩, fun h => ⟨hin, (edge_iff R.closes mJ (hlid cl)).1 h.2⟩⟩
  show Disjoint (closure (read Φc '' D.U)) I.oneEdge
  rw [hcl]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ hm
  exact Set.disjoint_left.1 h.2 hx ((edge_iff R.closes mJ (hlid hx)).2 hm)

end IGBlueprint.Lib.N79_1Dmf
