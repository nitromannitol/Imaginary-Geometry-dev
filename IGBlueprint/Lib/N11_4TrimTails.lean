import IGBlueprint.Lib.N11_4TrimCut
import IGBlueprint.Lib.N11_4TrimFar
import IGBlueprint.Lib.N11_4TfgDefs
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 11.4: the tails of the flanks lie behind the cuts

The part of a flank from the end up to its cut lies in the hull: for a flank with a label it is the
part before the last visit of the gate, which is a way of the label, and for a flank without a label
it is a segment of the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2
  IGBlueprint.Lib.N11_4Tfg

/-- A connected part of a simple curve which has the points at the times `t` and `1` has all the
points between them. -/
theorem image_Icc_subset_of_preconnected {b : Curve} (hb : b.Simple) {C : Set Sph}
    (hC : IsPreconnected C) (hCb : C ⊆ b.trace) {t : ℝ} (ht : t ∈ unitInterval)
    (h0 : b.run t ∈ C) (h1 : b.run 1 ∈ C) : b.run '' Icc t 1 ⊆ C := by
  set g : unitInterval → Sph := fun s => b.run s with hg
  have hgc : Continuous g := (N1_2.continuousOn_run b).domRestrict
  have hgi : Function.Injective g := fun u v h => Subtype.ext (hb u.2 v.2 h)
  have hemb : Topology.IsEmbedding g := (hgc.isClosedEmbedding hgi).isEmbedding
  have himg : g '' (g ⁻¹' C) = C := by
    refine image_preimage_eq_of_subset fun p hp => ?_
    obtain ⟨s, hs, e⟩ := hCb hp
    exact ⟨⟨s, hs⟩, e⟩
  have hK : IsPreconnected (g ⁻¹' C) := by
    rw [← hemb.isInducing.isPreconnected_image, himg]
    exact hC
  have hK' : IsPreconnected (((↑) : unitInterval → ℝ) '' (g ⁻¹' C)) :=
    hK.image _ continuous_subtype_val.continuousOn
  rintro _ ⟨s, hs, rfl⟩
  have h1' : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hsub := hK'.Icc_subset (a := t) (b := 1) ⟨⟨t, ht⟩, h0, rfl⟩ ⟨⟨1, h1'⟩, h1, rfl⟩
  obtain ⟨u, hu, e⟩ := hsub hs
  rw [← e]
  exact hu

/-- The cut of a simple curve is its part after the first visit of `Z` seen from the far end. -/
theorem trace_cutTo_simple {c : Curve} (hc : c.Simple) (e : End) (Z : Region) :
    (c.cutTo e Z).trace =
      (e.outward c).rev.run '' Icc ((e.outward c).rev.firstTime Z) 1 := by
  have hb : (e.outward c).rev.Simple := by
    refine N14_1.simple_rev ?_
    unfold End.outward
    split
    · exact hc
    · exact N14_1.simple_rev hc
  show ((e.outward c).rev.after ((e.outward c).rev.through Z)).rev.trace = _
  rw [N14_1.trace_rev_eq, N14_1.after_through_simple hb Z]
  exact N15_1.trace_part _ (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2 le_rfl

/-- The trace of the cut of a simple curve, under a dilation. -/
theorem trace_cutTo_dilation {c : Curve} (hc : c.Simple) (e : End) {Z : Region} (hZ : IsClosed Z)
    {a : ℝ} (ha : 0 < a) :
    ((c.map (dilation a)).cutTo e (dilation a '' Z)).trace =
      dilation a '' (c.cutTo e Z).trace := by
  set g : Sph → Sph := dilation a with hg
  have hgc : Continuous g := N17_2Rev.continuous_dilation ha
  have hgi : Function.Injective g := (N14_2.dilationHomeo ha).injective
  have hrev : ∀ d : Curve, (d.map g).rev = d.rev.map g := fun d =>
    N3_2.rev_map isCompact_univ (subset_univ _) hgc.continuousOn
  have hout : (e.outward (c.map g)).rev = (e.outward c).rev.map g := by
    unfold End.outward
    split
    · exact hrev c
    · rw [hrev c, hrev c.rev]
  have hb : (e.outward c).rev.Simple := by
    refine N14_1.simple_rev ?_
    unfold End.outward
    split
    · exact hc
    · exact N14_1.simple_rev hc
  set b := (e.outward c).rev with hbd
  have hbg : (b.map g).Simple := N6_5.simple_map_dilation hb ha
  have key : ∀ (d : Curve), d.Simple → ∀ W : Set Sph,
      (d.after (d.through W)).trace = (d.trace \ (d.through W).trace) ∪ {(d.through W).finish} := by
    intro d hd W
    have hτ := N15_3G1Cut.firstTime_mem d W
    have h1 : (d.through W).trace = d.run '' Icc 0 (d.firstTime W) :=
      N15_1.trace_part d le_rfl hτ.1 hτ.2
    have h2 : (d.through W).finish = d.run (d.firstTime W) := Lib.N1_1J.part_finish _ _ _
    have h3 : (d.after (d.through W)).trace = d.run '' Icc (d.firstTime W) 1 := by
      rw [N14_1.after_through_simple hd W]
      exact N15_1.trace_part d hτ.1 hτ.2 le_rfl
    have h4 : d.trace = d.run '' Icc 0 1 := rfl
    rw [h1, h2, h3, h4]
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases h : s = d.firstTime W
      · exact Or.inr (by rw [h]; rfl)
      refine Or.inl ⟨⟨s, ⟨hτ.1.trans hs.1, hs.2⟩, rfl⟩, ?_⟩
      rintro ⟨u, hu, e'⟩
      have := hd ⟨hu.1, hu.2.trans hτ.2⟩ ⟨hτ.1.trans hs.1, hs.2⟩ e'
      exact h (le_antisymm (this ▸ hu.2) hs.1)
    · rintro (⟨⟨s, hs, rfl⟩, hn⟩ | h)
      · refine ⟨s, ⟨le_of_lt (lt_of_not_ge fun h => hn ⟨s, ⟨hs.1, h⟩, rfl⟩), hs.2⟩, rfl⟩
      · exact ⟨d.firstTime W, ⟨le_rfl, hτ.2⟩, h.symm⟩
  show ((e.outward (c.map g)).rev.after ((e.outward (c.map g)).rev.through (g '' Z))).rev.trace =
    g '' (b.after (b.through Z)).rev.trace
  rw [hout, N14_1.trace_rev_eq, N14_1.trace_rev_eq, key _ hbg, key _ hb,
    N4_1.through_map_injective hgc hgi hZ b, N30_2Trace.trace_map _ hgc,
    N30_2Trace.trace_map _ hgc, image_union, image_sdiff hgi, image_singleton]
  congr 2
  have h2 : ∀ d : Curve, d.finish = d.run 1 := fun _ => rfl
  have hτ := N15_3G1Cut.firstTime_mem b Z
  have h3 : (b.through Z).finish = b.run (b.firstTime Z) := Lib.N1_1J.part_finish _ _ _
  have h4 : ((b.through Z).map g).finish = g ((b.through Z).finish) := by
    have hm : ((b.through Z).map g).finish ∈ ({g ((b.through Z).finish)} : Set Sph) :=
      mem_singleton_iff.2 (N62_6Fin.finish_map' hgc.continuousOn)
    exact mem_singleton_iff.1 hm
  rw [h4]

/-- The tail of a flank which has a label lies behind the gate. -/
theorem tail_label {J : Junction} {A : ArcLabel} (hB : A.B.valid) {d : ℝ} {c : Curve}
    (hc : halfChord c) (hs : c.Simple)
    (h : Uses A J.e (zoomEnd J.e d c)) :
    (c.cutTo J.e (A.gate J.e d)).trace ⊆ dilation (Real.exp (J.e.sign * d)) ''
      closure (⋃ r ∈ {r | Way A J.e r}, r.trace) := by
  set m : ℝ := Real.exp (J.e.sign * d) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hm1 : (0:ℝ) < Real.exp (-(J.e.sign * d)) := Real.exp_pos _
  set z := zoomEnd J.e d c with hz
  have hz' : z = c.map (dilation (Real.exp (-(J.e.sign * d)))) := rfl
  have hzs : z.Simple := N6_5.simple_map_dilation hs hm1
  have hinv : ∀ p : Sph, dilation (Real.exp (-(J.e.sign * d))) (dilation m p) = p := fun p => by
    rw [dilation_dilation, hm, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show ((((1:ℝ):ℂ) * v : ℂ) : Sph) = (v : Sph)
      rw [Complex.ofReal_one, one_mul]
  have hinv' : ∀ p : Sph, dilation m (dilation (Real.exp (-(J.e.sign * d))) p) = p := fun p => by
    rw [dilation_dilation, hm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show ((((1:ℝ):ℂ) * v : ℂ) : Sph) = (v : Sph)
      rw [Complex.ofReal_one, one_mul]
  have hvc : IsClosed A.B.v := by
    have e : A.B.v = dilation (Real.exp (-(J.e.sign * d))) '' A.gate J.e d := by
      show A.B.v = _ '' (dilation m '' A.B.v)
      rw [image_image]
      simp only [hinv, image_id']
    rw [e]
    exact (N14_2.dilationHomeo hm1).isClosedMap _ (isClosed_gate hB _ _)
  -- the cut in the coordinates of the box
  have himg : (c.cutTo J.e (A.gate J.e d)).trace = dilation m '' (z.cutTo J.e A.B.v).trace := by
    have h1 := trace_cutTo_dilation hs J.e (isClosed_gate hB J.e d) hm1
    have e : dilation (Real.exp (-(J.e.sign * d))) '' A.gate J.e d = A.B.v := by
      show _ '' (dilation m '' A.B.v) = _
      rw [image_image]
      simp only [hinv, image_id']
    rw [e, ← hz'] at h1
    rw [h1, image_image]
    simp only [hinv', image_id']
  rw [himg]
  refine image_mono (Subset.trans ?_ subset_closure)
  obtain ⟨-, -, huse⟩ := h
  set a := J.e.outward z with ha
  have has : a.Simple := by
    rw [ha]
    unfold End.outward
    split
    · exact hzs
    · exact N14_1.simple_rev hzs
  obtain ⟨⟨hext, -, -, hdis⟩, -, hfol⟩ := huse
  have hstart : a.start = J.e.turn (pt 0) := by
    have hz0 : z.start = pt 0 ∧ z.finish = pole := by
      have hfin : ∀ y : Curve, (y.map (dilation (Real.exp (-(J.e.sign * d))))).finish =
          dilation (Real.exp (-(J.e.sign * d))) y.finish := fun y =>
        N62_6Fin.finish_map' (N17_2Rev.continuous_dilation hm1).continuousOn
      constructor
      · rw [hz', N62_6Fin.start_map' (N17_2Rev.continuous_dilation hm1).continuousOn, hc.1]
        show ((((Real.exp (-(J.e.sign * d)) : ℝ) : ℂ) * 0 : ℂ) : Sph) = ((0 : ℂ) : Sph)
        rw [mul_zero]
      · rw [hz', hfin, hc.2.1]
        rfl
    rw [ha]
    unfold End.outward End.turn
    split
    · exact hz0.1
    · show z.rev.start = exchange (pt 0)
      rw [N6_3.exchange_zero]
      exact (Lib.N1_1J.part_start z 1 0).trans hz0.2
  have hvh : A.B.v ⊆ half := by
    refine Subset.trans ?_ hB.2.2
    exact image_mono fun z hz => hz.1
  have hτ0 : 0 < a.firstTime A.B.w := by
    refine lt_of_le_of_ne (N15_3G1Cut.firstTime_mem a A.B.w).1 fun h => ?_
    have h1 : (A.B.toV a).finish ∈ ((a.through A.B.w).rev).trace := by
      have hex : ∃ c', ∃ t ∈ unitInterval,
          (a.through A.B.w).rev.part 0 t = (A.B.crossing a).rev ∧
          (a.through A.B.w).rev.part t 1 = c' := by
        refine ⟨_, _, N15_3G1Cut.firstTime_mem (a.through A.B.w).rev A.B.v, ?_, rfl⟩
        show _ = ((a.through A.B.w).rev.through A.B.v).rev.rev
        rw [N14_1.rev_rev_curve]
        rfl
      obtain ⟨t, ht, -, e2⟩ := Classical.epsilon_spec hex
      have e : A.B.toV a = ((a.through A.B.w).rev.part t 1).rev := congrArg Curve.rev e2.symm
      have h2 : (A.B.toV a).finish ∈ (A.B.toV a).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [e] at h2 ⊢
      rw [N14_1.trace_rev_eq, N15_1.trace_part _ ht.1 ht.2 le_rfl] at h2
      obtain ⟨u, hu, e'⟩ := h2
      rw [← e']
      exact ⟨u, ⟨ht.1.trans hu.1, hu.2⟩, rfl⟩
    have h3 : ((a.through A.B.w).rev).trace = {a.start} := by
      rw [N14_1.trace_rev_eq]
      show (a.part 0 (a.firstTime A.B.w)).trace = _
      rw [← h, N15_1.trace_part a le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      rfl
    rw [h3, mem_singleton_iff, hstart] at h1
    have h4 := hvh (h1 ▸ hext.1)
    refine absurd h4 ?_
    cases J.e
    · exact N15_6P.realPt_not_half 0
    · show exchange (pt 0) ∉ half
      rw [N6_3.exchange_zero]
      exact N15_3Acc.pole_mem_compl_half
  -- the two pieces
  set r := (a.through A.B.w).rev with hr
  have hrs : r.Simple := by
    refine N14_1.simple_rev ?_
    exact N4_5B.simple_part has le_rfl hτ0 (N15_3G1Cut.firstTime_mem a A.B.w).2
  set τ := a.firstTime A.B.w with hτd
  have hτ : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem a A.B.w
  set σ := r.firstTime A.B.v with hσd
  have hσ : σ ∈ unitInterval := N15_3G1Cut.firstTime_mem r A.B.v
  have etoV : A.B.toV a = (r.part σ 1).rev := by
    show ((a.through A.B.w).rev.after ((a.through A.B.w).rev.through A.B.v).rev.rev).rev = _
    rw [N14_1.rev_rev_curve, N14_1.after_through_simple hrs A.B.v]
  have trr : (r.part σ 1).trace = r.run '' Icc σ 1 := N15_1.trace_part r hσ.1 hσ.2 le_rfl
  have trV : (A.B.toV a).trace = r.run '' Icc σ 1 := by
    rw [etoV, N14_1.trace_rev_eq, trr]
  have trW : r.trace = a.run '' Icc 0 τ := by
    rw [hr, N14_1.trace_rev_eq]
    exact N15_1.trace_part a le_rfl hτ.1 hτ.2
  have trF : (A.B.fromW a).trace = a.run '' Icc τ 1 := by
    show (a.after (a.through A.B.w)).trace = _
    rw [N14_1.after_through_simple has A.B.w]
    exact N15_1.trace_part a hτ.1 hτ.2 le_rfl
  have hrfin : r.run 1 = a.start := by
    show r.finish = a.start
    rw [hr]
    exact (Lib.N1_1J.part_finish _ 1 0).trans (Lib.N1_1J.part_start a 0 τ)
  -- the last visit of `v`
  set b := a.rev with hbd
  have hbs : b.Simple := N14_1.simple_rev has
  set p := b.run (b.firstTime A.B.v) with hp
  have hbt : b.trace = a.trace := N14_1.trace_rev_eq a
  have hav : (a.trace ∩ A.B.v).Nonempty := by
    obtain ⟨q, hq, hqv⟩ : ((A.B.toV a).trace ∩ A.B.v).Nonempty :=
      ⟨(A.B.toV a).finish, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hext.1⟩
    rw [trV] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    have : r.run u ∈ r.trace := ⟨u, ⟨hσ.1.trans hu.1, hu.2⟩, rfl⟩
    rw [trW] at this
    obtain ⟨v, hv, e⟩ := this
    exact ⟨r.run u, ⟨v, ⟨hv.1, hv.2.trans hτ.2⟩, e⟩, hqv⟩
  have hpv : p ∈ A.B.v := run_firstTime_closed hvc (hbt ▸ hav)
  have hpa : p ∈ a.trace := hbt ▸ ⟨_, N15_3G1Cut.firstTime_mem b A.B.v, rfl⟩
  have hpr : p ∈ r.trace := by
    obtain ⟨u, hu, e⟩ := hpa
    rcases le_total u τ with h | h
    · rw [trW]
      exact ⟨u, ⟨hu.1, h⟩, e⟩
    · refine absurd hpv (disjoint_left.1 hdis ?_)
      rw [trF]
      exact ⟨u, ⟨h, hu.2⟩, e⟩
  have hpV : p ∈ (A.B.toV a).trace := by
    rw [trV]
    obtain ⟨u, hu, e⟩ := hpr
    refine ⟨u, ⟨?_, hu.2⟩, e⟩
    have hle : σ ≤ u := by
      show sInf (insert 1 {t ∈ unitInterval | r.run t ∈ A.B.v}) ≤ u
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, ?_⟩)
      · rintro t (rfl | ht)
        · exact zero_le_one
        · exact ht.1.1
      · rw [e]
        exact hpv
    exact hle
  have h1V : b.run 1 ∈ (A.B.toV a).trace := by
    have : b.run 1 = a.start := by
      show b.finish = a.start
      exact Lib.N1_1J.part_finish _ 1 0
    rw [this, trV, ← hrfin]
    exact ⟨1, ⟨hσ.2, le_rfl⟩, rfl⟩
  have hVa : (A.B.toV a).trace ⊆ b.trace := by
    rw [trV, hbt]
    rintro _ ⟨u, hu, rfl⟩
    have : r.run u ∈ r.trace := ⟨u, ⟨hσ.1.trans hu.1, hu.2⟩, rfl⟩
    rw [trW] at this
    obtain ⟨v, hv, e⟩ := this
    exact ⟨v, ⟨hv.1, hv.2.trans hτ.2⟩, e⟩
  have htail : (z.cutTo J.e A.B.v).trace ⊆ (A.B.toV a).trace := by
    rw [trace_cutTo_simple hzs]
    refine image_Icc_subset_of_preconnected hbs ?_ hVa (N15_3G1Cut.firstTime_mem b A.B.v)
      hpV h1V
    exact (isPreconnected_Icc.image _ (N1_2.continuousOn_run _ |>.mono Subset.rfl))
  -- the piece before the last visit is a way
  have hway : Way A J.e (A.B.toV a).rev := by
    have hzc : a.trace ⊆ closure half := by
      have e : a.trace = z.trace := by
        rw [ha]
        unfold End.outward
        split
        · rfl
        · exact N14_1.trace_rev_eq z
      rw [e, hz', N30_2Trace.trace_map _ (N17_2Rev.continuous_dilation hm1)]
      rintro _ ⟨q, hq, rfl⟩
      have := image_closure_subset_closure_image (N17_2Rev.continuous_dilation hm1)
        (mem_image_of_mem _ (hc.2.2 hq) :
          dilation (Real.exp (-(J.e.sign * d))) q ∈
            dilation (Real.exp (-(J.e.sign * d))) '' closure half)
      refine closure_mono ?_ this
      rintro _ ⟨w, hw, rfl⟩
      exact (dilation_exp_mem_half _ _).2 hw
    refine ⟨?_, ?_, ?_, hfol, ?_⟩
    · rw [N14_1.trace_rev_eq]
      exact hVa.trans (hbt ▸ hzc)
    · have : (A.B.toV a).rev.start = r.run σ := by
        rw [etoV, N14_1.rev_rev_curve]
        exact Lib.N1_1J.part_start r σ 1
      rw [this]
      exact run_firstTime_closed hvc ⟨p, hpr, hpv⟩
    · have : (A.B.toV a).rev.finish = a.start := by
        rw [etoV, N14_1.rev_rev_curve, ← hrfin]
        exact Lib.N1_1J.part_finish r σ 1
      rw [this, hstart]
    · rw [N14_1.rev_rev_curve]
      exact hext
  refine htail.trans ?_
  rw [← N14_1.trace_rev_eq]
  exact subset_biUnion_of_mem (u := fun r : Curve => r.trace) hway

end IGBlueprint.Lib.N11_4
