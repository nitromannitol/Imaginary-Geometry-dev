import IGBlueprint.Lib.N19_1RepPass
import IGBlueprint.Lib.N19_1RepArc
import IGBlueprint.Lib.N19_1RepMove

/-!
# Node 19.1, repaired: the split divides the half-plane and is traversed

`split_divides`: the image of the arc under `phy s |x|` divides the half-plane at `x`. `split_traversed`: the image of
the curve traverses the pieces in the listed order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_3Fin (pos gap_ends pos_real pos_pole chart_spec)
open IGBlueprint.Lib.N17_1Fin (land_of gap_half)

attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {A p q : Curve} {a : ℝ} (ha : 0 < a) {s : Side} {w v : Word} {x : ℝ}

/-! ### Chambers under the physical coordinate -/

theorem marked_image {C : Chamber} (h : C.marked) (hU : C.U ⊆ half) : (C.image (phy s a ha)).marked := by
  have hf := chart_spec h
  have hp0 : StripChart ((mob0 ha).homeo ∘ C.chart) ((mob0 ha).homeo '' C.U) ((mob0 ha).homeo C.enter)
      ((mob0 ha).homeo C.leave) :=
    ⟨⟨(mob0 ha).post hU hf.1.1, congrArg _ hf.1.2.1, congrArg _ hf.1.2.2⟩,
      (mob0 ha).homeo.injective.comp_injOn hf.2⟩
  cases s
  · exact ⟨_, hp0⟩
  · have hpU : pole ∉ (mob0 ha).homeo '' C.U := by
      rintro ⟨z, hz, he⟩
      exact N17_2Comp.pole_not_mem_half (he ▸ (mob0 ha).half.mapsTo (hU hz))
    have h1 := N15_8Fin.strip_mirror hp0 hpU
    have e : mirror '' ((mob0 ha).homeo '' C.U) = phy .right a ha '' C.U := by rw [image_image]; rfl
    rw [e] at h1
    exact ⟨_, h1⟩

theorem cells_half {C : Chamber} (hC : C ∈ cells A) (g : Geo A p) : C.U ⊆ half := by
  rcases hC with rfl | hC
  · exact (comp_closed (dom_comp g.land)).1.trans sdiff_subset
  · exact gap_half hC

theorem cells_marked (h : Fit A p q) {C : Chamber} (hC : C ∈ cells A) : C.marked := by
  rcases hC with rfl | hC
  · exact h.mark
  · exact hC.1

theorem image_comp_half {U : Region} (hU : IsComp (half \ A.trace) U) :
    IsComp (half \ (A.map (phy s a ha)).trace) (phy s a ha '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  refine ⟨phy s a ha z, ⟨(phy_half ha z).2 hz.1, ?_⟩, ?_⟩
  · rw [N6_3Fin.map_trace_of (phy s a ha).continuous]
    rintro ⟨u, hu, he⟩
    exact hz.2 ((phy s a ha).injective he ▸ hu)
  · rw [(phy s a ha).image_connectedComponentIn hz, image_sdiff (phy s a ha).injective, phy_image,
      N6_3Fin.map_trace_of (phy s a ha).continuous]

theorem comp_of_image {V : Region} (hV : IsComp (half \ (A.map (phy s a ha)).trace) V) :
    ∃ U, IsComp (half \ A.trace) U ∧ V = phy s a ha '' U := by
  obtain ⟨z, hz, rfl⟩ := hV
  have e : phy s a ha '' (half \ A.trace) = half \ (A.map (phy s a ha)).trace := by
    rw [image_sdiff (phy s a ha).injective, phy_image, N6_3Fin.map_trace_of (phy s a ha).continuous]
  rw [← e] at hz ⊢
  obtain ⟨u, hu, rfl⟩ := hz
  exact ⟨_, ⟨u, hu, rfl⟩, ((phy s a ha).image_connectedComponentIn hu).symm⟩

theorem split_pieces (h : Geo A p) (S : SphereMap) : (split S A).pieces = (fun C : Chamber => C.image S) '' cells A := by
  ext D
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, cel_mem h (of_decide_eq_true hn), rfl⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨n, hn, rfl⟩ := exists_cel h hC
    exact ⟨n, decide_eq_true hn, rfl⟩

theorem split_valid (h : Fit A p q) : (split (phy s a ha) A).order.valid := by
  refine ⟨fun n hn => ?_, fun n hn m hm hne => ?_⟩
  · have hn : Act A n := of_decide_eq_true hn
    have hC := cel_mem h.geo hn
    refine ⟨marked_image ha (cells_marked h hC) (cells_half hC h.geo), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (phy_half ha z).2 (cells_half hC h.geo hz)
  · have hn : Act A n := of_decide_eq_true hn
    have hm : Act A m := of_decide_eq_true hm
    show Disjoint (phy s a ha '' (cel A n).U) (phy s a ha '' (cel A m).U)
    rw [disjoint_image_iff (phy s a ha).injective]
    by_contra hd
    have h1 := comp_eq (cells_comp h.geo (cel_mem h.geo hn)) (cells_comp h.geo (cel_mem h.geo hm))
      (not_disjoint_iff_nonempty_inter.1 hd)
    exact hne (cel_inj hn hm (cells_inj h.geo (cel_mem h.geo hn) (cel_mem h.geo hm) h1))

/-! ### The split at a point of a nonnegative word -/

/-- An arc that avoids the ray has one gap. -/
theorem gaps_single (h : Fit A p q) (hpos : ∀ y > 0, realPt y ∉ A.trace) : ∃ C, gaps A = {C} := by
  have g := h.geo
  obtain ⟨y, hy, hf, hL⟩ := land_of g.land
  have key : ∀ C ∈ gaps A, realPt 1 ∈ closure C.U := fun C hC => by
    obtain ⟨h1, h2, h3⟩ := gap_ends hC
    have hend : ∀ z ∈ (escaping A).trace, z ∈ (alongRay .right).trace → z = pt 0 ∨ z = pole := by
      intro z hz hr
      obtain ⟨t, rfl⟩ := ray_emb hr
      by_cases ht : t = ⊤
      · right; unfold emb; rw [ite_eq_left ht]
      · left
        have e : emb t = realPt t.toReal := by unfold emb; rw [ite_eq_right ht]
        rw [e] at hz ⊢
        rw [esc_trace hL] at hz
        rcases hz with hz | hz | ⟨r, hr, he⟩
        · rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | h0
          · rw [← h0]; rfl
          · exact absurd hz (hpos _ h0)
        · exact absurd hz (OnePoint.coe_ne_infty _)
        · have := N9_8.realPt_injective he
          have hr : r ≤ y := hr
          have := ENNReal.toReal_nonneg (a := t)
          linarith
    have p0 : pos (pt 0) = -(1 / 2) := by
      rw [show pt 0 = realPt 0 from rfl, pos_real]; norm_num
    refine ((gap_reach g hC one_pos).2 ?_).2
    rw [pos_real]
    rcases hend _ hC.2.2.1.1 h2 with e | e <;> rcases hend _ hC.2.2.1.2.1 h1 with e' | e' <;>
      rw [e, e'] at h3 ⊢ <;> simp only [p0, pos_pole] at h3 ⊢ <;>
      first | exact (lt_irrefl _ h3).elim | (constructor <;> norm_num; done) | (exfalso; norm_num at h3; done)
  obtain ⟨C, hC, -⟩ := g.order.2.2.2.2.2.2.2.1.2.2 0 1 le_rfl one_pos le_rfl
  refine ⟨C, Subset.antisymm (fun D hD => ?_) (singleton_subset_iff.2 hC)⟩
  obtain ⟨N, hN, hm, hs⟩ := near_real (gap_comp g.land hC) (hpos 1 one_pos) (key C hC)
  obtain ⟨N', hN', hm', hs'⟩ := near_real (gap_comp g.land hD) (hpos 1 one_pos) (key D hD)
  obtain ⟨z, hz, hzh⟩ := mem_closure_iff.1 (N9_8.realPt_mem_closure_half 1) _ (hN.inter hN') ⟨hm, hm'⟩
  exact cells_inj g (Or.inr hD) (Or.inr hC)
    (comp_eq (gap_comp g.land hD) (gap_comp g.land hC) ⟨z, hs' ⟨hz.2, hzh⟩, hs ⟨hz.1, hzh⟩⟩)

/-! ### The arc in the physical coordinate -/

theorem phy_ray {r : ℝ} (hr : 0 ≤ r) : phy s a ha (realPt r) ∈ s.physicalRay := by
  rw [phy_real ha (by linarith)]
  refine ⟨_, ?_, rfl⟩
  show 0 < s.sign * (-s.sign * (a * und r))
  have h1 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have h2 : 0 < a * (r + 1)⁻¹ := mul_pos ha (inv_pos.2 (by linarith))
  have h3 : s.sign * (-s.sign * (a * und r)) = (s.sign * s.sign) * (a * (r + 1)⁻¹) := by unfold und; ring
  rw [h3, h1, one_mul]; exact h2

theorem phy_opp {r : ℝ} (hr : r < -1) : phy s a ha (realPt r) ∈ s.opp.physicalRay := by
  rw [phy_real ha (by linarith)]
  refine ⟨_, ?_, rfl⟩
  show 0 < s.opp.sign * (-s.sign * (a * und r))
  have h1 : s.opp.sign * s.sign = -1 := by cases s <;> norm_num [Side.sign, Side.opp]
  have h2 : a * (r + 1)⁻¹ < 0 := mul_neg_of_pos_of_neg ha (inv_lt_zero.2 (by linarith))
  have h3 : s.opp.sign * (-s.sign * (a * und r)) = (s.opp.sign * s.sign) * (a * (r + 1)⁻¹) := by unfold und; ring
  rw [h3, h1]; linarith

theorem phy_zero : phy s a ha (pt 0) = realPt (s.sign * a) := by
  rw [show pt 0 = realPt 0 from rfl, phy_real ha (by norm_num)]
  congr 1
  unfold und; ring

theorem ray_eq (hx : x ∈ s.ray) : s.sign * |x| = x := by
  have hx : 0 < s.sign * x := hx
  cases s
  · have : 0 < (-1 : ℝ) * x := hx
    show (-1 : ℝ) * |x| = x
    rw [abs_of_neg (by linarith)]; ring
  · have : 0 < (1 : ℝ) * x := hx
    show (1 : ℝ) * |x| = x
    rw [abs_of_pos (by linarith)]; ring

/-- **The split divides the half-plane.** -/
theorem split_divides (hx : x ∈ s.ray) (hax : a = |x|) (h : Fit A p q) (hA : ArcOK v A) (hv : w.nonneg → v.nonneg) :
    (split (phy s a ha) A).divides w x s := by
  have g := h.geo
  have hS := (phy s a ha).continuous
  have hL := lands_of g.land
  obtain ⟨y, hy, hf⟩ := hL.finish
  have hy : y < -1 := hy
  have hsimple : (A.map (phy s a ha)).Simple :=
    N9_3Fin.simple_map' (N37_3.isCompact_trace A) hL.simple subset_rfl hS.continuousOn (phy s a ha).injective.injOn
  have hstart : (A.map (phy s a ha)).start = realPt x := by
    rw [N6_3Fin.map_start_of hS, hL.start, phy_zero, hax, ray_eq hx]
  have hfin : (A.map (phy s a ha)).finish ∈ s.opp.physicalRay := by
    rw [N6_3Fin.map_finish_of hS, ← hf]; exact phy_opp ha hy
  have hopen : ∀ z ∈ (A.map (phy s a ha)).openTrace, z ∈ half ∨ ∃ r > 0, realPt r ∈ A.trace ∧ z = phy s a ha (realPt r) := by
    intro z hz
    rw [N9_3Fin.openTrace_simple hsimple, N6_3Fin.map_trace_of hS] at hz
    obtain ⟨⟨u, ⟨t, ht, rfl⟩, rfl⟩, hne⟩ := hz
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact hne (Or.inr (by rw [N6_3Fin.map_finish_of hS]; rfl))
    rcases hL.before ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩, rfl⟩ with h1 | ⟨r, hr, he⟩
    · exact Or.inl ((phy_half ha _).2 h1)
    · right
      have hr : 0 ≤ r := hr
      refine ⟨r, lt_of_le_of_ne hr ?_, he ▸ N9_8.run_mem_trace A t, by rw [he]⟩
      rintro rfl
      refine hne (Or.inl ?_)
      rw [N6_3Fin.map_start_of hS, hL.start, ← he]; rfl
  refine ⟨hsimple, hstart, hfin, fun z hz => ?_, split_valid ha h, ?_, fun hn => ⟨⟨hsimple, fun z hz => ?_, ?_, ?_⟩, ?_⟩⟩
  · rcases hopen z hz with h1 | ⟨r, hr, -, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (phy_ray ha hr.le)
  · rw [split_pieces g]
    ext V
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      exact image_comp_half ha (cells_comp g hC)
    · intro hV
      obtain ⟨U, hU, rfl⟩ := comp_of_image ha hV
      rcases comp_cases g hU with rfl | ⟨C, hC, rfl⟩
      · exact ⟨_, ⟨fc A, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨_, ⟨C, Or.inr hC, rfl⟩, rfl⟩
  · rcases hopen z hz with h1 | ⟨r, hr, hm, -⟩
    · exact h1
    · exact absurd hm (hA.pos (hv hn) r hr)
  · show (A.map (phy s a ha)).start ∈ _
    rw [hstart]; exact ray_frontier ⟨x, hx, rfl⟩
  · exact ray_frontier hfin
  · obtain ⟨C, hC⟩ := gaps_single h (hA.pos (hv hn))
    have hne : fc A ≠ C := fun he => fc_notMem g (by rw [hC]; exact he)
    have hi : InjOn (fun C : Chamber => C.image (phy s a ha)) (cells A) := fun C hC D hD he =>
      cells_inj g hC hD ((phy s a ha).injective.image_injective (congrArg Chamber.U he))
    rw [split_pieces g, hi.encard_image, cells, hC]
    exact encard_pair hne

/-! ### The traversal -/

/-- **The curve traverses the pieces.** -/
theorem split_traversed (h : Fit A p q) :
    (split (phy s a ha) A).traversed ((p.join q).map (phy s a ha)) := by
  set S := phy s a ha with hS
  set c := (p.join q).map S with hc
  have hstart : (A.map S).start = S (pt 0) := by
    rw [N6_3Fin.map_start_of S.continuous, (lands_of h.geo.land).start]
  have hmem : S (pt 0) ∈ c.trace := by
    rw [hc, N6_3Fin.map_trace_of S.continuous, N7_3Fin.trace_join h.join]
    exact mem_image_of_mem _ (Or.inr ⟨0, i0, h.meet.start⟩)
  obtain ⟨l, o, t⟩ := h.passes S
  have hcut : (split S A).cutTime c = c.firstTime {S (pt 0)} := by
    show c.firstTime {(A.map S).start} = _; rw [hstart]
  have hu : ∀ {n}, n ∈ (split S A).order.used → Act A n := fun hn => of_decide_eq_true hn
  refine ⟨by rw [show (split S A).arc.start = S (pt 0) from hstart]; exact hmem, ⟨split_valid ha h, fun n hn => ?_,
    fun n hn m hm hne => ⟨l.data.2.1 n (hu hn) m (hu hm) hne, ?_⟩, fun x y h0 hxy h1 => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨d1, d2, d3⟩ := l.data.1 n (hu hn)
    have e := N15_1.trace_part c d1 d2.le d3
    refine ⟨d1, d2, d3, ?_, l.enter n (hu hn), l.leave n (hu hn), ?_, ?_⟩
    · rw [hcut]
      by_cases hf : Ft A n
      · exact Or.inr ((t n (hu hn)).2 hf)
      · exact Or.inl ((t n (hu hn)).1 hf)
    · exact e.trans_subset (l.inside n (hu hn))
    · exact (l.rim n (hu hn)).trans e.symm.subset
  · exact decide_eq_true_iff.trans (o n (hu hn) m (hu hm) hne).symm
  · obtain ⟨n, hn, hz⟩ := l.data.2.2 x y h0 hxy h1
    exact ⟨n, decide_eq_true hn, hz⟩
  · rw [hcut]
    refine decide_eq_true_iff.trans ⟨(t n (hu hn)).1, fun hl hf => ?_⟩
    have d2 := (l.data.1 n (hu hn)).2.1
    exact absurd (((t n (hu hn)).2 hf).trans_lt d2) (not_lt.2 hl)

end IGBlueprint.Lib.N19_1Rep
