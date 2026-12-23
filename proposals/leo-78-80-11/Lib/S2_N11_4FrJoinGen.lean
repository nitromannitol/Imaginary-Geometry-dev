import IGBlueprint.Lib.S2_N11_4FreRoot
import IGBlueprint.Lib.S2_N11_4FrDRoot
import IGBlueprint.Lib.S2_N11_4FrGRoot
import IGBlueprint.Lib.S2_N11_4FrVPair
import IGBlueprint.Lib.S2_N11_4FrC
import IGBlueprint.Lib.S2_N11_4FrCLft

/-!
# Node 11.4: the walk-free model with any clause for the room after a rear segment

`Tube.beyond` for a word with marks says something about an unspecified number (`N11_4FrWJunk`: the driver of a stage may
jump). So the last clause of the model, `RearRoomStep` and `openRoute` are given here with a parameter `Rt` in its place. The
only property used is `Shrinks`. `Rt = Tube.beyond` gives back the statements as they are written.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

variable (Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop)

/-- `Rt` holds for a smaller `δ`. -/
def Shrinks : Prop := ∀ (T : Tube) (d : ChordData) (r : Side → ℝ) (δ δ' : ℝ) (c : Curve),
  Rt T d r δ c → δ' ≤ δ → Rt T d r δ' c

theorem shrinks_beyond : Shrinks Tube.beyond := fun _ _ _ _ _ _ h hd => beyond_anti h hd

/-- `FreeModelW` with `Rt`. -/
def FreeModelR (J : Junction) (r : Side → ℝ) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (a : ChordData) (core : SphereMap) (gate : Fin 1 → Gate),
      let F := (J.box .free).F
      let Q : Partition 1 := ⟨a, core, gate⟩
      let W := J.e.near (-(20 * J.L))
      (Partition.validW Q N B δ ∧
        a.launch = F.point ∧
        F.changes a r δ ∧
        (∀ c, F.front c → a.launch = c.start → F.small.beyond a (fun _ => 0) δ c) ∧
        (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
          E.before.d = a.reverse ∧ E.alt.d = F.fixed ∧ E.shieldsAll F.rear) ∧
        ((∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
          ∀ c ∈ F.K, ∀ u, F.rear u → F.segment u = c →
            Rt (J.box .free).X.longer a.reverse (r ∘ Side.opp) δ u) ∧
        (∀ i, |level (a.f (gate i rCenter))| ≤ H)) ∧
      (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ a.region ∧ a.f pole ∈ K ∧
        (∃ q ∈ fitDom Q, a.f q ∈ half) ∧
        (∀ q ∈ fitDom Q, a.f q ∈ W) ∧
        (∀ q ∈ fitDom Q, a.f q ∈ K → a.f q ∉ half ∧ IsPreconnected (K \ {a.f q}))) ∧
      (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
        a.f (realPt y) ∉ closure (departSide J.e s.opp).physicalRay ∧
        a.f (realPt y) ≠ J.e.turn (pt 0) ∧ a.f (realPt y) ≠ J.e.turn pole ∧
        a.w.cum s |y| = r s) ∧
      (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
        ∃ d < 20 * J.L, a.f '' (gate i '' transverse) ⊆ J.e.near (-d) ∧
          ∃ T : Set Sph, IsPreconnected T ∧ T ⊆ half ∩ W ∧ a.f (gate i (1 + rCenter)) ∈ T ∧
            Disjoint T (a.f '' (gate i '' transverse)) ∧ ∃ y ∈ T, y ∉ closure (J.e.near (-d))) ∧
      (∀ c : Curve, F.front c → c.trace ⊆ closure half → c.start = J.e.turn (pt 0) →
        c.trace ⊆ W) ∧
      (∀ c : Curve, F.front c → c.trace ⊆ W ∩ closure half → c.start = J.e.turn (pt 0) →
        c.Simple → ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
          c'.map a.f = c) ∧
      (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → F.front (c.map a.f) →
        c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded)

/-- `RearRoomStep` with `Rt`. -/
def RearRoomR : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
      (J.box .free).F.segment u = c →
      Rt (J.box .free).X.longer a.reverse (r ∘ Side.opp) δ u

theorem rearRoomR_beyond : RearRoomR Tube.beyond ↔ RearRoomStep := Iff.rfl

variable {Rt}

/-- A weaker clause is enough for a weaker statement. -/
theorem RearRoomR.mono {Rt' : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop}
    (h : RearRoomR Rt) (hi : ∀ {T d r δ c}, Rt T d r δ c → Rt' T d r δ c) : RearRoomR Rt' :=
  fun J hJ r₀ K₁ U S D r a b ℓ C hs => by
    obtain ⟨δ, hδ, h1⟩ := h J hJ r₀ K₁ U S D r a b ℓ C hs
    exact ⟨δ, hδ, fun c hc u hu hu' => hi (h1 c hc u hu hu')⟩

/-- `freeModelW` with `Rt`; the same proof. -/
theorem freeModelR (hRt : Shrinks Rt) (P1 : DomainStep) (P2 : ChartStep) (P3 : GateStep) (P3' : LiftStep) (P3'' : MarkStep)
    (P4 : ReverseStep) (P5 : FrontRoomStep) (P6 : RearRoomR Rt) (J : Junction) (hJ : J.OK)
    (hU : ∃ c, Uses (J.box .free).X J.e c) (r : Side → ℝ) (hr : ∀ s, -2 < r s) : FreeModelR Rt J r := by
  obtain ⟨r₀, K₁, U, S, D⟩ := P1 J hJ hU
  obtain ⟨a, b, ℓ, C⟩ := P2 J hJ r₀ K₁ U S D r hr
  have hℓ : ∀ s, 0 < ℓ s := fun s => (C.short s).1
  obtain ⟨core, gate, δ₁, hδ₁, hQ, hT1, hT2, hfit, hpo, hcap, Z, hZh, hZc, hZg, hZd, hZe⟩ :=
    P3 a C.good ℓ hℓ (marks_far C) _ (hull_compact D C) (hull_seg D C)
  obtain ⟨δ₂, hδ₂, hmark⟩ := P3'' J hJ r₀ K₁ U S D r a b ℓ C
  obtain ⟨N₃, B₃, δ₃, H₃, hδ₃, E, hE, hEb, hEr, hEf, hEs⟩ := P4 J hJ r₀ K₁ U S D r a b ℓ C
  obtain ⟨δ₄, hδ₄, hfront⟩ := P5 J hJ r₀ K₁ U S D r a b ℓ C
  obtain ⟨δ₅, hδ₅, hrear⟩ : ∃ δ : ℝ, 0 < δ ∧
      ((∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
        ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u → (J.box .free).F.segment u = c →
          Rt (J.box .free).X.longer a.reverse (r ∘ Side.opp) δ u) := by
    by_cases h : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c
    · obtain ⟨δ, hδ, h1⟩ := P6 J hJ r₀ K₁ U S D r a b ℓ C h
      exact ⟨δ, hδ, fun _ => h1⟩
    · exact ⟨1, one_pos, fun k => absurd k h⟩
  obtain ⟨N₀, B₀, hB₀, hbd⟩ := exists_bounded a
  have hb : ∀ s, 0 < b s := fun s => (hℓ s).trans (C.short s).2
  -- the constants
  obtain ⟨δ₆, hδ₆, hb1, hb2⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ s, δ ≤ b s) ∧ ∀ s, δ ≤ (b s)⁻¹ := by
    refine ⟨min (min (b .left) (b .right)) (min (b .left)⁻¹ (b .right)⁻¹),
      lt_min (lt_min (hb _) (hb _)) (lt_min (inv_pos.2 (hb _)) (inv_pos.2 (hb _))), fun s => ?_, fun s => ?_⟩
    · refine (min_le_left _ _).trans ?_
      cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
    · refine (min_le_right _ _).trans ?_
      cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5, d6⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ δ₅ ∧ δ ≤ δ₆ := by
    refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ δ₆)))), ?_, ?_⟩
    · simp only [lt_min_iff]; exact ⟨hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆⟩
    · have h := le_refl (min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ δ₆)))))
      simp only [le_min_iff] at h ⊢
      exact h
  set N := max N₀ N₃ with hN
  set B := max B₀ B₃ with hB
  set H := max 1 (max H₃ |level (a.f (gate 0 rCenter))|) with hH
  set Q : Partition 1 := ⟨a, core, gate⟩ with hQd
  have hv : Partition.validW Q N B δ :=
    validW_anti (hQ N B (bounded_mono hbd (le_max_left _ _) (le_max_left _ _))) d1
  have hfc : fitDom Q ⊆ closure half := fitDom_subset_closure hv
  have hreg : a.region ⊆ half := C.good.2.2
  have hcl : ∀ u ∈ closure half, a.f u ∈ closure half := fun u hu =>
    closure_mono (show a.f '' half ⊆ half from hreg) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))
  have hoff : ∀ q ∈ fitDom Q, a.f q ∉ K₁ := fun q hq => chart_off D C (hfit hq)
  have hho : IsOpen half := N17_2Far.isOpen_half
  have hcen : gate 0 rCenter ∈ half := (hv.2.2.1 0).2.2.1 (by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [rCenter])
  have hcenD : gate 0 rCenter ∈ fitDom Q := Or.inr (mem_iUnion.2 ⟨0, mem_image_of_mem _ (by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [rCenter])⟩)
  have hSw : S ⊆ J.e.near (-(20 * J.L)) := fun p hp =>
    win_sub hJ (off_cut_win D fun k => disjoint_left.1 D.hull_off hp k)
  refine ⟨N, B, δ, H, hB₀.trans_le (le_max_left _ _), hδ, one_pos.trans_le (le_max_left _ _), a, core, gate,
    ⟨hv, C.launch, ⟨C.goal, b, fun s => ⟨⟨d6.trans (hb1 s), ?_⟩, C.word s⟩, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_inv_comm₀ hδ (hb s)).1 (d6.trans (hb2 s))
  · intro c hc hs z hz hz' s
    exact (hmark c hc hs hz hz' s).mono_right fun y hy => lt_of_lt_of_le hy d2
  · exact fun c hc h => beyond_anti (hfront c hc h) d4
  · exact ⟨E, comparison_anti (comparison_validW_mono hE (le_max_right _ _) (le_max_right _ _)) d3,
      bands_mono hEb ((le_max_left _ _).trans (le_max_right _ _)), hEr, hEf, hEs⟩
  · exact fun h c hc u hu hu' => hRt _ _ _ _ _ _ (hrear h c hc u hu hu') d5
  · intro i
    rw [Subsingleton.elim i 0]
    exact (le_max_right _ _).trans (le_max_right _ _)
  -- the images of the chart
  · refine ⟨halfᶜ ∪ K₁, hho.isClosed_compl.union D.closed, subset_union_left, C.region ▸ D.comp, Or.inr ?_,
      ⟨_, hcenD, hreg (mem_image_of_mem _ hcen)⟩, fun q hq => win_sub hJ (off_cut_win D (hoff q hq)), fun q hq hK => ?_⟩
    · have h : a.f pole = (J.box .free).F.box.F ⟨r₀, 0⟩ := C.goal.trans D.launch
      rw [h]
      refine D.block ⟨⟨r₀, 0⟩, ⟨⟨le_rfl, ?_⟩, ?_⟩, rfl⟩
      · exact D.range.2.le.trans (by norm_num)
      · show |(0 : ℝ)| ≤ 8 / 5
        norm_num
    · exact ⟨hK.resolve_right (hoff q hq), cut_punctured D (hcl q (hfc hq)) (hoff q hq)⟩
  -- the line
  · intro s y hy hq
    have hyl : |y| < ℓ s := by
      rcases hfit hq with h | ⟨x, hx, e⟩
      · exact absurd h (seg_boundary (ℓ := fun _ => |y| + 1)
          ⟨y, ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩, rfl⟩).2
      · have e1 : x = y := by exact_mod_cast OnePoint.coe_injective e
        subst e1
        have h1 : 0 < s.sign * x := hy
        cases s
        · have h2 : x < 0 := by simpa [Side.sign] using h1
          rw [abs_of_neg h2]; linarith [hx.1]
        · have h2 : 0 < x := by simpa [Side.sign] using h1
          rw [abs_of_pos h2]; exact hx.2
    have h := C.side s y hy hyl
    refine ⟨?_, (ray_ends J.e _ h).1, (ray_ends J.e _ h).2, read C (hyl.trans (C.short s).2)⟩
    rw [side_opp]
    exact ray_off _ h
  -- the gate
  · have hGc : IsCompact (a.f '' (gate 0 '' transverse)) := by
      refine (isCompact_transverse.image_of_continuousOn
        ((hv.2.2.1 0).1.mono transverse_subset_withRails)).image_of_continuousOn (C.good.2.1.2.mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact hfc (gate_mem_fitDom Q 0 (transverse_subset_withRails hz))
    have hGw : a.f '' (gate 0 '' transverse) ⊆ J.e.near (-(12 * J.L)) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact off_cut_win D (hoff _ (gate_mem_fitDom Q 0 (transverse_subset_withRails hz)))
    obtain ⟨d, hd, hGd⟩ := compact_near J.e hGc hGw
    have hZU : a.f '' Z ⊆ U := C.region ▸ image_mono hZh
    refine ⟨hpo, 0, hcap, d, by linarith [hJ.pos], hGd, a.f '' Z, hZc.image _ ?_, ?_, mem_image_of_mem _ hZg, ?_, ?_⟩
    · exact C.good.2.1.2.mono (hZh.trans subset_closure)
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hreg (mem_image_of_mem _ (hZh hq)), win_sub hJ (off_cut_win D (chart_off D C (Or.inl (hZh hq))))⟩
    · rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ ⟨w, hw, e⟩
      have hwc : w ∈ closure half := by
        obtain ⟨z, hz, rfl⟩ := hw
        exact hfc (gate_mem_fitDom Q 0 (transverse_subset_withRails hz))
      have := C.inj q (subset_closure (hZh hq)) w hwc (chart_off D C (Or.inl (hZh hq))) e
      exact disjoint_left.1 hZd hq (this ▸ hw)
    · have hq : a.f (realPt (ℓ .right)) ∈ (closure (J.e.near (-d)))ᶜ := fun h => by
        have h1 := C.edge .right
        rw [show Side.right.sign * ℓ .right = ℓ .right from one_mul _] at h1
        exact h1 (closure_near J.e hd h)
      have hc := (C.good.2.1.2 _ (N2_9.realPt_mem_closure_half (ℓ .right))).mono (hZh.trans subset_closure)
      have hn := hc.preimage_mem_nhdsWithin (isClosed_closure.isOpen_compl.mem_nhds hq)
      have := mem_closure_iff_nhdsWithin_neBot.1 hZe
      obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem (inter_mem hn self_mem_nhdsWithin)
      exact ⟨a.f y, mem_image_of_mem _ hy2, hy1⟩
  -- the fronts
  · exact fun c hc hch _ => (front_hull hJ D hc hch).trans hSw
  · exact fun c hc hch h0 hs => P3' J hJ r₀ K₁ U S D r a b ℓ C c hs h0 (front_hull hJ D hc (hch.trans inter_subset_right))
  · intro c _ _ hch hf
    have htr : (c.map a.f).trace = a.f '' c.trace := N53_2Fin.trace_map_on (C.good.2.1.2.mono hch)
    have hS := front_hull hJ D hf (by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact hcl u (hch hu))
    have hsub : c.trace ⊆ closure half ∩ a.f ⁻¹' S := fun u hu =>
      ⟨hch hu, hS (htr ▸ mem_image_of_mem _ hu)⟩
    exact ⟨hsub.trans hT1, hT2.mono_left hsub⟩
end Lib.N11_4Fre
end IGBlueprint
