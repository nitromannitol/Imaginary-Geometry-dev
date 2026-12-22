import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N9_4FinTrn
import IGBlueprint.Lib.N3_2Closed
import IGBlueprint.Lib.N3_2Product
import IGBlueprint.Lib.N3_2Decode
import IGBlueprint.Lib.N7_1Final
import IGBlueprint.Lib.N6_5FinTilt

/-!
# Node 9.4: the redraw between two shields, its reversal, and the redraw against the ray

`rd_btw`: the redraw is the critical chord in any chart of the region between the shields. `rd_rev`:
the reversal of the redraw is the redraw between the reversed shields. `rd_ray`: the redraw between a
left shield and the right ray is the critical chord drawn to the right of the shield.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N3_2 (Free joinRight)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {L R : Curve} {f : SphereMap}

/-- The critical chord avoiding both rays. -/
abbrev adj (k : ℝ) : Measure Curve := adjLaw k (avoid k) (avoid k)

/-- **The redraw in any chart of the region.** -/
theorem rd_btw (hk : ordinary k) (hL : halfChord L) (hR : halfChord R) (hf : Btw L R f) :
    rd k (L, R) = inChart f (adj k) := by
  have hbet : IsBetween L R (f '' half) f := by
    refine ⟨?_, ?_, ?_, hf.left, hf.right⟩
    · rw [hL.1, hL.2.1]; exact hf.emb.strip hf.zero
    · rw [hR.1, hL.1]
    · rw [hR.2.1, hL.2.1]
  refine ChartChoice.betweenLaw_eq hbet hL.2.1 (fun U' g hg => ?_)
    (ChartChoice.adjLaw_dil hk.1 _ _) (adj_sub hk)
  have hs := hg.1
  rw [hL.1, hL.2.1] at hs
  refine region_unique hs (hf.emb.strip hf.zero) fun s => ?_
  cases s
  · rw [hg.2.2.2.1, hf.left]
  · exact hg.2.2.2.2.trans hf.right.symm

/-- **The critical chord is reversible.** -/
theorem adj_rev (hk : ordinary k) : reverseLaw (adj k) = adj k := by
  have ha := avoid_low hk
  have h1 : AdjacentReversal k (avoid k) (avoid k) := by
    rcases hk.2.lt_or_eq with h | h
    · exact N3_2.Closed.n3_2 k _ _ ⟨hk.1, h⟩ ha ha
    · subst h
      exact N7_1Final.n7_1.1 _ _ ha ha
  have h2 : (adj k).map Curve.rev = inChart exchange (adj k) := h1.1
  have hm : Measurable fun c : Curve => c.map exchange :=
    (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
  rw [N7_1.reverseLaw_eq, h2]
  refine N6_5Fin.map_invol hm fun z => ?_
  rw [N1_1.map_eq_cmap N6_3.iso_exchange, N1_1.map_eq_cmap N6_3.iso_exchange]
  exact N1_1.cmap_invol N6_3.iso_exchange N3_2.exchange_exchange z

theorem exch_image (D : Set Sph) : exchange '' D = exchange ⁻¹' D := N6_5Fin.sym_exchange.image D

/-- The exchange turns a chart around. -/
theorem emb_exch (hf : Emb f) (h0 : f (pt 0) = pt 0) : Emb (exchange ∘ f ∘ exchange) := by
  have hE := N6_5Fin.sym_exchange
  have hup : MapsTo (exchange ∘ f ∘ exchange) half half := fun z hz => hE.upper (hf.up (hE.upper hz))
  refine ⟨hE.cont.comp_continuousOn (hf.cont.comp hE.cont.continuousOn hE.closed), fun a ha b hb h => ?_, ?_,
    hup, ?_⟩
  · exact hE.inj (hf.inj (hE.closed ha) (hE.closed hb) (hE.inj h))
  · show exchange (f (exchange pole)) = pole
    rw [N17_2Ends.exchange_pole, h0, N7_1C.exchange_zero]
  · obtain ⟨G, hG, h1⟩ := hE.hol (localCoord f) hf.diff fun z hz => by
      obtain ⟨w, hw, e⟩ := hf.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
      show value (f (pt z)) ∈ H
      rw [← e]; exact hw
    refine hG.congr fun z hz => ?_
    obtain ⟨v, hv, h2, h3⟩ := h1 z hz
    obtain ⟨w, hw, e⟩ := hf.up (show pt v ∈ half from ⟨v, hv, rfl⟩)
    have h4 : pt (localCoord f v) = f (pt v) := by
      show pt (value (f (pt v))) = _
      rw [← e]; rfl
    show value (exchange (f (exchange (pt z)))) = G z
    rw [h2, ← h4, h3]; rfl

theorem exch_ray (s : Side) : exchange '' s.physicalRay = s.opp.physicalRay := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact N7_3Fin.exchange_ray (z := exchange q) (by rwa [N3_2.exchange_exchange])
  · intro hp
    refine ⟨exchange p, ?_, N3_2.exchange_exchange p⟩
    have := N7_3Fin.exchange_ray (s := s.opp) (z := exchange p) (by rwa [N3_2.exchange_exchange])
    rwa [opp2] at this

theorem openTrace_ends {c : Curve} (hc : c.Simple) : (changeEnds c).openTrace = exchange '' c.openTrace := by
  rw [openTrace_simple (N6_6Pocket.simple_changeEnds hc), openTrace_simple hc, N6_6Pocket.trace_changeEnds,
    N17_2Ends.start_changeEnds, N17_2Ends.finish_changeEnds, image_sdiff N6_5Fin.sym_exchange.inj, image_pair,
    pair_comm]

theorem btw_exch (h : Btw L R f) (hL : L.Simple) (hR : R.Simple) :
    Btw (changeEnds R) (changeEnds L) (exchange ∘ f ∘ exchange) := by
  refine ⟨emb_exch h.emb h.zero, ?_, ?_, ?_⟩
  · show exchange (f (exchange (pt 0))) = pt 0
    rw [N7_1C.exchange_zero, h.emb.inf, N17_2Ends.exchange_pole]
  · rw [openTrace_ends hR, ← h.right]
    unfold bank
    rw [image_comp, image_comp, exch_ray]; rfl
  · rw [openTrace_ends hL, ← h.left]
    unfold bank
    rw [image_comp, image_comp, exch_ray]; rfl

theorem ends_chord (hL : halfChord L) : halfChord (changeEnds L) :=
  ⟨by rw [N17_2Ends.start_changeEnds, hL.2.1, N17_2Ends.exchange_pole],
    by rw [N17_2Ends.finish_changeEnds, hL.1, N7_1C.exchange_zero], N17_2Ends.trace_changeEnds_subset hL.2.2⟩

/-- Reversal of a curve read in a chart. -/
theorem ends_map {c : Curve} (hc : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) :
    changeEnds (c.map f) = (changeEnds c).map (exchange ∘ f ∘ exchange) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hx := N17_2Rev.continuous_exchange
  have hr : (changeEnds c).trace ⊆ closure half := N17_2Ends.trace_changeEnds_subset hc
  have h1 : ContinuousOn (f ∘ exchange) (closure half) := hf.comp hx.continuousOn N17_2Raw.mapsTo_exchange
  conv_lhs => rw [changeEnds, ← changeEnds_map hc hf]
  exact N17_2Chart.map_map hK isCompact_univ hr h1 (mapsTo_univ _ _) hx.continuousOn

/-- **The reversed redraw is the redraw between the reversed shields.** -/
theorem rd_rev (hk : ordinary k) {z : Curve × Shields} (hz : z ∈ GP) :
    (rd k z.2).map changeEnds = rd k (changeEnds z.2.2, changeEnds z.2.1) := by
  obtain ⟨f, hf, h0, h1, h2, h3⟩ := rd_form hk hz
  have hb : Btw z.2.1 z.2.2 f := ⟨hf, h0, h1, h2⟩
  have hL := hz.1.2
  have hR := hz.2.2
  have hb' := btw_exch hb hL.simple hR.simple
  rw [rd_btw hk (ends_chord hR.chord) (ends_chord hL.chord) hb', h3]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hs := adj_sub hk
  have hm := N17_2Rev.measurable_changeEnds
  have e : inChart (exchange ∘ f ∘ exchange) (adj k) =
      inChart (exchange ∘ f ∘ exchange) (reverseLaw (adj k)) := by rw [adj_rev hk]
  rw [e]
  have hs' : ∀ᵐ c ∂(adj k).map changeEnds, c.trace ⊆ closure half := by
    have := adj_rev hk
    unfold reverseLaw at this
    rw [this]; exact hs
  unfold inChart reverseLaw
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (N17_2Chart.aemeasurable_map hK hf.cont hs),
    AEMeasurable.map_map_of_aemeasurable (N17_2Chart.aemeasurable_map hK hb'.emb.cont hs') hm.aemeasurable]
  exact Measure.map_congr (hs.mono fun c hc => ends_map hc hf.cont)

theorem ends_ray (s : Side) : changeEnds (alongRay s) = alongRay s.opp := by
  refine simple_eq (N6_6Pocket.simple_changeEnds (alongRay_simple s)) (alongRay_simple _) ?_ ?_ ?_
  · rw [N6_6Pocket.trace_changeEnds, ray_split, ray_split, image_union, image_pair, exch_ray,
      N7_1C.exchange_zero, N17_2Ends.exchange_pole, pair_comm]
  · rw [N17_2Ends.start_changeEnds, (ray_chord s).2.1, (ray_chord _).1, N17_2Ends.exchange_pole]
  · rw [N17_2Ends.finish_changeEnds, (ray_chord s).1, (ray_chord _).2.1, N7_1C.exchange_zero]

/-! ### The redraw against the right ray -/

/-- The critical chord is a middle path. -/
theorem adj_mid (hk : ordinary k) : ∀ᵐ c ∂adj k, Middle c := by
  have hp : (twoWalls (Wall.constant 0) (Wall.constant 0)).valid :=
    ⟨fun s => by cases s <;> exact zero_valid, fun h => absurd rfl h⟩
  have h := ref_good hk hp rfl
  have e : (twoWalls (Wall.constant 0) (Wall.constant 0)).reference k = adj k := by
    show chordal k _ = chordal k (Word.adjacent _ _)
    congr 1
    simp [Profile.protectedWord, Profile.wordFor, Profile.wallWeights, Profile.required, twoWalls,
      Wall.change, Wall.marks, Wall.constant, Side.select, Word.adjacent]
  rw [e] at h
  exact h.mono fun c hc => hc.1

theorem middle_free {M : Curve} (hM : Middle M) : Free M :=
  ⟨hM.2.1, hM.1, disjoint_left.2 fun x hx hr => ray_not_middle hM .right ⟨x, hr, rfl⟩ hx⟩

theorem free_arm {A : Curve} (h : Free A) : Walk .left A ∧ A.Simple ∧ A.finish = pole :=
  ⟨⟨h.2.1.1, h.2.1.2.2, disjoint_left.2 fun p hp hr => by
    obtain ⟨x, hx, rfl⟩ := hr
    exact disjoint_left.1 h.2.2 hp hx⟩, h.1, h.2.1.2.1⟩

theorem arm_free {A : Curve} (h : Walk .left A) (h1 : A.Simple) (h2 : A.finish = pole) : Free A :=
  ⟨h1, ⟨h.start, h2, h.sub⟩, disjoint_left.2 fun x hx hr => disjoint_left.1 h.off hx ⟨x, hr, rfl⟩⟩

theorem shield_free {M A : Curve} (hM : Middle M) (hA : Shield .left M A) : Free A :=
  arm_free (hA.walk hM) hA.simple hA.chord.2.1

/-- The reversal of a right shield is a free chord. -/
theorem shield_free' {M A : Curve} (hM : Middle M) (hA : Shield .right M A) : Free (changeEnds A) := by
  have hW := hA.walk hM
  have hc := ends_chord hA.chord
  refine arm_free ⟨hc.1, hc.2.2, disjoint_left.2 fun p hp hr => ?_⟩ (N6_6Pocket.simple_changeEnds hA.simple)
    hc.2.1
  rw [N6_6Pocket.trace_changeEnds] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have h1 := N7_3Fin.exchange_ray hr
  exact disjoint_left.1 hW.off hq h1

theorem ray_btw {A : Curve} (hA : Free A) : Btw A (alongRay .right) (incident A 1).chart := by
  have hS := (arc_spec (s := .left) (A := A) (free_arm hA)).2
  have e : Side.left.opp.sign = 1 := rfl
  rw [e] at hS
  refine ⟨hS.emb, hS.ends.1, N9_3Fin.S1.bank_opp hS, ?_⟩
  have := hS.base
  rw [Pocket.base, hS.side] at this
  exact this.trans (ray_open_trace .right).symm

/-- **The redraw between a left shield and the right ray.** -/
theorem rd_ray (hk : ordinary k) {A : Curve} (hA : Free A) :
    rd k (A, alongRay .right) = (adj k).map fun G => joinRight (A, G) := by
  rw [rd_btw hk hA.2.1 (ray_chord _) (ray_btw hA)]
  refine Measure.map_congr ((adj_mid hk).mono fun G hG => ?_)
  exact (N3_2.joinRight_eq hA.spec hG.1).symm

end IGBlueprint.Lib.N9_4Fin
