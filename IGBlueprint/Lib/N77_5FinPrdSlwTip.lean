import IGBlueprint.Lib.N77_5FinPrdSlwSee
import IGBlueprint.Lib.N77_5FinPrdSlwStp
import IGBlueprint.Lib.N77_3FinGeo

/-!
# 77.5, `SecondLaw`: the chart from tip to tip and the chart of the domain in the lens

`tip_chart`: the chart of the domain between the head and the tail of the chord in the lens gives a chart of the component of the complement of
the stubs and the second path. `tip_uniq`: there is only one such component, and the chord without weights has one law in all its charts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N29_5Fin (bijOn_gap)

variable {Y X : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t a b : ℝ}

/-- The head and the reversed tail. -/
def hts (Z : Curve) (a b : ℝ) : Curve × Curve := (Z.part 0 a, (Z.part b 1).rev)

theorem hts_fin (Z : Curve) (a b : ℝ) : (hts Z a b).1.finish = Z.run a ∧ (hts Z a b).2.finish = Z.run b :=
  ⟨N1_1J.part_finish _ _ _, by show (Z.part b 1).rev.finish = _; rw [N13_1Fin.part_flip, N1_1J.part_finish]⟩

theorem hts_tips (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b) : Tips (hts (ch Y (L i) X) a b) := by
  have hc := chord_of hF hX i
  exact Pcs.tips (φ := fun Z => Z.part 0 a) (ψ := fun Z => (Z.part b 1).rev)
    ⟨⟨hc.1, hc.2⟩, a, b, T.one.1.1, T.lt, T.two.1.2, rfl, rfl, T.one.2.1, T.two.2.1⟩

variable (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b) {g : SphereMap} (hg : Dom (hts (ch Y (L i) X) a b) g)
include hF hX

/-- The coordinate of the lens map is holomorphic. -/
theorem lens_diff : DifferentiableOn ℂ (localCoord (lensMap (L i))) H := by
  have hc := N77_2Fin.core_of_ordered (N77_5FinFst.ord_lifts hX.ord)
  have hL := N77_1Fin.Lin.lift_ok hc (hF.inc i).1
  refine (hL.diff.cexp).congr fun z hz => ?_
  have h0 : z ∈ closure H \ {0} := ⟨subset_closure hz, fun h => by
    rw [mem_singleton_iff] at h; rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)⟩
  show value (expPacked ((L i).chart (pt z))) = _
  rw [hL.chart z h0, N34_5FinPrj.expPacked_pk]
  rfl

include T hg

/-- **The chart from tip to tip.** -/
theorem tip_chart : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y ((lensMap (L i) ∘ g) '' half) (lensMap (L i) ∘ g) := by
  set Λ := lensMap (L i) with hΛ
  set O : Set Sph := ((retainedPair X s t).1.trace ∪ (outS (retainedPair X s t)).trace ∪ Y.trace)ᶜ with hO
  have hfi := hts_fin (ch Y (L i) X) a b
  have c1 : ContinuousOn (Λ ∘ g) (closure half) := (lens_cont' hF hX i).comp hg.fine.cont hg.fine.maps
  have i1 : InjOn (Λ ∘ g) half := fun p hp q hq e =>
    hg.fine.injh hp hq (lens_inj hF hX i (subset_closure (hg.fine.up hp)) (hg.fine.up hq) e)
  have key : ∀ p ∈ half, (Λ p ∈ O ↔ p ∉ kept (hts (ch Y (L i) X) a b)) := fun p hp => not_congr (mem_kept hF hX T hp)
  have sub : (Λ ∘ g) '' half ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (key _ (hg.fine.up hp)).2 (hg.sub ⟨p, hp, rfl⟩).2
  have fin : ∀ p ∈ half, Λ p ≠ pole := fun p hp e => by
    obtain ⟨w, -, -, e2⟩ := lens_pt hF i hp
    exact OnePoint.coe_ne_infty _ (e2.symm.trans e)
  have d1 : DifferentiableOn ℂ (localCoord (Λ ∘ g)) H := by
    refine ((lens_diff hF hX (i := i)).comp hg.fine.diff hg.fine.mapsH).congr fun z hz => ?_
    show value (Λ (g (pt z))) = value (Λ (pt (value (g (pt z)))))
    rw [N17_2Chart.pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ hg.fine.up (mem_half.2 hz))]
  have hpt : ∀ z ∈ H, (Λ ∘ g) (pt z) = pt (localCoord (Λ ∘ g) z) := fun z hz =>
    (N17_2Chart.pt_value (fin _ (hg.fine.up (mem_half.2 hz)))).symm
  have ho : IsOpen ((Λ ∘ g) '' half) := by
    have : (Λ ∘ g) '' half = pt '' (localCoord (Λ ∘ g) '' H) := by
      ext p; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨_, ⟨z, hz, rfl⟩, (hpt z hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, ⟨z, hz, rfl⟩, hpt z hz⟩
    rw [this]
    refine OnePoint.isOpenMap_coe _ (N3_2.open_upper_image d1 fun z hz w hw h => ?_)
    refine OnePoint.coe_injective (i1 (mem_half.2 hz) (mem_half.2 hw) ?_)
    exact (hpt z hz).trans ((congrArg pt h).trans (hpt w hw).symm)
  have hconn : IsConnected ((Λ ∘ g) '' half) := N1_2.isRegion_half.2.image _ (c1.mono subset_closure)
  -- the image is closed in the complement
  have shut : ∀ y ∈ (Λ ∘ g) '' closure half, y ∈ O → y ∈ (Λ ∘ g) '' half := by
    rintro _ ⟨p, hp, rfl⟩ hy
    have h1 := hg.fine.maps hp
    have h2 : g p ∈ half := by
      by_contra hn
      exact hy (Or.inr (lens_rim hF hX i h1 hn))
    exact ⟨p, Sup.fine_up hg.fine hg.comp hp ⟨h2, (key _ h2).1 hy⟩, rfl⟩
  refine ⟨?_, ⟨⟨⟨N1_2.isRegion_half, ⟨ho, hconn⟩, ⟨mapsTo_image _ _, i1, surjOn_image _ _⟩, c1.mono subset_closure, fun z hz _ => ?_⟩, c1⟩,
    ?_, ?_⟩, fun z hz e => ?_, fun z hz e => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    refine ⟨x₀, sub hx₀, subset_antisymm (hconn.isPreconnected.subset_connectedComponentIn hx₀ sub) ?_⟩
    have hcs : IsClosed ((Λ ∘ g) '' closure half) := (half_compact.image_of_continuousOn c1).isClosed
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hcs.isOpen_compl
      (disjoint_left.2 fun p h1 h2 => h2 (image_mono subset_closure h1)) (fun p hp => ?_) ⟨x₀, mem_connectedComponentIn (sub hx₀), hx₀⟩
    by_cases h : p ∈ (Λ ∘ g) '' closure half
    · exact .inl (shut p h (connectedComponentIn_subset _ _ hp))
    · exact .inr h
  · exact (d1 z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))
  · show Λ (g (pt 0)) = _
    rw [hg.zero, hfi.1]; exact T.one.2.2
  · show Λ (g pole) = _
    rw [hg.inf, hfi.2]; exact T.two.2.2
  · have h1 : g z = (ch Y (L i) X).run a := lens_inj hF hX i (hg.fine.maps hz) T.one.2.1 (e.trans T.one.2.2.symm)
    exact hg.fine.sg z hz _ N13_1Fin.kor_zero (h1.trans (hg.zero.trans hfi.1).symm)
  · have h1 : g z = (ch Y (L i) X).run b := lens_inj hF hX i (hg.fine.maps hz) T.two.2.1 (e.trans T.two.2.2.symm)
    exact hg.fine.sg z hz _ N13_1Fin.kor_pole (h1.trans (hg.inf.trans hfi.2).symm)

end IGBlueprint.Lib.N77_5FinPrd.Slw
