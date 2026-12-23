import IGBlueprint.Lib.N77_5FinPrdSlwTip
import IGBlueprint.Lib.N13_1FinUniq

/-!
# 77.5, `SecondLaw`: one component, one law

`tip_image`: a component of the complement of the stubs and the second path which has the inner tip on its boundary is the image of the domain
in the lens. `tip_law`: the chord without weights has the same law in all charts from tip to tip.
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

variable {Y X : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t a b : ℝ} {f g : SphereMap} {G : Region}

theorem lens_fin (hF : Fam Y L) {p : Sph} (hp : p ∈ half) : lensMap (L i) p ≠ pole := fun e => by
  obtain ⟨w, -, -, e2⟩ := lens_pt hF i hp
  exact OnePoint.coe_ne_infty _ (e2.symm.trans e)

variable (hF : Fam Y L) (hX : Nice X Y)
include hF hX

theorem lens_open (i : ι) : IsOpen (lensMap (L i) '' half) := by
  have hpt : ∀ z ∈ H, lensMap (L i) (pt z) = pt (localCoord (lensMap (L i)) z) := fun z hz =>
    (N17_2Chart.pt_value (lens_fin hF (mem_half.2 hz))).symm
  have : lensMap (L i) '' half = pt '' (localCoord (lensMap (L i)) '' H) := by
    ext p; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (hpt z hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, ⟨z, hz, rfl⟩, hpt z hz⟩
  rw [this]
  refine OnePoint.isOpenMap_coe _ (N3_2.open_upper_image (lens_diff hF hX) fun z hz w hw h => ?_)
  refine OnePoint.coe_injective (lens_inj hF hX i (subset_closure (mem_half.2 hz)) (mem_half.2 hw) ?_)
  exact (hpt z hz).trans ((congrArg pt h).trans (hpt w hw).symm)

/-- The neighborhoods of an interior point are seen in the lens. -/
theorem lens_nhd {q : Sph} (hq : q ∈ half) {O : Set Sph} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ V, IsOpen V ∧ lensMap (L i) q ∈ V ∧ ∀ y ∈ V, ∃ p ∈ O ∩ half, lensMap (L i) p = y := by
  have hoi : IsOpen (O ∩ half) := hO.inter N17_2Far.isOpen_half
  have hK : IsClosed (lensMap (L i) '' (closure half \ (O ∩ half))) :=
    ((IsCompact.diff (isClosed_closure.isCompact : IsCompact (closure half : Set Sph)) hoi).image_of_continuousOn ((lens_cont' hF hX i).mono sdiff_subset)).isClosed
  refine ⟨lensMap (L i) '' half ∩ (lensMap (L i) '' (closure half \ (O ∩ half)))ᶜ, (lens_open hF hX i).inter hK.isOpen_compl,
    ⟨⟨q, hq, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨p, hp, e⟩
    exact hp.2 (lens_inj hF hX i hp.1 hq e ▸ ⟨hqO, hq⟩)
  · rintro _ ⟨⟨p, hp, rfl⟩, h⟩
    refine ⟨p, ?_, rfl⟩
    by_contra hn
    exact h ⟨p, ⟨subset_closure hp, hn⟩, rfl⟩

variable (T : Two Y (L i) X s t a b)
include T

/-- **The component is unique.** -/
theorem tip_image (hg : Dom (hts (ch Y (L i) X) a b) g)
    (hf : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f) : G = (lensMap (L i) ∘ g) '' half := by
  have hF' := tip_chart hF hX T hg
  have hz := hts_tips hF hX T
  have hfi := (hts_fin (ch Y (L i) X) a b).1
  obtain ⟨O, hO, hbO, hc⟩ := Sup.tip_local hz.simple hz.tip hz.off (Sup.trace_shut _) hz.apart
  rw [hfi] at hbO
  obtain ⟨V, hV, hV1, hV2⟩ := lens_nhd (i := i) hF hX T.one.2.1 hO hbO
  have near : ∀ {U : Region} {χ : SphereMap}, TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y U χ →
      ∃ p ∈ O \ kept (hts (ch Y (L i) X) a b), p ∈ half ∧ lensMap (L i) p ∈ U := by
    intro U χ hχ
    have h4 : χ ⁻¹' V ∈ 𝓝[closure half] (pt 0) :=
      (hχ.2.1.1.2 _ pt_zero_mem).tendsto (by rw [hχ.2.1.2.1, ← T.one.2.2]; exact hV.mem_nhds hV1)
    obtain ⟨O', hO', heO, hsub⟩ := mem_nhdsWithin.1 h4
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 pt_zero_mem O' hO' heO
    have h5 : χ y ∈ U := hχ.2.1.1.1.2.2.1.mapsTo hy
    obtain ⟨p, hp, e⟩ := hV2 _ (hsub ⟨hyO, subset_closure hy⟩)
    refine ⟨p, ⟨hp.1, fun h => ?_⟩, hp.2, e ▸ h5⟩
    obtain ⟨x, -, hx⟩ := hχ.1
    have h6 : χ y ∈ ((retainedPair X s t).1.trace ∪ (outS (retainedPair X s t)).trace ∪ Y.trace)ᶜ :=
      connectedComponentIn_subset _ _ (hx ▸ h5)
    exact h6 (e ▸ (mem_kept hF hX T hp.2).2 h)
  obtain ⟨p, hp, hph, hpU⟩ := near hf
  obtain ⟨p', hp', hph', hpU'⟩ := near hF'
  obtain ⟨D, d1, d2, d3, d4⟩ := hc p hp p' hp'
  obtain ⟨x, -, e⟩ := hf.1
  obtain ⟨x', -, e'⟩ := hF'.1
  have hD : lensMap (L i) '' D ⊆ ((retainedPair X s t).1.trace ∪ (outS (retainedPair X s t)).trace ∪ Y.trace)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ h
    exact (d2 hr).2 ((mem_kept hF hX T (d2 hr).1).1 h)
  have hD' := d1.image _ ((lens_cont' hF hX i).mono fun r hr => subset_closure (d2 hr).1)
  rw [e] at hpU
  rw [e'] at hpU'
  rw [e', e, connectedComponentIn_eq hpU, connectedComponentIn_eq hpU']
  exact connectedComponentIn_eq (hD'.subset_connectedComponentIn ⟨p, d3, rfl⟩ hD ⟨p', d4, rfl⟩)

/-- **The law does not depend on the chart.** -/
theorem tip_law {k : ℝ} (hk : 0 < k) (hg : Dom (hts (ch Y (L i) X) a b) g)
    (hf : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f) :
    inChart f (chordal k .bare) = inChart (lensMap (L i) ∘ g) (chordal k .bare) := by
  have hF' := tip_chart hF hX T hg
  have e := tip_image hF hX T hg hf
  have hU : pole ∉ G := by
    rw [e]
    rintro ⟨p, hp, h⟩
    exact lens_fin hF (hg.fine.up hp) h
  obtain ⟨α, hα, he⟩ := N13_1Fin.chord_unique hU hf.2.1 (e ▸ hF'.2.1) hF'.2.2.1 hF'.2.2.2
  exact N13_1Fin.chart_scale hk N1_3.ordered_bare hα hF'.2.1.1.2 he

end IGBlueprint.Lib.N77_5FinPrd.Slw
