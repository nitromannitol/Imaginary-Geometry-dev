import IGBlueprint.Lib.N15_8FinSpan
import IGBlueprint.Lib.N15_8FinComp
import IGBlueprint.Lib.N6_4FinSpec
import IGBlueprint.Lib.N6_4FinPull

/-!
# Node 15.8: strip charts of pulled back and of reflected regions

`strip_pull`: the preimage of a marked region under a chart of a larger region. `strip_sm`: the image of a
marked region under `stripMirror`; the ends are exchanged.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

local notation "I" => unitInterval

variable {f F g : SphereMap} {U V D : Region} {x y a b : Sph}

theorem strip_mirror (h : StripChart f U x y) (hU : pole ∉ U) :
    StripChart (mirror ∘ f ∘ mirror) (mirror '' U) (mirror x) (mirror y) := by
  obtain ⟨⟨⟨⟨hH, hR, hb, -, hd⟩, hc⟩, h0, h1⟩, hi⟩ := h
  have hinv : ∀ z, mirror (mirror z) = z := N1_1.mirror_mirror
  have hmh : BijOn mirror half half := ⟨fun z hz => (N5_4.mirror_mem_half_iff z).2 hz,
    (Function.LeftInverse.injective hinv).injOn, fun z hz =>
      ⟨mirror z, (N5_4.mirror_mem_half_iff z).2 hz, hinv z⟩⟩
  have hc' : ContinuousOn (mirror ∘ f ∘ mirror) (closure half) :=
    continuous_mirror.comp_continuousOn (hc.comp continuous_mirror.continuousOn fun _ hz => mapsTo_mirror hz)
  have ho : IsOpen (mirror '' U) := by
    have e : mirror '' U = mirror ⁻¹' U := by
      ext z
      exact ⟨by rintro ⟨w, hw, rfl⟩; show mirror (mirror w) ∈ U; rwa [hinv],
        fun h => ⟨mirror z, h, hinv z⟩⟩
    rw [e]; exact hR.1.preimage continuous_mirror
  refine ⟨⟨⟨⟨hH, ⟨ho, hR.2.image _ continuous_mirror.continuousOn⟩,
    ((Function.LeftInverse.injective hinv).injOn.bijOn_image).comp (hb.comp hmh),
    hc'.mono subset_closure, fun z hz _ => ?_⟩, hc'⟩, ?_, ?_⟩, ?_⟩
  · have h2 : DifferentiableOn ℂ (localCoord f) QuantumZipper.H := fun w hw =>
      (hd w (N17_2Chart.mem_half.2 hw) fun h => hU (h ▸ hb.mapsTo (N17_2Chart.mem_half.2 hw))
        ).differentiableWithinAt
    exact (N6_4Fin.fl_diff .right h2).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))
  · show mirror (f (mirror (pt 0))) = _
    rw [N5_4.mirror_pt_zero, h0]
  · show mirror (f (mirror pole)) = _
    rw [N1_1.mirror_pole, h1]
  · exact fun a ha b hb e => (Function.LeftInverse.injective hinv)
      (hi (mapsTo_mirror ha) (mapsTo_mirror hb) ((Function.LeftInverse.injective hinv) e))

theorem strip_down : StripChart down half (realPt (-1)) pole := by
  have hb : BijOn down half half := ⟨fun _ h => N5_2L.translate_half (by simp) h, inj_down.injOn,
    fun q hq => ⟨up q, up_half hq, down_up q⟩⟩
  refine ⟨⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, hb, cont_down.continuousOn, fun z _ _ => ?_⟩,
    cont_down.continuousOn⟩, ?_, down_pole⟩, inj_down.injOn⟩
  · exact ((differentiableAt_id (𝕜 := ℂ) (x := z)).add_const (-((1 : ℝ) : ℂ)))
  · rw [show pt 0 = realPt 0 by simp [realPt], down_real]; norm_num

theorem sm_half {z : Sph} (h : z ∈ half) : stripMirror z ∈ half := by
  rw [sm_eq]
  exact strip_down.1.1.1.2.2.1.mapsTo ((N5_4.mirror_mem_half_iff _).2
    (N17_2Raw.mapsTo_exchange_half (up_half h)))

/-- **The image of a marked region under the reflection.** -/
theorem strip_sm (h : StripChart f U x y) (hU : U ⊆ half) :
    ∃ g, StripChart g (stripMirror '' U) (stripMirror y) (stripMirror x) := by
  have h1 := up_strip (DefectA03.stripChart_exchange h) hU
  have hU1 : up '' U ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact up_half (hU hz)
  have h2 := N17_2Comp.stripChart_comp not_pole_half
    (DefectA03.stripChart_exchange N17_2Close.stripChart_id) h1 hU1
  have hU2 : (id ∘ exchange) '' (up '' U) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact N17_2Raw.mapsTo_exchange_half (hU1 hz)
  have h3 := strip_mirror h2 fun h => not_pole_half (hU2 h)
  have hU3 : mirror '' ((id ∘ exchange) '' (up '' U)) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact (N5_4.mirror_mem_half_iff z).2 (hU2 hz)
  have h4 := N17_2Comp.stripChart_comp not_pole_half strip_down h3 hU3
  have e : down '' (mirror '' ((id ∘ exchange) '' (up '' U))) = stripMirror '' U := by
    simp only [image_image]
    exact image_congr fun z _ => (congrFun sm_eq z).symm
  rw [e] at h4
  exact ⟨_, h4⟩

/-- **The preimage of a marked region under a chart.** -/
theorem strip_pull (hD : D ⊆ half) (hF : StripChart F D x y) (hV : V ⊆ D)
    (ha : a ∈ closure half) (hb : b ∈ closure half) (hg : StripChart g V (F a) (F b)) :
    ∃ g', StripChart g' (half ∩ F ⁻¹' V) a b ∧ F '' (half ∩ F ⁻¹' V) = V := by
  obtain ⟨⟨⟨⟨hH, hR, hbij, -, hd⟩, hc⟩, h0, h1⟩, hi⟩ := hF
  obtain ⟨⟨⟨⟨-, hR', hbij', -, hd'⟩, hc'⟩, h0', h1'⟩, hi'⟩ := hg
  set J := InverseOn F (closure half)
  have hJ : ∀ z ∈ closure half, J (F z) = z := fun z hz => N6_4Fin.inverseOn_eq hi hz
  have hJc : ContinuousOn J (F '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hc hi
  have hsub : V ⊆ F '' closure half := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn (hV hz)
    exact ⟨w, subset_closure hw, rfl⟩
  have hmap : MapsTo g (closure half) (F '' closure half) := by
    have h2 := (show MapsTo g half (F '' closure half) from fun z hz =>
      hsub (hbij'.mapsTo hz)).closure_of_continuousOn hc'
    rwa [((isClosed_closure.isCompact.image_of_continuousOn hc).isClosed).closure_eq] at h2
  have himg : F '' (half ∩ F ⁻¹' V) = V := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw.2
    · intro hz
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn (hV hz)
      exact ⟨w, ⟨hw, hz⟩, rfl⟩
  have hJimg : J '' V = half ∩ F ⁻¹' V := by
    conv_lhs => rw [← himg]
    rw [image_image]
    refine (image_congr fun z hz => hJ z (subset_closure hz.1)).trans (image_id' _)
  have hD' : pole ∉ D := fun h => not_pole_half (hD h)
  have hF' : StripChart F D x y := ⟨⟨⟨⟨hH, hR, hbij, hc.mono subset_closure, hd⟩, hc⟩, h0, h1⟩, hi⟩
  have hV' : pole ∉ V := fun h => hD' (hV h)
  have hg' : StripChart g V (F a) (F b) :=
    ⟨⟨⟨⟨hH, hR', hbij', hc'.mono subset_closure, hd'⟩, hc'⟩, h0', h1'⟩, hi'⟩
  have hopen : IsOpen (half ∩ F ⁻¹' V) :=
    (hc.mono subset_closure).isOpen_inter_preimage hH.1 hR'.1
  have hJh : ∀ z ∈ V, J z ∈ half := fun z hz => (hJimg ▸ mem_image_of_mem J hz : J z ∈ half ∩ F ⁻¹' V).1
  have hJi : InjOn J (F '' closure half) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [hJ u hu, hJ w hw] at e
    rw [e]
  have hcont : ContinuousOn (J ∘ g) (closure half) := hJc.comp hc' hmap
  refine ⟨J ∘ g, ⟨⟨⟨⟨hH, ⟨hopen, hJimg ▸ hR'.2.image J (hJc.mono hsub)⟩, ?_,
    hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩, ?_, ?_⟩, hJi.comp hi' hmap⟩, himg⟩
  · rw [← hJimg]
    exact ((hJi.mono hsub).bijOn_image).comp hbij'
  · have hc1 := N17_2Chart.conformal hD' hF'
    have hi1 := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hc1
    have hz' := N17_2Chart.mem_half.1 hz
    have hgd : DifferentiableOn ℂ (localCoord g) QuantumZipper.H := fun w hw =>
      (hd' w (N17_2Chart.mem_half.2 hw) (N17_2Chart.chart_ne_pole hV' hg' hw)).differentiableWithinAt
    have hgm : ∀ w ∈ QuantumZipper.H, pt (localCoord g w) ∈ D := fun w hw => by
      rw [← N17_2Chart.chart_pt hV' hg' hw]
      exact hV (hbij'.mapsTo (N17_2Chart.mem_half.2 hw))
    refine DifferentiableOn.differentiableAt (s := QuantumZipper.H) ?_
      (QuantumZipper.isOpen_H.mem_nhds hz')
    refine (hi1.1.comp hgd hgm).congr fun w hw => ?_
    have hw' : localCoord g w ∈ localCoord F '' QuantumZipper.H := hc1.2.surjOn (hgm w hw)
    have k1 := Function.invFunOn_mem hw'
    have k2 := Function.invFunOn_eq hw'
    have k3 := N17_2Chart.chart_pt hD' hF' (z := Function.invFunOn (localCoord F) QuantumZipper.H
      (localCoord g w)) k1
    rw [k2] at k3
    show value (J (g (pt w))) = _
    rw [N17_2Chart.chart_pt hV' hg' hw, ← k3, hJ _ (subset_closure ⟨_, k1, rfl⟩)]
    rfl
  · show J (g (pt 0)) = a
    rw [h0', hJ a ha]
  · show J (g pole) = b
    rw [h1', hJ b hb]

end IGBlueprint.Lib.N15_8Fin
