import IGBlueprint.Lib.N77_5FinPrdSlwOne
import IGBlueprint.Lib.N77_5FinRay
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N77_5FinFst

/-!
# 77.5, `SecondLaw`: two charts from tip to tip, and what almost every pair satisfies

`tip_same`: two charts from tip to tip have the same image and give the same law. `nice_of`: ordered pairs are `Nice`. `good_ae`: almost every pair
is `Nice` and its tips are off the second path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord ord_lifts cuts_neg exists_fam)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

variable {Y X : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t a b : ℝ} {f f' : SphereMap} {G G' : Region}

/-- **The component is unique**, without a chart in the lens. -/
theorem comp_same (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b)
    (hf : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f)
    (hf' : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G' f') : G = G' := by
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
  obtain ⟨p', hp', hph', hpU'⟩ := near hf'
  obtain ⟨D, d1, d2, d3, d4⟩ := hc p hp p' hp'
  obtain ⟨x, -, e⟩ := hf.1
  obtain ⟨x', -, e'⟩ := hf'.1
  have hD : lensMap (L i) '' D ⊆ ((retainedPair X s t).1.trace ∪ (outS (retainedPair X s t)).trace ∪ Y.trace)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ h
    exact (d2 hr).2 ((mem_kept hF hX T (d2 hr).1).1 h)
  have hD' := d1.image _ ((lens_cont' hF hX i).mono fun r hr => subset_closure (d2 hr).1)
  rw [e] at hpU
  rw [e'] at hpU'
  rw [e', e, connectedComponentIn_eq hpU, connectedComponentIn_eq hpU']
  exact connectedComponentIn_eq (hD'.subset_connectedComponentIn ⟨p, d3, rfl⟩ hD ⟨p', d4, rfl⟩)

theorem pole_notin {A D : Curve} (hY : pole ∈ Y.trace) (hf : TipChart A D Y G f) : pole ∉ G := by
  obtain ⟨x, -, rfl⟩ := hf.1
  exact fun h => connectedComponentIn_subset _ _ h (.inr hY)

/-- **Two charts from tip to tip.** -/
theorem tip_same (hF : Fam Y L) (hX : Nice X Y) (hY : pole ∈ Y.trace) (hs : singleEnds X s t) (hA : (retainedPair X s t).1.finish ∉ Y.trace)
    (hD : (outS (retainedPair X s t)).start ∉ Y.trace) (hf : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f)
    (hf' : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G' f') {k : ℝ} (hk : 0 < k) :
    G = G' ∧ inChart f (chordal k .bare) = inChart f' (chordal k .bare) := by
  obtain ⟨i, a, b, T⟩ := two_of hF hX hs hA hD hf
  have e := comp_same hF hX T hf hf'
  obtain ⟨α, hα, he⟩ := N13_1Fin.chord_unique (pole_notin hY hf) hf.2.1 (e ▸ hf'.2.1) hf'.2.2.1 hf'.2.2.2
  exact ⟨e, N13_1Fin.chart_scale hk N1_3.ordered_bare hα hf'.2.1.1.2 he⟩

theorem nice_of (h : Ordered (X, Y)) : Nice X Y := by
  have ho := ord_lifts h
  have hc := core_of_ordered ho
  obtain ⟨e, -, hB, -, -, hA⟩ := stub_of_lift (a := ng (relativeLift (heldLift Y) X)) (cuts_neg hc) (ng_lifts ho.2.1)
  exact ⟨h, (stub_of_ordered ho).2, hB.stub hA⟩

/-- **Almost every pair.** -/
theorem good_ae {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (s t : ℝ) :
    ∀ᵐ x ∂P, Nice x.1 x.2 ∧ pole ∈ x.2.trace ∧ (singleEnds x.1 s t →
      (retainedPair x.1 s t).1.finish ∉ x.2.trace ∧ (outS (retainedPair x.1 s t)).start ∉ x.2.trace) := by
  have := hP.1
  have hn : ∀ᵐ x ∂P, Nice x.1 x.2 := (ordered_ae (p := p) hP.2.2.1).mono fun x hx => nice_of hx
  have hgeo : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
    filter_upwards [hP.2.1, hn] with x h1 h2 using ⟨h1.1, h2.geo, h2.geo'⟩
  have h := N77_5Tips.tips_free p hp P hP hgeo s t
    (Z₁ := fun A => (N77_5RayMeas.prefMap s A).finish)
    (Z₂ := fun A => invert (N77_5RayMeas.prefMap t (invertedReverse A)).finish)
    (N1_1.measurable_finish.comp (N77_5RayMeas.measurable_prefMap _))
    (SphereTopology.continuous_invert.measurable.comp (N1_1.measurable_finish.comp
      ((N77_5RayMeas.measurable_prefMap _).comp N77_5RayMeas.continuous_invertedReverse.measurable)))
    (hgeo.mono fun x hx => by rw [N77_5RayMeas.prefMap_eq hx.1 hx.2.1])
    (hgeo.mono fun x hx => by
      rw [N77_5RayMeas.prefMap_eq (N77_5RayMeas.proper_invertedReverse hx.1) hx.2.2, N77_5Tips.start_invertedReverse])
  filter_upwards [hn, h, hP.2.1] with x h1 h2 h3
  exact ⟨h1, h3.2.2.1 ▸ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩, fun hs => ⟨h2.1 hs.1, h2.2 hs.2.1⟩⟩

end IGBlueprint.Lib.N77_5FinPrd.Slw
