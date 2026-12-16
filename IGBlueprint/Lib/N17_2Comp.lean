import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.CounterBands
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Convex

/-!
# Node 17.2: composition of chamber charts

Step (a') of report 169. For marked chambers `C, D` with `C.U, D.U ⊆ half`, the composite
`C.chart ∘ D.chart` is a strip chart of the image chamber
`C' = (C.chart '' D.U, C.chart D.enter, C.chart D.leave)` (`stripChart_comp`). Hence, for a
dilation invariant law carried by `closure half`,
`inChart C.chart (inChart D.chart P) = inChart C'.chart P` (`inChart_comp`).

The openness of `C.chart '' D.U` is the open mapping theorem for the local coordinate of the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N17_2Comp

open IGBlueprint IGBlueprint.Lib.N17_2Chart

theorem pole_not_mem_half : pole ∉ half := by
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

/-- A strip chart is an open map on subsets of `half`. -/
theorem isOpen_image {f : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U)
    (hf : StripChart f U x y) {S : Region} (hS : IsOpen S) (hSh : S ⊆ half) :
    IsOpen (f '' S) := by
  have hF := conformal hU hf
  have han := hF.1.analyticOnNhd N1_1.isOpen_H
  have hpre : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases han.is_constant_or_isOpen hpre with ⟨w, hw⟩ | hopen
  · exfalso
    have h1 : (Complex.I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < Complex.I.im; simp
    have h2 : (2 * Complex.I : ℂ) ∈ QuantumZipper.H := by
      show (0 : ℝ) < (2 * Complex.I).im; simp
    have h3 := hF.2.injOn h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have h4 := congrArg Complex.im h3
    simp at h4
  · set S' : Set ℂ := pt ⁻¹' S with hS'
    have hS'o : IsOpen S' := hS.preimage OnePoint.continuous_coe
    have hS'H : S' ⊆ QuantumZipper.H := fun z hz => mem_half.1 (hSh hz)
    have himg : f '' S = pt '' (localCoord f '' S') := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨z, -, rfl⟩ := hSh hq
        exact ⟨localCoord f z, ⟨z, hq, rfl⟩, (chart_pt hU hf (hS'H hq)).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, hz, chart_pt hU hf (hS'H hz)⟩
    rw [himg]
    exact OnePoint.isOpenMap_coe _ (hopen S' hS'H hS'o)

/-- A chart of a chamber inside `half` maps `closure half` into itself. -/
theorem chart_mapsTo {g : SphereMap} {V : Region} {x y : Sph} (hg : StripChart g V x y)
    (hV : V ⊆ half) : MapsTo g (closure half) (closure half) := by
  have h1 : MapsTo g half (closure half) := fun z hz =>
    subset_closure (hV (hg.1.1.1.2.2.1.mapsTo hz))
  have h2 := h1.closure_of_continuousOn hg.1.1.2
  rwa [closure_closure] at h2

/-- **Composite charts.** -/
theorem stripChart_comp {f g : SphereMap} {U V : Region} {x y x' y' : Sph} (hU : pole ∉ U)
    (hf : StripChart f U x y) (hg : StripChart g V x' y') (hV : V ⊆ half) :
    StripChart (f ∘ g) (f '' V) (f x') (f y') := by
  have hVp : pole ∉ V := fun h => pole_not_mem_half (hV h)
  have hgU := hg.1.1.1
  have hfU := hf.1.1.1
  have hgm := chart_mapsTo hg hV
  refine ⟨⟨⟨⟨hgU.1, ⟨isOpen_image hU hf hgU.2.1.1 hV,
      hgU.2.1.2.image f (hfU.2.2.2.1.mono hV)⟩,
      (hfU.2.2.1.injOn.mono hV).bijOn_image.comp hgU.2.2.1,
      hfU.2.2.2.1.comp hgU.2.2.2.1 (fun z hz => hV (hgU.2.2.1.mapsTo hz)), ?_⟩,
      hf.1.1.2.comp hg.1.1.2 hgm⟩, ?_, ?_⟩, hf.2.comp hg.2 hgm⟩
  · intro z hz hne
    have hz' : 0 < z.im := mem_half.1 hz
    have hGz : 0 < (localCoord g z).im := by
      have h := hV (hgU.2.2.1.mapsTo hz)
      rw [chart_pt hVp hg hz'] at h
      exact mem_half.1 h
    have hGd := hgU.2.2.2.2 z hz (chart_ne_pole hVp hg hz')
    have hFd := hfU.2.2.2.2 (localCoord g z) (mem_half.2 hGz) (chart_ne_pole hU hf hGz)
    refine (hFd.comp z hGd).congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
    show value (f (g (pt w))) = value (f (pt (localCoord g w)))
    rw [← chart_pt hVp hg hw]
  · show f (g (pt 0)) = f x'
    rw [hg.1.2.1]
  · show f (g pole) = f y'
    rw [hg.1.2.2]

/-- The trace of a raw curve with values in a closed set lies in it. -/
theorem trace_ofRaw_subset {q : RawCurve} {L : Set Sph} (hL : IsClosed L) (hq : ∀ u, q u ∈ L) :
    (Curve.ofRaw q).trace ⊆ L := by
  have h0 : matchCost (Curve.ofRaw q).rep q = 0 := by
    rw [← CurveBorel.fd_ofRaw, ofRaw_rep]
    exact dist_self (Curve.ofRaw q)
  rintro _ ⟨t, ht, rfl⟩
  rw [show (Curve.ofRaw q).run t = (Curve.ofRaw q).rep ⟨t, ht⟩ from run_coe _ ⟨t, ht⟩]
  exact mem_of_approx hL (fun ε hε => ⟨q, hq, by rw [h0]; exact hε⟩) _

theorem trace_map_subset {c : Curve} {g : SphereMap} {K L : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hg : ContinuousOn g K) (hgKL : MapsTo g K L) (hL : IsClosed L) :
    (c.map g).trace ⊆ L := by
  rw [map_eq hK hc hg]
  exact trace_ofRaw_subset hL fun u => hgKL (hc (rep_mem_trace c u))

/-- Reading in two charts in turn is reading in the composite chart. -/
theorem inChart_inChart {P : Measure Curve} (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half)
    {f g : SphereMap} (hf : ContinuousOn f (closure half)) (hg : ContinuousOn g (closure half))
    (hgm : MapsTo g (closure half) (closure half)) :
    inChart f (inChart g P) = inChart (f ∘ g) P := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgm' : AEMeasurable (fun c : Curve => c.map g) P := aemeasurable_map hK hg htr
  have hS := (isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  have htr' : ∀ᵐ c ∂P.map (fun c : Curve => c.map g), c.trace ⊆ closure half := by
    rw [ae_map_iff hgm' hS]
    filter_upwards [htr] with c hc
    exact trace_map_subset hK hc hg hgm isClosed_closure
  have hfm := aemeasurable_map hK hf htr'
  show (P.map fun c : Curve => c.map g).map (fun c : Curve => c.map f) =
    P.map fun c : Curve => c.map (f ∘ g)
  rw [AEMeasurable.map_map_of_aemeasurable hfm hgm']
  refine Measure.map_congr ?_
  filter_upwards [htr] with c hc
  exact map_map hK hK hc hg hgm hf

/-- **Step (a').** Reading a chamber law inside another chamber is reading it in the image
chamber. -/
theorem inChart_comp {P : Measure Curve} (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P)
    (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half) (C D : Chamber) (hC : C.marked) (hCh : C.U ⊆ half)
    (hD : D.marked) (hDh : D.U ⊆ half) :
    ∃ C' : Chamber, C'.marked ∧ C'.U ⊆ C.U ∧
      inChart C.chart (inChart D.chart P) = inChart C'.chart P := by
  have hCc : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hC
  have hDc : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD
  have hCp : pole ∉ C.U := fun h => pole_not_mem_half (hCh h)
  have hcomp := stripChart_comp hCp hCc hDc hDh
  have hsub : C.chart '' D.U ⊆ C.U :=
    (image_mono hDh).trans hCc.1.1.1.2.2.1.mapsTo.image_subset
  refine ⟨⟨C.chart '' D.U, C.chart D.enter, C.chart D.leave⟩, ⟨_, hcomp⟩, hsub, ?_⟩
  rw [inChart_inChart htr hCc.1.1.2 hDc.1.1.2 (chart_mapsTo hDc hDh)]
  exact inChart_eq_of_stripChart hdil htr (fun h => hCp (hsub h)) hcomp
    (Classical.epsilon_spec
      (p := fun f => StripChart f (C.chart '' D.U) (C.chart D.enter) (C.chart D.leave))
      ⟨_, hcomp⟩)

end IGBlueprint.Lib.N17_2Comp
