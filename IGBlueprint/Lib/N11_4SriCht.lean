import IGBlueprint.Lib.N3_2ChartUnique
import IGBlueprint.Lib.N11_4Rdd2Ana
import IGBlueprint.Lib.N11_4RgdFam

/-! # Node 11.4, `CodeStep`: charts and components

`ana_ext`: the maps which are charts of their picture are an analytic set (witness: the holomorphic function). `comp_iff`: the picture of the half plane under a chart is
a component of the complement of `K` iff it misses `K`, if the boundary goes to `K`. `comp_sub`: it lies in a component which it meets. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4Rdd2

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

/-- `ext_of_upper` for a map which is injective inside only. -/
theorem ext_upper {f : SphereMap} {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u H) (he : ∀ z ∈ H, f (pt z) = pt (u z)) (hc : ContinuousOn f (closure half))
    (hi : InjOn f half) : Extended f half (f '' half) := by
  have hI : InjOn u H := fun z hz w hw e =>
    OnePoint.coe_injective (hi (N6_6.pt_mem_half hz) (N6_6.pt_mem_half hw) (show f (pt z) = f (pt w) by rw [he _ hz, he _ hw, e]))
  have hO : IsOpen (f '' half) := by
    have h : f '' half = pt '' (u '' H) := by
      unfold half
      rw [image_image, image_image]
      exact image_congr he
    rw [h]
    exact OnePoint.isOpenMap_coe _ (open_upper_image hd hI)
  have hR := N1_2.isRegion_half
  have hfc := hc.mono (show half ⊆ closure half from subset_closure)
  refine ⟨⟨hR, ⟨hO, hR.2.image f hfc⟩, ⟨mapsTo_image _ _, hi, surjOn_image _ _⟩, hfc, ?_⟩, hc⟩
  intro z hz _
  have hz' : z ∈ H := N6_6.mem_of_pt_mem_half hz
  refine (hd.differentiableAt (N1_1.isOpen_H.mem_nhds hz')).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
  change value (f (pt w)) = u w
  rw [he _ hw]; rfl

theorem inj_half : MeasurableSet {F : BankMap | InjOn (fillChart F) half} := by
  let W := {p : H × H | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  let : LocallyCompactSpace W := ho.locallyCompactSpace
  have h := all_open (X := BankMap) (Y := W) (p := fun F p => F (upperPt p.1.1) ≠ F (upperPt p.1.2)) (isOpen_ne_fun (by fun_prop) (by fun_prop))
  refine (congrArg MeasurableSet (Set.ext fun F => ?_)).mp h
  constructor
  · rintro h _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [fill_at _ (subset_closure (N6_6.pt_mem_half hz)), fill_at _ (subset_closure (N6_6.pt_mem_half hw))] at e
    by_contra hne
    exact h ⟨(⟨z, hz⟩, ⟨w, hw⟩), fun e' => hne (congrArg (fun z : H => pt z) e')⟩ e
  · intro h p e
    refine p.2 (Subtype.ext (OnePoint.coe_injective (h (N6_6.pt_mem_half p.1.1.2) (N6_6.pt_mem_half p.1.2.2) ?_)))
    exact (fill_at F (subset_closure (N6_6.pt_mem_half p.1.1.2))).trans (e.trans (fill_at F (subset_closure (N6_6.pt_mem_half p.1.2.2))).symm)

instance : StandardBorelSpace UpperMap := inferInstance

/-- **The charts into the half plane.** -/
theorem ana_ext : Ana {F : BankMap | Extended (fillChart F) half (fillChart F '' half) ∧ fillChart F '' half ⊆ half} := by
  have h1 : MeasurableSet {x : BankMap × UpperMap | DifferentiableOn ℂ (upperVal x.2) H} := measurable_snd analytic_closed.measurableSet
  have h2 : MeasurableSet {x : BankMap × UpperMap | ∀ z : H, x.1 (upperPt z) = pt (x.2 z)} :=
    all_closed fun z => isClosed_eq (by fun_prop) (OnePoint.continuous_coe.comp (by fun_prop))
  have h3 : MeasurableSet {x : BankMap × UpperMap | ∀ z : H, x.1 (upperPt z) ∈ half} := all_open (N1_1.isOpen_half.preimage (by fun_prop))
  have h4 : MeasurableSet {x : BankMap × UpperMap | InjOn (fillChart x.1) half} := measurable_fst inj_half
  refine (congrArg Ana (Set.ext fun F => ?_)).mp ((h1.inter (h2.inter (h3.inter h4))).ana.proj)
  have ev : ∀ z : H, fillChart F (pt z) = F (upperPt z) := fun z => fill_at _ (subset_closure (N6_6.pt_mem_half z.2))
  constructor
  · rintro ⟨u, a1, a2, a3, a4⟩
    refine ⟨ext_upper a1 (fun z hz => ?_) (fill_cont F) a4, ?_⟩
    · rw [ev ⟨z, hz⟩]; unfold upperVal; rw [dite_eq_left hz]; exact a2 ⟨z, hz⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [ev ⟨z, hz⟩]; exact a3 ⟨z, hz⟩
  · rintro ⟨⟨⟨-, -, hb, hc, hd⟩, -⟩, hs⟩
    have np : ∀ z ∈ H, fillChart F (pt z) ≠ pole := fun z hz e =>
      N17_2Comp.pole_not_mem_half (e ▸ hs (mem_image_of_mem _ (N6_6.pt_mem_half hz)))
    have hD : DifferentiableOn ℂ (localCoord (fillChart F)) H := fun z hz => (hd z (N6_6.pt_mem_half hz) (np z hz)).differentiableWithinAt
    refine ⟨⟨fun z => localCoord (fillChart F) z, hD.continuousOn.domRestrict⟩, ?_, fun z => ?_, fun z => ?_, hb.2.1⟩
    · exact hD.congr fun z hz => dite_eq_left hz
    · rw [← ev z]
      show _ = pt (value (fillChart F (pt z)))
      obtain ⟨w, -, e⟩ := hs (mem_image_of_mem _ (N6_6.pt_mem_half z.2))
      rw [← e]; rfl
    · rw [← ev z]; exact hs (mem_image_of_mem _ (N6_6.pt_mem_half z.2))

/-! ### Components -/

variable {f : SphereMap} {K : Set Sph}

/-- **The picture of the half plane is a component.** -/
theorem comp_iff (hE : Extended f half (f '' half)) (hs : f '' half ⊆ half) (hb : ∀ p ∈ closure half, p ∉ half → f p ∈ K ∪ halfᶜ) :
    IsComp (half \ K) (f '' half) ↔ ∀ p ∈ half, f p ∉ K := by
  constructor
  · rintro ⟨q, hq, e⟩ p hp hK
    have h : f p ∈ connectedComponentIn (half \ K) q := e ▸ mem_image_of_mem f hp
    exact (connectedComponentIn_subset _ _ h).2 hK
  · intro h
    obtain ⟨p, hp⟩ := N1_2.isRegion_half.2.1
    have hA : f '' half ⊆ half \ K := by rintro _ ⟨r, hr, rfl⟩; exact ⟨hs (mem_image_of_mem f hr), h r hr⟩
    have hm : f p ∈ half \ K := hA (mem_image_of_mem f hp)
    refine ⟨f p, hm, Subset.antisymm (hE.1.2.1.2.isPreconnected.subset_connectedComponentIn (mem_image_of_mem f hp) hA) ?_⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hE.1.2.1.1 ⟨f p, mem_connectedComponentIn hm, mem_image_of_mem f hp⟩ ?_
    rintro r ⟨hr, hr'⟩
    have hc : closure (f '' half) ⊆ f '' closure half :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hE.2).isClosed
    obtain ⟨q, hq, rfl⟩ := hc hr
    by_cases hqh : q ∈ half
    · exact mem_image_of_mem f hqh
    · have h1 := connectedComponentIn_subset _ _ hr'
      rcases hb q hq hqh with h2 | h2
      · exact absurd h2 h1.2
      · exact absurd h1.1 h2

/-- A connected set which misses the boundary lies in a component as soon as it meets its closure. -/
theorem comp_sub {A V U : Set Sph} (hV : IsComp A V) (hU : IsOpen U) (cU : IsPreconnected U) (hUA : U ⊆ A) :
    U ⊆ V ↔ (U ∩ closure V).Nonempty ∨ U = ∅ := by
  obtain ⟨q, hq, rfl⟩ := hV
  constructor
  · intro h
    rcases U.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · exact Or.inr h0
    · exact Or.inl ⟨p, hp, subset_closure (h hp)⟩
  · rintro (⟨p, hp, hp'⟩ | rfl)
    · obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hp' U hU hp
      have := cU.subset_connectedComponentIn hr hUA
      rwa [← connectedComponentIn_eq hr'] at this
    · exact empty_subset _

end IGBlueprint.Lib.N11_4Sri
