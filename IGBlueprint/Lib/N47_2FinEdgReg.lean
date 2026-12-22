import IGBlueprint.Lib.N9_3FinOrient
import IGBlueprint.Lib.N38_1FinRef
import IGBlueprint.Lib.N8_2FinUni
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N6_4FinIncl

/-!
# Node 47.2: charts under maps, and the region of two banks

* `strip_after`: a chart followed by a map which is conformal inside and an embedding on the closure.
* `Spin`: the Möbius maps of the sphere carry charts to charts, also over the point at infinity.
* `region_eq`: two charts with the same ends and the same banks have the same region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

variable {f g Φ S R : SphereMap} {U V : Region} {x y : Sph}

theorem pt_value {z : Sph} (h : z ≠ pole) : pt (value z) = z := N17_2Chart.pt_value h

theorem finite_of {A : Region} (hA : pole ∉ A) {z : Sph} (hz : z ∈ A) : z ≠ pole := fun h => hA (h ▸ hz)

/-- The image of an open set under a map which is conformal in the finite coordinate. -/
theorem open_image (hU : IsOpen U) (hp : pole ∉ U) (hi : InjOn Φ U)
    (hd : ∀ z, pt z ∈ U → Φ (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord Φ) z) : IsOpen (Φ '' U) := by
  have hU' : IsOpen (pt ⁻¹' U) := hU.preimage OnePoint.continuous_coe
  have e : Φ '' U = pt '' (localCoord Φ '' (pt ⁻¹' U)) := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h1 := pt_value (finite_of hp hq)
      have h2 : pt (value q) ∈ U := by rwa [h1]
      exact ⟨_, ⟨value q, h2, rfl⟩, by
        show pt (value (Φ (pt (value q)))) = _
        rw [pt_value (hd _ h2).1, h1]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, hz, (pt_value (hd z hz).1).symm⟩
  rw [e]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' hU'
    (fun z hz => (hd z hz).2.differentiableWithinAt) fun z hz w hw h => ?_)
  have h1 : Φ (pt z) = Φ (pt w) := by rw [← pt_value (hd z hz).1, ← pt_value (hd w hw).1]; exact congrArg pt h
  exact OnePoint.coe_injective (hi hz hw h1)

/-- **A chart followed by a conformal embedding.** -/
theorem strip_after (hf : StripChart f U x y) (hp : pole ∉ U) (hc : ContinuousOn Φ (closure U)) (hi : InjOn Φ (closure U))
    (hd : ∀ z, pt z ∈ U → Φ (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord Φ) z) :
    StripChart (Φ ∘ f) (Φ '' U) (Φ x) (Φ y) := by
  have hcl : MapsTo f (closure half) (closure U) := fun z hz => (N38_1Fin.frontier_strip hf).2.1 ▸ mem_image_of_mem f hz
  obtain ⟨⟨⟨⟨hH, hUr, hb, hfc, hfd⟩, hfcl⟩, hx, hy⟩, hfi⟩ := hf
  have hcomp : ContinuousOn (Φ ∘ f) (closure half) := hc.comp hfcl hcl
  refine ⟨⟨⟨⟨hH, ⟨open_image hUr.1 hp (hi.mono subset_closure) hd, hUr.2.image _ (hc.mono subset_closure)⟩,
    ((hi.mono subset_closure).bijOn_image).comp hb, hcomp.mono subset_closure, fun z hz _ => ?_⟩, hcomp⟩,
    congrArg Φ hx, congrArg Φ hy⟩, hi.comp hfi hcl⟩
  have h1 : ∀ w, pt w ∈ half → f (pt w) = pt (localCoord f w) := fun w hw =>
    (pt_value (finite_of hp (hb.mapsTo hw))).symm
  have h2 := hfd z hz (finite_of hp (hb.mapsTo hz))
  refine ((hd _ (h1 z hz ▸ hb.mapsTo hz)).2.comp z h2).congr_of_eventuallyEq ?_
  filter_upwards [(N1_1.isOpen_half.preimage OnePoint.continuous_coe).mem_nhds hz] with w hw
  exact congrArg (fun q => value (Φ q)) (h1 w hw)

/-- A Möbius map of the sphere: it carries charts to charts. -/
structure Spin (S : SphereMap) : Prop where
  inj : Function.Injective S
  strip : ∀ {f U x y}, StripChart f U x y → StripChart (S ∘ f) (S '' U) (S x) (S y)

theorem Spin.comp (hS : Spin S) (hR : Spin R) : Spin (S ∘ R) :=
  ⟨hS.inj.comp hR.inj, fun hf => by rw [image_comp]; exact hS.strip (hR.strip hf)⟩

theorem spin_of {S' : SphereMap} (hc : Continuous S) (hc' : Continuous S') (h1 : ∀ z, S' (S z) = z) (h2 : ∀ z, S (S' z) = z)
    (hd : ∀ {f U x y}, StripChart f U x y → ∀ z, pt z ∈ half → S (f (pt z)) ≠ pole → DifferentiableAt ℂ (localCoord (S ∘ f)) z) :
    Spin S := by
  have hi : Function.Injective S := Function.LeftInverse.injective h1
  refine ⟨hi, fun {f U x y} hf => ?_⟩
  have h := hd hf
  obtain ⟨⟨⟨⟨hH, hUr, hb, hfc, hfd⟩, hfcl⟩, hx, hy⟩, hfi⟩ := hf
  refine ⟨⟨⟨⟨hH, ⟨?_, hUr.2.image _ hc.continuousOn⟩, hi.injOn.bijOn_image.comp hb, hc.comp_continuousOn hfc, h⟩,
    hc.comp_continuousOn hfcl⟩, congrArg S hx, congrArg S hy⟩, hi.comp_injOn hfi⟩
  rw [image_eq_preimage_of_inverse h1 h2]
  exact hUr.1.preimage hc'

theorem spin_translate (a : ℂ) : Spin (translate a) := by
  have h : ∀ a z, translate (-a) (translate a z) = z := fun a z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg pt (by ring)
  refine spin_of (S' := translate (-a)) (N5_2.continuous_translate _) (N5_2.continuous_translate _) (h a)
    (fun z => by simpa using h (-a) z) fun {f U x y} hf z hz hne => ?_
  have h1 : f (pt z) ≠ pole := fun e => hne (by rw [e]; rfl)
  refine ((hf.1.1.1.2.2.2.2 z hz h1).add_const a).congr_of_eventuallyEq ?_
  have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
  have hc : ContinuousAt (fun w => f (pt w)) z :=
    (hf.1.1.1.2.2.2.1.continuousAt (N1_1.isOpen_half.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt
  filter_upwards [hc.eventually_ne h1] with w hw
  show value (translate a (f (pt w))) = value (f (pt w)) + a
  conv_lhs => rw [← pt_value hw]
  rfl

theorem spin_exchange : Spin exchange := by
  have hc := N17_2Rev.continuous_exchange
  refine spin_of hc hc N3_2.exchange_exchange N3_2.exchange_exchange fun {f U x y} hf z hz hne => ?_
  have hopen : IsOpen (pt ⁻¹' half) := N1_1.isOpen_half.preimage OnePoint.continuous_coe
  have hcont : ∀ w, pt w ∈ half → ContinuousAt (fun w => f (pt w)) w := fun w hw =>
    (hf.1.1.1.2.2.2.1.continuousAt (N1_1.isOpen_half.mem_nhds hw)).comp OnePoint.continuous_coe.continuousAt
  have key : ∀ w, pt w ∈ half → f (pt w) ≠ pole → f (pt w) ≠ pt 0 → DifferentiableAt ℂ (localCoord (exchange ∘ f)) w := by
    intro w hw h1 h2
    have h3 : localCoord f w ≠ 0 := fun h => h2 (by rw [← pt_value h1]; exact congrArg pt h)
    refine ((hf.1.1.1.2.2.2.2 w hw h1).inv h3).neg.congr_of_eventuallyEq ?_
    filter_upwards [(hcont w hw).eventually_ne h1, (hcont w hw).eventually_ne h2] with v h4 h5
    show value (exchange (f (pt v))) = _
    have h6 : value (f (pt v)) ≠ 0 := fun h => h5 (by rw [← pt_value h4, h])
    conv_lhs => rw [← pt_value h4, N59_2Fin.exchange_of_ne h6]
    rfl
  have h0 : f (pt z) ≠ pt 0 := fun h => hne (by rw [h]; exact N59_2Fin.exchange_zero)
  by_cases h1 : f (pt z) = pole
  · set A : Set ℂ := pt ⁻¹' half ∩ {w | f (pt w) ≠ pt 0} with hA
    have hAn : ∀ᶠ w in 𝓝 z, w ∈ A := by
      filter_upwards [hopen.mem_nhds hz, (hcont z hz).eventually_ne h0] with w h2 h3 using ⟨h2, h3⟩
    have hd : DifferentiableOn ℂ (localCoord (exchange ∘ f)) A := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := z) hAn).1 ⟨fun w hw => ?_, ?_⟩
      · refine (key w hw.1.1 (fun h => hw.2 ?_) hw.1.2).differentiableWithinAt
        exact OnePoint.coe_injective (hf.2 (subset_closure hw.1.1) (subset_closure hz) (h.trans h1.symm))
      · exact (N8_2Fin.continuousAt_value_WS hne).comp (f := fun w => exchange (f (pt w))) (hc.continuousAt.comp (hcont z hz))
    exact hd.differentiableAt hAn
  · exact key z hz h1 h0

/-- Two different points go to zero and infinity. -/
theorem exists_spin (h : x ≠ y) : ∃ S, Spin S ∧ S x = pt 0 ∧ S y = pole := by
  have ht : ∀ a : ℂ, translate (-a) (pt a) = pt 0 := fun a => congrArg pt (by ring)
  have h1 : ∀ z : Sph, z ≠ pole → ∃ S, Spin S ∧ S z = pole := fun z hz =>
    ⟨exchange ∘ translate (-value z), spin_exchange.comp (spin_translate _), by
      show exchange (translate _ z) = _
      conv_lhs => rw [← pt_value hz]
      rw [show value (pt (value z)) = value z from rfl, ht, N59_2Fin.exchange_zero]⟩
  obtain ⟨S, hS, e⟩ : ∃ S, Spin S ∧ S y = pole := by
    by_cases hy : y = pole
    · refine ⟨translate 0, spin_translate _, by rw [hy]; rfl⟩
    · exact h1 y hy
  have hx : S x ≠ pole := fun h' => h (hS.inj (h'.trans e.symm))
  refine ⟨translate (-value (S x)) ∘ S, (spin_translate _).comp hS, ?_, ?_⟩
  · show translate _ (S x) = _
    conv_lhs => rw [← pt_value hx]
    exact ht _
  · show translate _ (S y) = _
    rw [e]; rfl

theorem strip_ne (hf : StripChart f U x y) : x ≠ y := fun h =>
  OnePoint.coe_ne_infty (0 : ℂ) (hf.2 N17_2Chart.pt_zero_mem N17_2Chart.pole_mem (hf.1.2.1.trans (h.trans hf.1.2.2.symm)))

/-- **The region is determined by the two banks.** -/
theorem region_eq (hf : StripChart f U x y) (hg : StripChart g V x y) (hb : ∀ s, bank f s = bank g s) : U = V := by
  obtain ⟨S, hS, h1, h2⟩ := exists_spin (strip_ne hf)
  have hf' := hS.strip hf
  have hg' := hS.strip hg
  rw [h1, h2] at hf' hg'
  have h := N9_3Fin.region_unique hf' hg' fun s => by
    unfold bank at hb ⊢
    rw [image_comp, image_comp, hb s]
  exact hS.inj.image_injective h

end IGBlueprint.Lib.N47_2Fin
