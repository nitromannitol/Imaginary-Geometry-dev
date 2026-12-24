import IGBlueprint.Lib.N11_4Rdd2Ana
import IGBlueprint.Lib.N11_1FinAffB
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Node 11.4, `FacFull`: functions with an analytic graph, and the affinity of two kernels

`meas_graph`: a function on an analytic set with an analytic graph is measurable (separation of analytic sets). `Ana.push`: analytic sets over
the subtype `V` are analytic. `meas_map`: images of measures under a family of maps. `meas_af`: the affinity is measurable in the two laws. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_1FinAff (aff af aff_density)

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-! ### Analytic sets over the subtype -/

theorem push {V : Set Z} (hV : Ana V) {S : Set (V × Y)} (hS : Ana S) : Ana {q : Z × Y | ∃ h : q.1 ∈ V, ((⟨q.1, h⟩ : V), q.2) ∈ S} := by
  obtain ⟨W, i, j, M, hM, rfl⟩ := hS
  have e : (inferInstance : MeasurableSpace ((V × Y) × W)) =
      MeasurableSpace.comap (fun p : (V × Y) × W => ((p.1.1.1, p.1.2), p.2)) (inferInstance : MeasurableSpace ((Z × Y) × W)) := by
    show MeasurableSpace.prod (MeasurableSpace.prod (MeasurableSpace.comap _ _) _) _ =
      MeasurableSpace.comap _ (MeasurableSpace.prod (MeasurableSpace.prod _ _) _)
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  have hM : MeasurableSet[MeasurableSpace.comap (fun p : (V × Y) × W => ((p.1.1.1, p.1.2), p.2))
      (inferInstance : MeasurableSpace ((Z × Y) × W))] M := by rw [← e]; exact hM
  obtain ⟨M', hM', rfl⟩ := hM
  have h := (hV.preimage (measurable_fst : Measurable (Prod.fst : Z × Y → Z))).inter (hM'.ana.proj)
  convert h using 1
  ext ⟨z, y⟩
  constructor
  · rintro ⟨h, w, hw⟩; exact ⟨h, w, hw⟩
  · rintro ⟨h, w, hw⟩; exact ⟨h, w, hw⟩

/-- **A function on an analytic set with an analytic graph is measurable.** -/
theorem meas_graph [StandardBorelSpace Z] [StandardBorelSpace Y] {V : Set Z} (hV : Ana V) {f : V → Y} {R : Set (V × Y)} (hR : Ana R)
    (h : ∀ z y, (z, y) ∈ R ↔ y = f z) : Measurable f := by
  let _ := upgradeStandardBorel Z
  have key : ∀ B : Set Y, MeasurableSet B → Ana {z : Z | ∃ h : z ∈ V, f ⟨z, h⟩ ∈ B} := fun B hB => by
    have h1 := push hV (hR.inter (measurable_snd hB).ana)
    convert h1.proj using 1
    ext z
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨f ⟨z, h2⟩, h2, (h _ _).2 rfl, h3⟩
    · rintro ⟨y, h2, h3, h4⟩
      refine ⟨h2, ?_⟩
      rw [← (h _ _).1 h3]; exact h4
  intro B hB
  obtain ⟨u, h1, h2, h3⟩ := ((key B hB).analyticSet).measurablySeparable ((key Bᶜ hB.compl).analyticSet) (disjoint_left.2 (by
    rintro z ⟨a, b⟩ ⟨a', b'⟩; exact b' b))
  refine ⟨u, h3, ?_⟩
  ext ⟨z, hz⟩
  constructor
  · intro h4
    by_contra h5
    exact disjoint_left.1 h2 ⟨hz, h5⟩ h4
  · intro h4; exact h1 ⟨hz, h4⟩

/-! ### Images and affinities of kernels -/

/-- The image of a law under a map, both depending on a parameter. -/
theorem meas_map {μ : X → Measure Y} (hμ : Measurable μ) [∀ x, IsProbabilityMeasure (μ x)] {F : X × Y → Z} (hF : Measurable F) :
    Measurable fun x => (μ x).map fun y => F (x, y) := by
  let K : Kernel X Y := ⟨μ, hμ⟩
  have : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩
  have e : (fun x => (μ x).map fun y => F (x, y)) = ⇑((Kernel.id ×ₖ K).map F) := funext fun x => by
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
    rfl
  rw [e]
  exact Kernel.measurable _

/-- **The affinity is measurable in the two laws.** -/
theorem meas_af [StandardBorelSpace Y] {μ ν : X → Measure Y} (hμ : Measurable μ) (hν : Measurable ν) [∀ x, IsProbabilityMeasure (μ x)]
    [∀ x, IsProbabilityMeasure (ν x)] : Measurable fun x => af (μ x) (ν x) := by
  let K : Kernel X Y := ⟨μ, hμ⟩
  let L : Kernel X Y := ⟨ν, hν⟩
  have : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩
  have : IsMarkovKernel L := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ν x))⟩
  let p : X × Y → ℝ≥0 := fun q => (Kernel.rnDeriv K (K + L) q.1 q.2).toNNReal
  let r : X × Y → ℝ≥0 := fun q => (Kernel.rnDeriv L (K + L) q.1 q.2).toNNReal
  have hp : Measurable p := (Kernel.measurable_rnDeriv K (K + L)).ennreal_toNNReal
  have hr : Measurable r := (Kernel.measurable_rnDeriv L (K + L)).ennreal_toNNReal
  have key : ∀ (M : Kernel X Y) [IsMarkovKernel M] (x : X), M x ≪ (K + L) x →
      M x = ((K + L) x).withDensity fun y => ((Kernel.rnDeriv M (K + L) x y).toNNReal : ℝ≥0∞) := fun M _ x h => by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (M x) ((K + L) x) h]
    refine withDensity_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := M) (η := K + L) (a := x), Measure.rnDeriv_lt_top (M x) ((K + L) x)] with y h1 h2
    rw [h1, ENNReal.coe_toNNReal h2.ne]
  have hK : ∀ x, K x ≪ (K + L) x := fun x => Measure.AbsolutelyContinuous.rfl.add_right (L x)
  have hL : ∀ x, L x ≪ (K + L) x := fun x => by
    show L x ≪ K x + L x
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right (K x)
  have fin : ∀ (M : Kernel X Y) [IsMarkovKernel M] (x : X), M x ≪ (K + L) x →
      ∫⁻ y, ((Kernel.rnDeriv M (K + L) x y).toNNReal : ℝ≥0∞) ∂(K + L) x ≠ ∞ := fun M _ x h => by
    have h1 := congrArg (fun m : Measure Y => m univ) (key M x h)
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
    rw [← h1]; exact ENNReal.one_ne_top
  have e : ∀ x, aff (μ x) (ν x) = ∫⁻ y, (NNReal.sqrt (p (x, y) * r (x, y)) : ℝ≥0∞) ∂(K + L) x := fun x => by
    have h1 := aff_density (μ := (K + L) x) (hp.comp (measurable_prodMk_left (x := x))) (hr.comp (measurable_prodMk_left (x := x)))
      (fin K x (hK x)) (fin L x (hL x))
    rw [show μ x = K x from rfl, show ν x = L x from rfl]
    conv_lhs => rw [key K x (hK x), key L x (hL x)]
    exact h1
  have h2 : Measurable fun x => aff (μ x) (ν x) := by
    simp only [e]
    exact Measurable.lintegral_kernel_prod_right' (κ := K + L)
      (f := fun q : X × Y => (NNReal.sqrt (p q * r q) : ℝ≥0∞)) ((NNReal.continuous_sqrt.measurable.comp (hp.mul hr)).coe_nnreal_ennreal)
  exact h2.ennreal_toReal

end IGBlueprint.Lib.N11_4Rfc
