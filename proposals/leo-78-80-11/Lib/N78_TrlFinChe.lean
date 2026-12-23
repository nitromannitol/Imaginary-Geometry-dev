import IGBlueprint.Lib.N78_TrlFinSed
import IGBlueprint.Lib.N78_TrlFinAux

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 8637 to 8726, 8752 to 8771, with text and names unchanged,
over the common words `N78_1FinWrd`. The chart of the lens is measurable. -/

section
/-! `ChartEval` of the root of `base_measurable` (node 78.1): the chart of the chosen lens is measurable in the pair at each
point of the closed half plane, on the set where the lens exists. The data of a lens used for `SeedMeasurable` carry the
chart, and a valid lens has this chart. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function Bornology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The chart of the chosen lens on the closed half plane is the chart of the data. -/
theorem lens_chart_data {x : DirectedPair} {w : Wt} (hw : Wit x w) {e : Exp} {j : Bool} {d : Dt}
    (hd : Data (lineF e j w) (lineG e j w) (e.logSeed j) d) : ∀ z : Kh, (lensOf e x j).chart z.1 = d.c z := by
  obtain ⟨l', hi', hlift, hz'⟩ := lens_of_data (core_line hw e j) hd
  have hex : ∃ l, lensProp e x j l := (exists_lens_iff hw e j).2 ⟨d, hd⟩
  have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hex
  obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j _).1 hL
  have heq := lens_eq (core_line hw e j) hi hi' hzd hz' hu d.u.2 h1 hd.seed.1 hz
    ((hlift d.u).trans hd.seed.2)
  have key : ∀ v : Hs, (lensOf e x j).chart (kh v).1 = d.c (kh v) := by
    intro v
    have hv : pt v.1 ∈ half := ⟨v.1, v.2, rfl⟩
    show (lensOf e x j).chart (pt v.1) = d.c (kh v)
    rw [heq (subset_closure hv), hd.chart v]
    obtain ⟨y, -, hy⟩ := hi'.1.2.1 hv
    have h2 : packed (unpack (l'.chart (pt v.1))) = l'.chart (pt v.1) :=
      Classical.epsilon_spec (p := fun z => packed z = l'.chart (pt v.1)) ⟨y, hy⟩
    rw [← h2]
    exact congrArg packed (hlift v)
  have hdense : Dense (range kh) := by
    rw [Subtype.dense_iff]
    intro q hq
    refine closure_mono ?_ hq
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨kh ⟨v, hv⟩, ⟨_, rfl⟩, rfl⟩
  have hc : Continuous fun z : Kh => (lensOf e x j).chart z.1 := hi.1.2.2.1.domRestrict
  have h := Continuous.ext_on hdense hc d.c.continuous (by
    rintro _ ⟨v, rfl⟩
    exact key v)
  exact fun z => congrFun h z

/-- **`ChartEval` of node 78.1.** -/
theorem chartEval (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (e : Exp) (j : Bool) :
    ∀ z ∈ closure half,
      AEMeasurable (fun x => (lensOf e x j).chart z) (P.restrict {x | ∃ l, lensProp e x j l}) := by
  intro z hz
  have : IsProbabilityMeasure P := hP.1
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have h1 := (seedMeasurable p P hP e j).1
  refine NullMeasurable.aemeasurable fun U hU => ?_
  have hu : Measurable fun q : DirectedPair × Wt × Dt => q.2.2.c ⟨z, hz⟩ :=
    (continuous_eval_const (F := C(Kh, Sph)) (⟨z, hz⟩ : Kh)).measurable.comp measurable_snd.snd.fst.snd
  have hB := ((meas_graph e j).inter (hu hU)).analyticSet_image (measurable_fst (α := DirectedPair) (β := Wt × Dt))
  have e2 : ((fun x => (lensOf e x j).chart z) ⁻¹' U ∩ {x | ∃ l, lensProp e x j l} : Set DirectedPair) =ᵐ[P]
      Prod.fst '' (Graph e j ∩ (fun q : DirectedPair × Wt × Dt => q.2.2.c ⟨z, hz⟩) ⁻¹' U) := by
    filter_upwards [ae_good p P hP] with x hx
    obtain ⟨w, hw, -⟩ := wit_of_good hx
    apply propext
    constructor
    · rintro ⟨hU', h⟩
      obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
      refine ⟨(x, w, d), ⟨⟨hw, hd⟩, ?_⟩, rfl⟩
      show d.c ⟨z, hz⟩ ∈ U
      rw [← lens_chart_data hw hd ⟨z, hz⟩]; exact hU'
    · rintro ⟨⟨y, w', d⟩, ⟨⟨hw', hd⟩, hmem⟩, rfl⟩
      refine ⟨?_, (exists_lens_iff hw' e j).2 ⟨d, hd⟩⟩
      show (lensOf e y j).chart z ∈ U
      rw [lens_chart_data hw' hd ⟨z, hz⟩]; exact hmem
  have h3 : NullMeasurableSet ((fun x => (lensOf e x j).chart z) ⁻¹' U ∩ {x | ∃ l, lensProp e x j l}) P :=
    (InteractingSLE.analyticSet_nullMeasurableSet hB P).congr e2.symm
  obtain ⟨T, -, hTm, hTe⟩ := h3.exists_measurable_superset_ae_eq
  refine hTm.nullMeasurableSet.congr ?_
  refine (ae_restrict_iff'₀ h1).2 ?_
  filter_upwards [hTe] with x hx hxS
  have h4 : (x ∈ T) = (x ∈ (fun x => (lensOf e x j).chart z) ⁻¹' U ∩ {x | ∃ l, lensProp e x j l}) := hx
  apply propext
  show x ∈ T ↔ x ∈ (fun x => (lensOf e x j).chart z) ⁻¹' U
  rw [h4]
  exact and_iff_left hxS


end IGBlueprint.SeedM
end

section
/-! Four parts of `base_measurable` (node 78.1) are theorems: `OrderedAe`, `LensMeas`, `SeedMeas`, `ChartEval`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.E3

theorem orderedAe : OrderedAe := fun p P _ hP => IGBlueprint.SeedM.ae_good p P hP

theorem lensMeas : LensMeas := fun p P _ hP e j => (IGBlueprint.SeedM.seedMeasurable p P hP e j).1

theorem seedMeas : SeedMeas := fun p P _ hP e j => (IGBlueprint.SeedM.seedMeasurable p P hP e j).2.1

theorem chartEvalMeas : ChartEval := fun p P _ hP e j => IGBlueprint.SeedM.chartEval p P hP e j


end IGBlueprint.E3
end
