import IGBlueprint.Lib.N77_3FinMea
import IGBlueprint.Lib.N29_12FinSelect

/-!
# Node 77.3: a measurable choice of the chart of the retained paths

`charts_meas`: the relation `Charts` is Borel. `exists_charts`: a measurable choice. `drawn`: the law of the chord without
weights in the chosen chart, as a kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

namespace Sup

/-- Positivity off a closed set. -/
theorem meas_offp {P X : Type} [MeasurableSpace P] [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X]
    {Φ : P → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : Continuous φ) (hm : ∀ x, Measurable fun p => Φ p x)
    (hc : ∀ p, Continuous (Φ p)) : MeasurableSet {p | ∀ x, 0 < φ x → 0 < Φ p x} := by
  have e : {p | ∀ x, 0 < φ x → 0 < Φ p x} = ⋂ n : ℕ, {p | ∀ x ∈ {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ φ x}, 0 < Φ p x} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h n x hx
      exact h x (lt_of_lt_of_le (ENNReal.inv_pos.2 (by finiteness)) hx)
    · intro h x hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx.ne'
      exact h n x ((ENNReal.inv_le_inv.2 le_self_add).trans hn.le)
  rw [e]
  exact MeasurableSet.iInter fun n => meas_pos (isClosed_le continuous_const hφ).isCompact hm hc

abbrev Par : Type := (Curve × Curve) × Maps

theorem at_meas (p : HP) : Measurable fun x : Par => x.2 p :=
  have _hbs : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun g : Maps => g p := (continuous_eval_const p).measurable
  h.comp measurable_snd

theorem fin1_meas : Measurable fun x : Par => x.1.1.finish :=
  (N1_1.measurable_run 1).comp (measurable_fst.comp measurable_fst)

theorem fin2_meas : Measurable fun x : Par => x.1.2.finish :=
  (N1_1.measurable_run 1).comp (measurable_snd.comp measurable_fst)

theorem at_comp {F : (Curve × Curve) × Sph → ℝ≥0∞} (hF : Measurable F) (p : HP) : Measurable fun x : Par => F (x.1, x.2 p) :=
  have h : Measurable fun x : Par => (x.1, x.2 p) := measurable_fst.prodMk (at_meas p)
  hF.comp h

theorem gap_at (p : HP) : Measurable fun x : Par => gapE x.1 (x.2 p) :=
  at_comp (F := fun x => gapE x.1 x.2) gapE_meas p

theorem half_pos {p : Sph} : 0 < infEDist p (halfᶜ : Set Sph) ↔ p ∈ half := by
  rw [pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero, N17_2Far.isOpen_half.isClosed_compl.closure_eq]
  simp

theorem eq_meas {f g : Par → Sph} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have e : {x | f x = g x} = {x | edist (f x) (g x) = 0} := by ext x; simp
  rw [e]
  exact measurableSet_eq_fun (hf.edist hg) measurable_const

theorem single_meas (e : HP) : MeasurableSet {x : Par | ∀ p : HP, x.2 p = x.2 e → p.1 = e.1} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h := meas_offp (P := Par) (Φ := fun x p => edist (x.2 p) (x.2 e)) (φ := fun p : HP => edist p.1 e.1)
    (continuous_subtype_val.edist continuous_const) (fun p => (at_meas p).edist (at_meas e)) fun x => x.2.continuous.edist continuous_const
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, pos_iff_ne_zero, ne_eq, edist_eq_zero]
  exact ⟨fun h p => mt (h p), fun h p h1 => by
    by_contra h2; exact h p h2 h1⟩

end Sup

open Sup

/-- **The relation is Borel.** -/
theorem charts_meas : MeasurableSet Charts := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hh : MeasurableSet (half : Set Sph) := N17_2Far.isOpen_half.measurableSet
  have h1 : MeasurableSet {x : Par | ∀ p : HP, p.1 ∈ half → x.2 p ∈ half \ kept x.1} := by
    have h := meas_offp (P := Par) (Φ := fun x p => gapE x.1 (x.2 p)) (φ := fun p : HP => infEDist p.1 (halfᶜ : Set Sph))
      (continuous_infEDist.comp continuous_subtype_val) gap_at fun x => (gapE_cont x.1).comp x.2.continuous
    simpa only [half_pos, gapE_pos] using h
  have h2 : MeasurableSet {x : Par | ∀ p : HP, p.1 ∉ half → x.2 p ∉ half \ kept x.1} := by
    have h := meas_zero (P := Par) (Φ := fun x p => gapE x.1 (x.2 p)) (Q := {p : HP | p.1 ∉ half})
      gap_at fun x => (gapE_cont x.1).comp x.2.continuous
    simpa only [mem_ofPred_eq, ← gapE_pos, pos_iff_ne_zero, ne_eq, not_not] using h
  have h3 : MeasurableSet {x : Par | ∀ p r : HP, p.1 ∈ half → r.1 ∈ half → x.2 p = x.2 r → p = r} := by
    have h := meas_offp (P := Par) (X := HP × HP) (Φ := fun x y => edist (x.2 y.1) (x.2 y.2))
      (φ := fun y => infEDist y.1.1 (halfᶜ : Set Sph) ⊓ (infEDist y.2.1 (halfᶜ : Set Sph) ⊓ edist y.1.1 y.2.1))
      ((continuous_infEDist.comp (continuous_subtype_val.comp continuous_fst)).min
        ((continuous_infEDist.comp (continuous_subtype_val.comp continuous_snd)).min ((continuous_subtype_val.comp continuous_fst).edist (continuous_subtype_val.comp continuous_snd))))
      (fun y => (at_meas y.1).edist (at_meas y.2)) fun x =>
        (x.2.continuous.comp continuous_fst).edist (x.2.continuous.comp continuous_snd)
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, lt_inf_iff, half_pos, pos_iff_ne_zero, ne_eq, edist_eq_zero, Prod.forall]
    exact ⟨fun h p r ⟨a, b, c⟩ e => c (congrArg Subtype.val (h p r a b e)), fun h p r a b e => by
      by_contra c; exact h p r ⟨a, b, fun h' => c (Subtype.ext h')⟩ e⟩
  have h4 := (single_meas ⟨pt 0, pt_zero_mem⟩).inter (single_meas ⟨pole, pole_mem⟩)
  have h5 : {x : Par | ∀ p : HP, (x.2 p = x.2 ⟨pt 0, pt_zero_mem⟩ → p.1 = pt 0) ∧ (x.2 p = x.2 ⟨pole, pole_mem⟩ → p.1 = pole)} =
      {x : Par | ∀ p : HP, x.2 p = x.2 ⟨pt 0, pt_zero_mem⟩ → p.1 = pt 0} ∩
        {x : Par | ∀ p : HP, x.2 p = x.2 ⟨pole, pole_mem⟩ → p.1 = pole} := by
    ext x; exact forall_and
  rw [← h5] at h4
  exact (fin1_meas hh).inter ((fin2_meas hh).inter ((eq_meas (at_meas _) fin1_meas).inter
    ((eq_meas (at_meas _) fin2_meas).inter ((measurable_snd hol_meas).inter (h1.inter (h2.inter (h3.inter h4)))))))

/-- **A measurable choice of the chart.** -/
theorem exists_charts (ν : Measure (Curve × Curve)) [IsFiniteMeasure ν] :
    ∃ G : Curve × Curve → Maps, Measurable G ∧ ∀ᵐ z ∂ν, (∃ g, (z, g) ∈ Charts) → (z, G z) ∈ Charts := by
  have : Nonempty Maps := ⟨⟨fun p => p.1, continuous_subtype_val⟩⟩
  exact N29_12Fin.exists_selection charts_meas.analyticSet ν

/-- The image of a path depends measurably on the map. -/
theorem image_meas : Measurable fun x : Maps × Curve => x.2.map (ext x.1) := by
  have hc : Continuous fun x : Maps × RawCurve => (x.1.comp ((⟨foldK, foldK_cont⟩ : C(Sph, HP)).comp x.2) : RawCurve) := by
    exact continuous_fst.compCM ((ContinuousMap.continuous_postcomp _).comp continuous_snd)
  have e : (fun x : Maps × Curve => x.2.map (ext x.1)) =
      (fun x : Maps × RawCurve => Curve.ofRaw (x.1.comp ((⟨foldK, foldK_cont⟩ : C(Sph, HP)).comp x.2))) ∘
        fun x : Maps × Curve => (x.1, x.2.rep) := by
    funext x
    rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) (ext_cont x.1).continuousOn]
    rfl
  rw [e]
  have h1 : Measurable fun x : Maps × RawCurve => (x.1.comp ((⟨foldK, foldK_cont⟩ : C(Sph, HP)).comp x.2) : RawCurve) :=
    hc.measurable
  have h2 : Measurable fun x : Maps × Curve => (x.1, x.2.rep) :=
    measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  exact (CurveBorel.continuous_ofRaw.measurable.comp h1).comp h2

/-- **The chord without weights in the chosen chart.** -/
def drawn (μ : Measure Curve) [IsProbabilityMeasure μ] {G : Curve × Curve → Maps} (hG : Measurable G) :
    Kernel (Curve × Curve) Curve where
  toFun z := μ.map fun x => x.map (ext (G z))
  measurable' := by
    have hm : Measurable fun y : (Curve × Curve) × Curve => y.2.map (ext (G y.1)) :=
      image_meas.comp ((hG.comp measurable_fst).prodMk measurable_snd)
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ z, (μ.map fun x => x.map (ext (G z))) s = μ (Prod.mk z ⁻¹' ((fun y : (Curve × Curve) × Curve => y.2.map (ext (G y.1))) ⁻¹' s)) :=
      fun z => Measure.map_apply (hm.comp measurable_prodMk_left) hs
    simp only [h1]
    exact measurable_measure_prodMk_left (hm hs)

theorem drawn_ae {μ : Measure Curve} [IsProbabilityMeasure μ] {G : Curve × Curve → Maps} (hG : Measurable G)
    {N : Set Curve} (hN : MeasurableSet N) (z : Curve × Curve) :
    (∀ᵐ m ∂drawn μ hG z, m ∈ N) ↔ ∀ᵐ x ∂μ, x.map (ext (G z)) ∈ N :=
  ae_map_iff (image_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable hN

instance {μ : Measure Curve} [IsProbabilityMeasure μ] {G : Curve × Curve → Maps} (hG : Measurable G) :
    IsMarkovKernel (drawn μ hG) :=
  ⟨fun z => inferInstanceAs (IsProbabilityMeasure (μ.map fun x => x.map (ext (G z))))⟩

end IGBlueprint.Lib.N77_3Fin
