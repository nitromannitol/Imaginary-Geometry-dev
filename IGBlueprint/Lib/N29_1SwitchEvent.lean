import IGBlueprint.Lib.N29_1Crossing
import IGBlueprint.Lib.N29_1SideEvent

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N29_1

/-- Existence of a directed switch is detected by two ordered rational visits. -/
theorem exists_switch_iff_rational {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f)
    {S T : Set ℂ} (hST : SidePair f S T) :
    (∃ t, Switches b S T t) ↔ ∃ q r : ℚ, q < r ∧ b q ∈ S ∧ b r ∈ T := by
  obtain ⟨hS, hT, -, -⟩ := hST.props hf
  constructor
  · rintro ⟨t, hleft, hright⟩
    have hl : (b ⁻¹' S ∩ Iio t).Nonempty := (frequently_nhdsWithin_iff.1 hleft).exists
    have hr : (b ⁻¹' T ∩ Ioi t).Nonempty := (frequently_nhdsWithin_iff.1 hright).exists
    obtain ⟨q, hqS, hqt⟩ := Rat.denseRange_cast.exists_mem_open ((hS.preimage hb).inter isOpen_Iio) hl
    obtain ⟨r, hrT, htr⟩ := Rat.denseRange_cast.exists_mem_open ((hT.preimage hb).inter isOpen_Ioi) hr
    have h : (q : ℝ) < r := hqt.trans htr
    exact ⟨q, r, by exact_mod_cast h, hqS, hrT⟩
  · rintro ⟨q, r, hqr, hqS, hrT⟩
    have h : (q : ℝ) < r := by exact_mod_cast hqr
    obtain ⟨t, -, -, ht⟩ := exists_switch hf hb harc hST h hqS hrT
    exact ⟨t, ht⟩

/-- The existence of a directed switch is measurable from rational-time samples. -/
theorem measurableSet_exists_switch {Ω : Type} [MeasurableSpace Ω] {f b : Ω → ℝ → ℂ}
    (hf : ∀ ω, ProperLine (f ω)) (hb : ∀ ω, Continuous (b ω))
    (harc : ∀ ω u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : ∀ q : ℚ, Measurable fun ω => b ω q) :
    MeasurableSet {ω | ∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t} := by
  have heq : {ω | ∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t} =
      ⋃ q : ℚ, ⋃ r : {r : ℚ // q < r},
        {ω | b ω q ∈ upSet (f ω)} ∩ {ω | b ω r ∈ downSet (f ω)} := by
    ext ω
    rw [mem_ofPred_eq, exists_switch_iff_rational (hf ω) (hb ω) (harc ω) (Or.inl ⟨rfl, rfl⟩)]
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨q, r, hqr, hqS, hrT⟩ => ⟨q, ⟨r, hqr⟩, hqS, hrT⟩,
      fun ⟨q, ⟨r, hqr⟩, hqS, hrT⟩ => ⟨q, r, hqr, hqS, hrT⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r =>
    (measurableSet_mem_upSet hf hfm (hbm q)).inter (measurableSet_mem_downSet hf hfm (hbm r))

/-- A directed crossing has a measurable time on its existence event, given measurable rational
samples of both lines and exclusion of reverse switches. -/
theorem exists_measurable_switchTime {Ω : Type} [MeasurableSpace Ω] {f b : Ω → ℝ → ℂ}
    (hf : ∀ ω, ProperLine (f ω)) (hb : ∀ ω, Continuous (b ω))
    (harc : ∀ ω u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : ∀ q : ℚ, Measurable fun ω => b ω q)
    (hrev : ∀ ω t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t) :
    ∃ τ : Ω → ℝ, Measurable τ ∧
      ∀ ω t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t → τ ω = t := by
  let E := {ω | ∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t}
  let R := fun ω => rationalVisits (b ω) (upSet (f ω))
  have hE : MeasurableSet E := measurableSet_exists_switch hf hb harc hfm hbm
  have hswitch (ω : Ω) (t : ℝ) (ht : Switches (b ω) (upSet (f ω)) (downSet (f ω)) t) :
      (R ω).Nonempty ∧ BddAbove (R ω) ∧ sSup (R ω) = t :=
    switch_eq_sSup_rationalVisits (hf ω) (hb ω) (harc ω) (Or.inl ⟨rfl, rfl⟩) (hrev ω) ht
  have hR : ∀ ω ∈ E, (R ω).Nonempty ∧ BddAbove (R ω) := by
    rintro ω ⟨t, ht⟩
    exact ⟨(hswitch ω t ht).1, (hswitch ω t ht).2.1⟩
  refine ⟨fun ω => if ω ∈ E then sSup (R ω) else 0,
    measurable_rationalVisit_sup hE (fun q => measurableSet_mem_upSet hf hfm (hbm q)) hR, ?_⟩
  intro ω t ht
  change (if ω ∈ E then sSup (R ω) else 0) = t
  rw [ite_eq_left (show ω ∈ E from ⟨t, ht⟩)]
  exact (hswitch ω t ht).2.2

/-- A measurable field of continuous paths gives a measurable real coordinate at the switch. -/
theorem exists_measurable_switchCoord {Ω : Type} [MeasurableSpace Ω] {f b : Ω → ℝ → ℂ}
    (hf : ∀ ω, ProperLine (f ω)) (hb : ∀ ω, Continuous (b ω))
    (harc : ∀ ω u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : Measurable (Function.uncurry b))
    (hrev : ∀ ω t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t) :
    ∃ X : Ω → ℝ, Measurable X ∧
      ∀ ω t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t → X ω = (b ω t).re := by
  obtain ⟨τ, hτm, hτ⟩ := exists_measurable_switchTime hf hb harc hfm
    (fun _ => hbm.comp (measurable_id.prodMk measurable_const)) hrev
  refine ⟨fun ω => (b ω (τ ω)).re,
    Complex.continuous_re.measurable.comp (hbm.comp (measurable_id.prodMk hτm)), ?_⟩
  intro ω t ht
  exact congrArg (fun v => (b ω v).re) (hτ ω t ht)

end IGBlueprint.Lib.N29_1
