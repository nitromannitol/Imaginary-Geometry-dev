import IGBlueprint.Lib.N69_4FinUseRfn
import IGBlueprint.Lib.N69_1FinRnd

/-!
# Gap by gap: the tests met in order form a measurable event

`meas_rch`: for a continuous process `Γ` which is measurable at each time, the event `RchF D (Γ ω) c (a ω) l` is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (hitsF)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

variable {Ω : Type} [MeasurableSpace Ω] {Γ : Ω → ℝ → Sph} {a : Ω → ℝ} {c : ℝ} {E : Set Sph}

/-- A continuous path meets a closed set on an interval if its distance along rational times has infimum zero. -/
theorem hit_iff {G : ℝ → Sph} (hG : Continuous G) (hE : IsClosed E) {a c : ℝ} (hac : a ≤ c) :
    (∃ t ∈ Icc a c, G t ∈ E) ↔ ⨅ q : ℚ, infEDist (G (max a (min c q))) E = 0 := by
  have hcl : Continuous fun t : ℝ => infEDist (G (max a (min c t))) E := continuous_infEDist.comp (hG.comp (by fun_prop))
  have hmem : ∀ t : ℝ, max a (min c t) ∈ Icc a c := fun t => ⟨le_max_left _ _, max_le hac (min_le_left _ _)⟩
  constructor
  · rintro ⟨t, ht, h⟩
    refine le_antisymm (le_of_forall_gt fun ε hε => ?_) zero_le
    have h0 : infEDist (G (max a (min c t))) E < ε := by
      rw [min_eq_right ht.2, max_eq_right ht.1, infEDist_zero_of_mem h]; exact hε
    obtain ⟨_, h2, q, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty _ (isOpen_lt hcl continuous_const) ⟨t, h0⟩
    exact (iInf_le _ q).trans_lt h2
  · intro h
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hac) (continuous_infEDist (s := E) |>.comp hG).continuousOn
    refine ⟨t, ht, ?_⟩
    rw [← hE.closure_eq, mem_closure_iff_infEDist_zero]
    exact le_antisymm ((le_iInf fun q : ℚ => hm (hmem q)).trans h.le) zero_le

theorem meas_at (hΓ : ∀ t, Measurable fun ω => Γ ω t) (hc : ∀ ω, Continuous (Γ ω)) {τ : Ω → ℝ} (hτ : Measurable τ) : Measurable fun ω => Γ ω (τ ω) := by
  have h : Measurable (Function.uncurry fun (t : ℝ) ω => Γ ω t) := measurable_uncurry_of_continuous_of_measurable (fun ω => hc ω) hΓ
  exact h.comp (hτ.prodMk measurable_id)

theorem meas_hit (hΓ : ∀ t, Measurable fun ω => Γ ω t) (hc : ∀ ω, Continuous (Γ ω)) (ha : Measurable a) (hE : IsClosed E) (c : ℝ) :
    MeasurableSet {ω | ∃ t ∈ Icc (a ω) c, Γ ω t ∈ E} := by
  have e : {ω | ∃ t ∈ Icc (a ω) c, Γ ω t ∈ E} = {ω | a ω ≤ c} ∩ {ω | ⨅ q : ℚ, infEDist (Γ ω (max (a ω) (min c q))) E = 0} := by
    ext ω; constructor
    · rintro ⟨t, ht, h⟩; exact ⟨ht.1.trans ht.2, (hit_iff (hc ω) hE (ht.1.trans ht.2)).1 ⟨t, ht, h⟩⟩
    · rintro ⟨h1, h2⟩; exact (hit_iff (hc ω) hE h1).2 h2
  rw [e]
  refine (measurableSet_le ha measurable_const).inter (measurableSet_eq_fun (Measurable.iInf fun q => ?_) measurable_const)
  exact continuous_infEDist.measurable.comp (meas_at hΓ hc (ha.max measurable_const))

/-- The first hit is attained. -/
theorem hit_least {G : ℝ → Sph} (hG : Continuous G) (hE : IsClosed E) {a c : ℝ} (h : ∃ t ∈ Icc a c, G t ∈ E) :
    IsLeast {t ∈ Icc a c | G t ∈ E} (sInf {t ∈ Icc a c | G t ∈ E}) := by
  have hc : IsCompact {t ∈ Icc a c | G t ∈ E} := isCompact_Icc.inter_right (hE.preimage hG)
  exact hc.isLeast_sInf (by obtain ⟨t, ht, h⟩ := h; exact ⟨t, ht, h⟩)

theorem meas_first (hΓ : ∀ t, Measurable fun ω => Γ ω t) (hc : ∀ ω, Continuous (Γ ω)) (ha : Measurable a) (hE : IsClosed E) (c : ℝ) :
    Measurable fun ω => sInf {t ∈ Icc (a ω) c | Γ ω t ∈ E} := by
  refine measurable_of_Iic fun r => ?_
  have e : (fun ω => sInf {t ∈ Icc (a ω) c | Γ ω t ∈ E}) ⁻¹' Iic r = {ω | ∃ t ∈ Icc (a ω) (min c r), Γ ω t ∈ E} ∪
      ({ω | ∃ t ∈ Icc (a ω) c, Γ ω t ∈ E}ᶜ ∩ {_ω | (0 : ℝ) ≤ r}) := by
    ext ω
    by_cases h : ∃ t ∈ Icc (a ω) c, Γ ω t ∈ E
    · have hl := hit_least (hc ω) hE h
      constructor
      · intro h1; exact Or.inl ⟨_, ⟨hl.1.1.1, le_min hl.1.1.2 h1⟩, hl.1.2⟩
      · rintro (⟨t, ht, h2⟩ | h2)
        · exact (hl.2 ⟨⟨ht.1, ht.2.trans (min_le_left _ _)⟩, h2⟩).trans (ht.2.trans (min_le_right _ _))
        · exact absurd h h2.1
    · have h0 : {t ∈ Icc (a ω) c | Γ ω t ∈ E} = ∅ := eq_empty_of_forall_notMem fun t ht => h ⟨t, ht.1, ht.2⟩
      show sInf {t ∈ Icc (a ω) c | Γ ω t ∈ E} ≤ r ↔ _
      rw [h0, Real.sInf_empty]
      refine ⟨fun h1 => Or.inr ⟨h, h1⟩, ?_⟩
      rintro (⟨t, ht, h2⟩ | h2)
      · exact absurd ⟨t, ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, h2⟩ h
      · exact h2.2
  rw [e]
  exact (meas_hit hΓ hc ha hE _).union ((meas_hit hΓ hc ha hE c).compl.inter (MeasurableSet.const _))

/-- **The tests met in order form a measurable event.** -/
theorem meas_rch {D : HitBook} (hΓ : ∀ t, Measurable fun ω => Γ ω t) (hc : ∀ ω, Continuous (Γ ω)) (c : ℝ) (l : List (ℝ × HitName)) :
    ∀ {a : Ω → ℝ}, Measurable a → MeasurableSet {ω | RchF D (Γ ω) c (a ω) l} := by
  induction l with
  | nil => intro a _; exact MeasurableSet.univ
  | cons i l ih =>
    intro a ha
    have hE := N47_4Fin.isClosed_test D i.2
    have hf := meas_first hΓ hc ha hE c
    have e : {ω | RchF D (Γ ω) c (a ω) (i :: l)} = {ω | ∃ t ∈ Icc (a ω) c, Γ ω t ∈ pt '' D.tests i.2} ∩
        ({ω | a ω < sInf {t ∈ Icc (a ω) c | Γ ω t ∈ pt '' D.tests i.2}} ∩ {ω | RchF D (Γ ω) c (sInf {t ∈ Icc (a ω) c | Γ ω t ∈ pt '' D.tests i.2}) l}) := by
      ext ω; constructor
      · rintro ⟨τ, h1, h2, h3⟩
        have h4 : τ = sInf {t ∈ Icc (a ω) c | Γ ω t ∈ pt '' D.tests i.2} := h2.csInf_eq.symm
        rw [h4] at h1 h3
        exact ⟨⟨τ, h2.1⟩, h1, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨_, h2, hit_least (hc ω) hE h1, h3⟩
    rw [e]
    exact (meas_hit hΓ hc ha hE c).inter ((measurableSet_lt ha hf).inter (ih hf))

end IGBlueprint.Lib.N69_4Use
