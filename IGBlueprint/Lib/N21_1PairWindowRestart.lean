import IGBlueprint.Lib.N21_1PairWindowLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Transfer any pathwise property proved on the continuous code
experiment through its standard Borel radial path code. -/
theorem ae_radial_of_experiment {P : Measure InteractingSLE.Sec2.Assembly.PCode}
    [IsProbabilityMeasure P] {X : InteractingSLE.Sec2.Assembly.PCode → Radial} (hX : Measurable X)
    (hc : ∀ c,Continuous (X c).W ∧ ∀ i,Continuous ((X c).V i)) {p : Radial → Prop}
    (h : ∀ᵐ c ∂P,p (X c)) : ∀ᵐ r ∂P.map X,p r := by
  have hcode := IGBlueprint.Lib.AeFactor.ae_map_of_ae (measurable_encodeRadial.comp hX)
    (p := fun c => p (decodeRadial c)) (h.mono fun c hc' => by simpa only [Function.comp_apply,decodeRadial_encode (hc c)] using hc')
  rw [← Measure.map_map measurable_encodeRadial hX] at hcode
  have h' := ae_of_ae_map measurable_encodeRadial.aemeasurable hcode
  have hcont : ∀ᵐ r ∂P.map X,r∈IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_map_iff hX.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  filter_upwards [h',hcont] with r hr hcr
  simpa only [decodeRadial_encode hcr] using hr

/-- The random cut remains ordered on every live clock, and the
initially admissible word has positive lifetime. -/
theorem ae_radial_live_cuts {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed) :
    ∀ᵐ r ∂radial q μ a,(Continuous r.W ∧ ∀ i,Continuous (r.V i)) ∧ 0<r.life ∧
      ∀ t : ℝ≥0,(t:ℝ≥0∞)≤r.life → (r.atCut a t).ordered := by
  obtain ⟨P,hP,F,X,hX,hXc,hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  letI : IsProbabilityMeasure P := hP
  rw [← hL]
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hX.2.2.2.2] with ω hω
  exact ⟨hXc ω,(radial_life_pos_iff_not_killed hω (codeNoise_zero ω)).2 hk,fun t ht => (hω.2 t ht).1⟩

/-- A measurable event which holds almost surely for every ordered
fixed-word law also holds for the actual rest at any record stop,
restricted to the live event. The finite label count stays fixed. -/
theorem ae_event_at_recordStop {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ)
    {p : ℕ → Radial → Prop} (hm : Measurable (p a.data.length))
    (hP : ∀ b : CircleWord,b.ordered → ∀ᵐ r ∂radial q μ b,p b.data.length r) :
    ∀ᵐ r ∂(radial q μ a).restrict {r | (τ r:ℝ≥0∞)<r.life},p a.data.length (r.rest (τ r)) := by
  let ν := (radial q μ a).restrict {r | (τ r:ℝ≥0∞)<r.life}
  let E := {r : Radial | ¬p a.data.length r}
  have hE : MeasurableSet E := (measurableSet_setOfPred.2 hm).compl
  have hS : NullMeasurableSet {r : Radial | (τ r:ℝ≥0∞)<r.life} (radial q μ a) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1) IGBlueprint.Lib.OneUnique.measurable_life.aemeasurable
  have hgood : ∀ᵐ r ∂ν,radial q μ (r.atCut a (τ r)) E=0 := by
    filter_upwards [ae_restrict_of_ae (ae_radial_live_cuts hq ha hk),ae_restrict_mem₀ hS] with r hr hrl
    have hcut := hP (r.atCut a (τ r)) (hr.2.2 _ hrl.le)
    simpa only [E,ae_iff,cutWord_length] using hcut
  have hGiven := radialMarkov_given_all hq ha τ hτ
  have he := hGiven.2.2.2.2 univ E MeasurableSet.univ hE
  simp only [Set.mem_univ,true_and,Set.preimage_univ,Measure.restrict_univ,Radial.record] at he
  rw [ae_iff]
  change ν {r | r.rest (τ r)∈E}=0
  rw [he,lintegral_congr_ae hgood,lintegral_zero]

end IGBlueprint.Lib.N21_1Pair
