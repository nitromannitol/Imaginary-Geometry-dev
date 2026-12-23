import IGBlueprint.Lib.N69_1FinRchDns
import IGBlueprint.Lib.N69_1FinRnd

/-!
# Node 69.1 for any alphabet: the programs in a random chart

As `N69_1FinPar` and `N69_1FinRnd`. New: the event that a program reaches its tests is measurable (`Carries`: the chart carries measurable curves to
measurable curves). **`good_prod`**: `GapGood` for a measurable family of charts and an independent critical field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf after)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)
open IGBlueprint.Lib.N69_3Fin (RdmL Charts planR planR_valid after_planR Able)
open IGBlueprint.Lib.N69_1Fin (Prg tb tb_two two_permits run_at sg ang_pi Sample exists_sample Jw rnd ae_out wall_chord chord_same meas_fresh trace_iff prod_full meas_chordG mdist mrun null_sub)

section Par

attribute [-instance] curveTopology

variable {A : Set ℝ} [Alph A] {K : ℝ} {D : HitBook} {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {F : Y → SphereMap} {ν : Measure Y}
  {P : Measure HField} {s : HField → Y × HField} {κ : Y → Measure HField} {q : HitProgram}

theorem able_of (hq : q ∈ Pool A) : Able q := Or.inl ⟨hq.1.1, fun θ h => Alph.strict (hq.1.2 θ h)⟩

theorem ways_at (hK : 4 < K) [IsFiniteMeasure ν] (h : Sample ν (Jw K) P s κ) (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    (∀ᵐ g ∂P, ∀ q ∈ Pool A, Prg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2)) ∧
      ∀ q ∈ Pool A, AEMeasurable (fun g => wayG D K (F (s g).1) q (s g).2) P := by
  have := h.fin
  have hR := rnd hK h
  have hk := hK_dual hK
  have hper : ∀ q ∈ Pool A, ∀ᵐ g ∂P, (tb K).permits (dual K) (planR q D F) := fun q hq => Eventually.of_forall fun g =>
    two_permits hK (tb_two hK) fun i hi => by
      obtain ⟨j, hj, rfl⟩ := N69_3Fin.mem_planR hi
      refine str_abs (A := A) (hq.1.2 _ ?_)
      rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have h1 : ∀ᵐ g ∂P, ∀ q ∈ Pool A, Prg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2) := by
    refine (ae_ball_iff (countable_pool (A := A))).2 fun q hq => ?_
    filter_upwards [hR.path hk (planR_valid (D := D) hF (able_of (A := A) hq)) (hper q hq)] with g a1
    rw [after_planR] at a1
    exact ⟨plan_abs hq, a1⟩
  have := N7_1F.isProb_word K (criticalPair K)
  have hC' : ∀ᵐ g ∂P, Chart (F (s g).1) := by
    have h2 : ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) := Measure.quasiMeasurePreserving_fst.ae hC
    rw [← h.law] at h2
    exact ae_of_ae_map h.meas.aemeasurable h2
  refine ⟨h1, fun q hq => (hR.walk hk (planR_valid (D := D) hF (able_of (A := A) hq)) (hper q hq)).congr ?_⟩
  filter_upwards [h1, hC'] with g a1 a2
  have a3 := a1 q hq
  obtain ⟨N, b1, b2, -⟩ := run_at hK a2 a3
  rw [after_planR, result_eq hk (ang_pi a3.ang) a3.path]
  unfold wayG
  rw [b1]
  rcases le_total N (bound (tb K) (planOf q D (F (s g).1))) with h3 | h3
  · rw [show sg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2) N = _ from (atStage_ended h3 b2).symm]
  · rw [show sg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2) N = _ from
      atStage_ended h3 (ended_bound hk (ang_pi a3.ang) a3.path)]

/-- **The programs in a random chart.** -/
theorem ways (hK : 4 < K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    (∀ᵐ p ∂ν.prod (Jw K), ∀ q ∈ Pool A, Prg K (planOf q D (F p.1)) (centeredOut (dual K) p.2)) ∧
      ∀ q ∈ Pool A, AEMeasurable (fun p : Y × HField => wayG D K (F p.1) q p.2) (ν.prod (Jw K)) := by
  have := N7_1F.isProb_word K (criticalPair K)
  obtain ⟨P, s, κ, h⟩ := exists_sample ν (Jw K)
  obtain ⟨e, he, hse⟩ := h.up
  obtain ⟨h1, h2⟩ := ways_at (A := A) (D := D) hK h hF hC
  refine ⟨(he.quasiMeasurePreserving.ae h1).mono fun p a q hq => ?_, fun q hq => ?_⟩
  · have := a q hq
    rwa [hse] at this
  · have := (h2 q hq).comp_quasiMeasurePreserving he.quasiMeasurePreserving
    simpa only [Function.comp_def, hse] using this

end Par

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

variable {A : Set ℝ} [Alph A] {K : ℝ} {D : HitBook} {Y : Type} [MeasurableSpace Y] {F : Y → SphereMap}

omit [Alph A] in
theorem fresh_set (hF : Charts F) (q : HitProgram) : ∃ S : Set Y, MeasurableSet S ∧ ∀ y, Chart (F y) → (y ∈ S ↔ q ∈ Fresh A D (F y)) := by
  by_cases h0 : q ∈ dicA A D
  swap
  · exact ⟨∅, MeasurableSet.empty, fun y _ => ⟨fun h => h.elim, fun h => h0 h.1⟩⟩
  rcases e : q.tests with _ | ⟨i, l⟩
  · exact ⟨univ, MeasurableSet.univ, fun y _ => ⟨fun _ => ⟨h0, fun i l h => by rw [e] at h; cases h⟩, fun _ => mem_univ _⟩⟩
  · obtain ⟨S, hS, h3⟩ := meas_fresh hF (N47_4Fin.isClosed_test D i.2).isCompact
    refine ⟨S, hS, fun y hy => (h3 y hy).trans ⟨fun h => ⟨h0, fun j r h1 => ?_⟩, fun h => h.2 i l e⟩⟩
    rw [e] at h1; cases h1; exact h

/-- The event that countably many curves, each on its own event, are dense in another. -/
theorem null_dense {ρ : Measure (Y × HField)} {ι : Type} [Countable ι] {X : Y × HField → Curve} {Z : ι → Y × HField → Curve} (hX : AEMeasurable X ρ)
    (hZ : ∀ i, AEMeasurable (Z i) ρ) {S : ι → Set (Y × HField)} (hS : ∀ i, NullMeasurableSet (S i) ρ) :
    NullMeasurableSet {p | (X p).trace ⊆ closure (⋃ i, if p ∈ S i then (Z i p).trace else ∅)} ρ := by
  have e : {p | (X p).trace ⊆ closure (⋃ i, if p ∈ S i then (Z i p).trace else ∅)} =
      ⋂ r : ℚ, {p | (⨅ i, if p ∈ S i then infEDist ((X p).run (min 1 (max 0 (r : ℝ)))) (Z i p).trace else ⊤) = 0} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    rw [trace_iff isClosed_closure]
    refine forall_congr' fun r => ?_
    rw [mem_closure_iff_infEDist_zero, infEDist_iUnion]
    refine iff_of_eq (congrArg (· = 0) (iInf_congr fun i => ?_))
    split_ifs
    exacts [rfl, infEDist_empty]
  rw [e]
  refine NullMeasurableSet.iInter fun r => nullMeasurableSet_eq_fun (AEMeasurable.iInf fun i => ?_) aemeasurable_const
  have hm := mdist (hZ i) (mrun (min 1 (max 0 (r : ℝ))) hX)
  refine ((hm.indicator₀ (hS i)).add ((aemeasurable_const (b := (⊤ : ℝ≥0∞))).indicator₀ (hS i).compl)).congr (Eventually.of_forall fun p => ?_)
  by_cases h : p ∈ S i <;> simp [h, indicator]

/-- The images of measurable curves in the half-plane under the chart are measurable. -/
def Carries (F : Y → SphereMap) : Prop := ∀ (ρ : Measure (Y × HField)) (X : Y × HField → Curve), AEMeasurable X ρ →
  (∀ᵐ p ∂ρ, (X p).trace ⊆ closure half) → AEMeasurable (fun p => (X p).map (F p.1)) ρ

variable [StandardBorelSpace Y] [Nonempty Y]

theorem chord_prod (h42 : Open42_2) (hK : narrow K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    ∀ᵐ p ∂ν.prod (Jw K), ∀ q ∈ Pool A, (wayG D K (F p.1) q p.2).trace ⊆ (chordG K p.2).trace := by
  have := N7_1F.isProb_word K (criticalPair K)
  obtain ⟨-, w2⟩ := ways (A := A) (D := D) hK.1 ν hF hC
  refine (ae_ball_iff (countable_pool (A := A))).2 fun q hq =>
    prod_full (S := {p | (wayG D K (F p.1) q p.2).trace ⊆ (chordG K p.2).trace}) (null_sub (w2 q hq) ((meas_chordG K).comp measurable_snd).aemeasurable) ?_
  filter_upwards [hC] with y hy
  filter_upwards [chord_ae (A := A) (D := D) h42 hK hy] with h a using a.2 q hq

theorem dense_prod (hK : narrow K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) (hM : Carries F) :
    ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) → (chordG K p.2).trace ⊆ closure (⋃ q ∈ Fresh A D (F p.1),
      ⋃ (_ : reached D ((wayG D K (F p.1) q p.2).map (F p.1)) q.tests), (wayG D K (F p.1) q p.2).trace) := by
  have := N7_1F.isProb_word K (criticalPair K)
  obtain ⟨w1, w2⟩ := ways (A := A) (D := D) hK.1 ν hF hC
  choose S hS hS' using fun q => fresh_set (A := A) (D := D) hF q
  have : Countable (Pool A) := countable_pool.to_subtype
  have hcp : ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) := Measure.quasiMeasurePreserving_fst.ae hC
  -- the event that a program is fresh and reaches its tests
  obtain ⟨T, hTd⟩ : ∃ T : Pool A → Set (Y × HField), ∀ q, T q = {p | p.1 ∈ S q} ∩ {p | reached D ((wayG D K (F p.1) q p.2).map (F p.1)) q.1.tests} :=
    ⟨_, fun _ => rfl⟩
  have hT : ∀ q, NullMeasurableSet (T q) (ν.prod (Jw K)) := fun q => by
    rw [hTd]
    refine (measurable_fst (hS q)).nullMeasurableSet.inter ?_
    have h1 := hM _ _ (w2 q q.2) (by
      filter_upwards [w1, hcp] with p a b using (prg_facts hK.1 b q.2 (a q q.2)).2.2.2.2)
    exact h1.nullMeasurable (meas_reached D q.1.tests)
  have hAe : ∀ p : Y × HField, Chart (F p.1) → (⋃ q : Pool A, if p ∈ T q then (wayG D K (F p.1) q p.2).trace else ∅) =
      ⋃ q ∈ Fresh A D (F p.1), ⋃ (_ : reached D ((wayG D K (F p.1) q p.2).map (F p.1)) q.tests), (wayG D K (F p.1) q p.2).trace := fun p hp => by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hz⟩
      by_cases h : p ∈ T q
      · rw [ite_eq_left h] at hz; rw [hTd] at h; exact ⟨q, (hS' q _ hp).1 h.1, h.2, hz⟩
      · rw [ite_eq_right h] at hz; exact hz.elim
    · rintro ⟨q, hq, hr, hz⟩
      exact ⟨⟨q, hq.1.1, hq.1.2.1⟩, by rw [ite_eq_left (by rw [hTd]; exact ⟨(hS' q _ hp).2 hq, hr⟩)]; exact hz⟩
  have key := prod_full (null_dense (ρ := ν.prod (Jw K)) (X := fun p => chordG K p.2) (Z := fun q : Pool A => fun p => wayG D K (F p.1) q p.2)
    ((meas_chordG K).comp measurable_snd).aemeasurable (fun q => w2 q q.2) hT) (by
      filter_upwards [hC] with y hy
      filter_upwards [dense_ae (A := A) (D := D) hK hy] with h a
      exact a.trans (congrArg closure (hAe (y, h) hy)).symm.subset)
  filter_upwards [key] with p a hp
  have a' : (chordG K p.2).trace ⊆ closure (⋃ q : Pool A, if p ∈ T q then (wayG D K (F p.1) q p.2).trace else ∅) := a
  rwa [hAe p hp] at a'

/-- **`GapGood` in a random chart.** -/
theorem good_prod (h42 : Open42_2) (hK : narrow K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) (hM : Carries F) :
    ∀ᵐ p ∂ν.prod (Jw K), GapGood A D K (F p.1) p.2 := by
  have hK4 : 4 < K := hK.1
  have := N7_1F.isProb_word K (criticalPair K)
  have hcp : ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) := Measure.quasiMeasurePreserving_fst.ae hC
  have e3 : ∀ᵐ p ∂ν.prod (Jw K), (chordG K p.2).trace ⊆ closure half := by
    have h1 : ∀ᵐ h ∂Jw K, (chordG K h).trace ⊆ closure half := by
      filter_upwards [ae_out (K := K) (wall_chord hK4), chord_same hK] with h a b
      rw [b.1]; exact a.half
    exact Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [(ways (A := A) (D := D) hK4 ν hF hC).1, hcp, chord_prod (A := A) (D := D) h42 hK ν hF hC, dense_prod (A := A) (D := D) hK ν hF hC hM, e3] with p a1 a2 a3 a4 a5
  exact ⟨fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).1, fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).2.1,
    fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).2.2.1, fun q hq => (prg_facts hK4 a2 hq (a1 q hq)).2.2.2.1, a3, a5,
    fun q hq θ i l ht hd => same_prg hK4 a2 hq a1 ht hd, a4 a2⟩

end IGBlueprint.Lib.N69_1Rch
