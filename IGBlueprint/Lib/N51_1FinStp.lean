import IGBlueprint.Lib.N51_1FinRec
import IGBlueprint.Lib.N24_2FinStop
import IGBlueprint.Lib.N49_3FinRun

/-!
# Node 51.1: the stops of the radial path

* `stop_full`: the first full fusion is a stop;
* `stop_sur`: the first time at which a compact set `B` is no longer in the domain, or a given stop, is a stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N35_2Fin (Obs obs_gap visitEv exists_visitEv mem_visitEv)
open IGBlueprint.Lib.N20_1Z (measurable_past)

variable {ρ : Measure Radial}

theorem stop_of_known {τ : Radial → ℝ≥0} (h : ∀ t, Known ρ (observed fun r : Radial => r.past t) {r | τ r ≤ t}) :
    RecordStop ρ Radial.past τ := by
  refine ⟨?_, h⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r : Radial | τ r ≤ t} ρ := by
    obtain ⟨E, hE, he⟩ := h t
    exact ⟨E, (measurable_past t).comap_le E hE, he.mono fun _ h => propext h⟩
  have h := measurable_of_Iic (δ := NullMeasurableSpace Radial ρ) (f := τ) hnull
  exact (show NullMeasurable τ ρ from fun E hE => h hE).aemeasurable

/-- The first zero of a function which is read from the past. -/
theorem stop_zero {f : Radial → Angle} (hf : Obs f) (hc : ∀ᵐ r ∂ρ, Continuous (f r)) (hz : ∀ᵐ r ∂ρ, ∃ t, f r t = 0) :
    RecordStop ρ Radial.past fun r => sInf {t | f r t = 0} := by
  refine stop_of_known fun t => ?_
  obtain ⟨A, hA, e⟩ := exists_visitEv hf 0 0 t
  refine ⟨visitEv f 0 0 t, ⟨A, hA, e.symm⟩, ?_⟩
  filter_upwards [hc, hz] with r h1 h2
  rw [mem_visitEv h1 zero_le]
  have hm : sInf {t | f r t = 0} ∈ {t | f r t = 0} := (isClosed_singleton.preimage h1).csInf_mem h2 (OrderBot.bddBelow _)
  constructor
  · exact fun h => ⟨_, ⟨zero_le, h⟩, hm⟩
  · rintro ⟨u, hu, h⟩
    exact (csInf_le (OrderBot.bddBelow _) (show u ∈ {t | f r t = 0} from h)).trans hu.2

/-- It vanishes exactly at a full fusion on one of the two sides. -/
def ffz (a : CircleWord) (r : Radial) (t : ℝ≥0) : ℝ := (∑ i, |r.gap a i t|) * ∑ i, |r.gap a i t - fullTurn|

theorem ffz_zero {a : CircleWord} {r : Radial} {t : ℝ≥0} : ffz a r t = 0 ↔ r.allFused a t := by
  unfold ffz
  rw [mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp only [Finset.mem_univ, abs_eq_zero, true_implies, sub_eq_zero]
  rfl

theorem obs_ffz (a : CircleWord) : Obs (ffz a) := fun u t hu => by
  choose F hF he using fun i => obs_gap a i u t hu
  exact ⟨fun h => (∑ i, |F i h|) * ∑ i, |F i h - fullTurn|, (Finset.measurable_sum _ fun i _ => (hF i).abs).mul
    (Finset.measurable_sum _ fun i _ => ((hF i).sub_const _).abs), fun r => by unfold ffz; simp only [he]⟩

/-- **The first full fusion is a stop.** -/
theorem stop_full {a : CircleWord} (h : ∀ᵐ r ∂ρ, (∀ k, Continuous (r.gap a k)) ∧ ∃ t, r.allFused a t) :
    RecordStop ρ Radial.past fun r => r.firstFull a := by
  have h1 := stop_zero (f := ffz a) (obs_ffz a) (h.mono fun r hr => (continuous_finsetSum _ fun i _ => (hr.1 i).abs).mul
    (continuous_finsetSum _ fun i _ => ((hr.1 i).sub continuous_const).abs)) (h.mono fun r hr => hr.2.imp fun t ht => ffz_zero.2 ht)
  have e : (fun r : Radial => sInf {t | ffz a r t = 0}) = fun r => r.firstFull a := funext fun r => by
    simp only [ffz_zero]; rfl
  rwa [e] at h1

/-! ### Survival of a compact set -/

/-- What is used of a path here. -/
structure Tame (r : Radial) : Prop where
  cset : r ∈ N21_3.Cset
  life : r.life = ⊤
  gen : ∀ t, diskGenerated r.W t
  tip : Continuous r.tip

/-- The first time at which `B` is not in the domain, or the stop `T`. -/
def sur (B : Set ℂ) (T : Radial → ℝ≥0) (r : Radial) : ℝ≥0 := sInf {t | ¬ B ⊆ r.dom t ∨ T r ≤ t}

theorem sur_least {B : Set ℂ} (hB : IsCompact B) (T : Radial → ℝ≥0) {r : Radial} (h : Tame r) :
    IsLeast {t | ¬ B ⊆ r.dom t ∨ T r ≤ t} (sur B T r) := by
  have hne : {t | ¬ B ⊆ r.dom t ∨ T r ≤ t}.Nonempty := ⟨T r, Or.inr le_rfl⟩
  refine ⟨?_, fun t ht => csInf_le (OrderBot.bddBelow _) ht⟩
  by_contra hn
  have h1 : B ⊆ r.dom (sur B T r) := by by_contra h'; exact hn (Or.inl h')
  have h2 : sur B T r < T r := by by_contra h'; exact hn (Or.inr (not_lt.1 h'))
  obtain ⟨u, hu, hs⟩ := compact_right h.cset.1 h.gen h.tip hB h1
  have h3 : min u (T r) ≤ sur B T r := by
    refine le_csInf hne fun t ht => ?_
    rcases ht with ht | ht
    · refine (min_le_left _ _).trans (le_of_not_gt fun h' => ht (hs.trans (N21_1Survivor.dom_mono h'.le)))
    · exact (min_le_right _ _).trans ht
  exact absurd h3 (not_le.2 (lt_min hu h2))

theorem sur_le_iff {B : Set ℂ} (hB : IsCompact B) (T : Radial → ℝ≥0) {r : Radial} (h : Tame r) (t : ℝ≥0) :
    sur B T r ≤ t ↔ ¬ B ⊆ r.dom t ∨ T r ≤ t := by
  have h1 := sur_least hB T h
  constructor
  · intro ht
    rcases h1.1 with h2 | h2
    · exact Or.inl fun h3 => h2 (h3.trans (N21_1Survivor.dom_mono ht))
    · exact Or.inr (h2.trans ht)
  · exact fun ht => h1.2 ht

/-- **The end of the survival of a compact set is a stop.** -/
theorem stop_sur {B : Set ℂ} (hB : IsCompact B) {T : Radial → ℝ≥0} (hT : RecordStop ρ Radial.past T) (h : ∀ᵐ r ∂ρ, Tame r) :
    RecordStop ρ Radial.past (sur B T) := by
  refine stop_of_known fun t => ?_
  obtain ⟨E, hE, he⟩ := hT.2 t
  have hd : MeasurableSet[observed fun r : Radial => r.past t]
      {r : Radial | ¬ B ⊆ dm t (encodePast r t)} := by
    refine ⟨{p | ¬ B ⊆ dm t (recordCode (t, p, default)).2}, ?_, rfl⟩
    exact (((measurable_snd.comp measurable_recordCode).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      (measurableSet_dm t hB)).compl
  refine ⟨_, @MeasurableSet.union _ (observed fun r : Radial => r.past t) _ _ hd hE, ?_⟩
  filter_upwards [he, h] with r h1 h2
  show sur B T r ≤ t ↔ ¬ B ⊆ dm t (encodePast r t) ∨ r ∈ E
  rw [sur_le_iff hB T h2, ← h1, show dm t (encodePast r t) = r.dom t by
    rw [encodePast_eq_stopRadialCode h2.cset]; exact dm_cod h2.cset h2.life t]

/-- The domain is the component of the target off the trace. -/
theorem Tame.dom_eq {r : Radial} (h : Tame r) (t : ℝ≥0) : r.dom t = connectedComponentIn (D \ r.trace t) 0 := (h.gen t).2.2.2.2.2

theorem Tame.closed {r : Radial} (h : Tame r) (t : ℝ≥0) : IsClosed (r.trace t) := (isCompact_Icc.image h.tip).isClosed

end IGBlueprint.Lib.N51_1Fin
