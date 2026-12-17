import IGBlueprint.Lib.N15_3Strong
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N6_3Init

/-!
# Node 15.3: the single visit from the restart at the first visit (IG.tex 7224-7230)

"Restart there with adjacent weights `0, s` … Lemma bandcontacts excludes a return."

* `NoReturn c`: the curve is not at `pt 0` after time `0`; it follows from the clause
  `c.times (pt 0) = {0}` of Lemma bandcontacts (`noReturn_of_times`).
* `measurableSet_hit`, `measurableSet_noReturn`, `visits_eq_one_iff`,
  `measurableSet_visits_one`: hitting a point on a time window, never returning to the start,
  and visiting a point exactly once are measurable events of the curve.
* **`visit_of_restart`**: given a stopping rule `τ` and a past event `B` at `τ` on which the
  restarted word has cumulatives at `0` in `(-2, avoid K)`, and given that along every run, almost
  surely, `B` holds before the lifetime and a restarted path that never returns to its start
  forces a single visit of `z`, the chord visits `z` exactly once almost surely. The probabilistic
  step is the Markov property at `τ` (`N15_3Strong.ae_rpath_stop_of`) with Lemma bandcontacts.
* `FirstVisitRestart K w z`: these restart data. **`n15_3_of_restart`**: the frozen conclusion
  of node 15.3 from bandcontacts and these data at every point of the tested intervals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3R

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_3Strong

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- **No return to the start**: the curve is not at `pt 0` after time `0`. -/
def NoReturn (c : Curve) : Prop :=
  ∀ t ∈ unitInterval, 0 < t → c.run t ≠ pt 0

theorem noReturn_of_times {c : Curve} (h : c.times (pt 0) = {0}) : NoReturn c := by
  intro t ht ht0 hrun
  have hmem : t ∈ c.times (pt 0) := ⟨ht, hrun⟩
  rw [h, mem_singleton_iff] at hmem
  exact ht0.ne' hmem

/-! ### Measurability -/

theorem mem_trace_part_iff (c : Curve) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (z : Sph) : z ∈ (c.part u v).trace ↔ ∃ t ∈ Icc u v, c.run t = z := by
  rw [N15_1.trace_part c hu huv hv]
  exact Iff.rfl

/-- Hitting a point on a time window is measurable. -/
theorem measurableSet_hit {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (z : Sph) :
    MeasurableSet {c : Curve | ∃ t ∈ Icc u v, c.run t = z} := by
  have hm : Measurable fun c : Curve => c.part u v :=
    N17_2Step.measurable_part measurable_const measurable_const
  have e : {c : Curve | ∃ t ∈ Icc u v, c.run t = z} =
      (fun c : Curve => c.part u v) ⁻¹' {c : Curve | z ∈ c.trace} := by
    ext c
    exact (mem_trace_part_iff c hu huv hv z).symm
  rw [e]
  exact hm (N15_3.measurableSet_mem_trace' z)

theorem one_div_two_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity

theorem one_div_two_le (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

/-- Never returning to the start is measurable. -/
theorem measurableSet_noReturn : MeasurableSet {c : Curve | NoReturn c} := by
  have e : {c : Curve | NoReturn c} =
      ⋂ n : ℕ, {c : Curve | ∃ t ∈ Icc (1 / ((n : ℝ) + 2)) 1, c.run t = pt 0}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h n ⟨t, ⟨ht1, ht2⟩, hrun⟩
      exact h t ⟨(one_div_two_pos n).le.trans ht1, ht2⟩ ((one_div_two_pos n).trans_le ht1) hrun
    · intro h t ht ht0 hrun
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact h n ⟨t, ⟨hle.trans hn.le, ht.2⟩, hrun⟩
  rw [e]
  exact MeasurableSet.iInter fun n =>
    (measurableSet_hit (one_div_two_pos n).le (one_div_two_le n) le_rfl _).compl

/-- A single visit, through rational windows. -/
theorem visits_eq_one_iff (c : Curve) (z : Sph) :
    c.visits z = 1 ↔ (∃ t ∈ Icc (0 : ℝ) 1, c.run t = z) ∧
      ∀ p q : ℚ, 0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) ≤ 1 →
        ¬((∃ s ∈ Icc 0 (p : ℝ), c.run s = z) ∧ ∃ t ∈ Icc (q : ℝ) 1, c.run t = z) := by
  rw [Curve.visits, encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hxm : x ∈ c.times z := hx ▸ mem_singleton x
    refine ⟨⟨x, hxm.1, hxm.2⟩, fun p q hp hpq hq ⟨⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩ => ?_⟩
    have h1 : s ∈ c.times z := ⟨⟨hs.1, hs.2.trans (hpq.le.trans hq)⟩, hsz⟩
    have h2 : t ∈ c.times z := ⟨⟨hp.trans (hpq.le.trans ht.1), ht.2⟩, htz⟩
    rw [hx, mem_singleton_iff] at h1 h2
    have : s < t := lt_of_le_of_lt hs.2 (lt_of_lt_of_le hpq ht.1)
    exact this.ne (h1.trans h2.symm)
  · rintro ⟨⟨t0, ht0, ht0z⟩, hno⟩
    have key : ∀ s t, s ∈ c.times z → t ∈ c.times z → ¬ s < t := by
      intro s t hs ht hst
      obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
      obtain ⟨p, hsp, hpq⟩ := exists_rat_btwn hsq
      exact hno p q (hs.1.1.trans hsp.le) hpq (hqt.le.trans ht.1.2)
        ⟨⟨s, ⟨hs.1.1, hsp.le⟩, hs.2⟩, ⟨t, ⟨hqt.le, ht.1.2⟩, ht.2⟩⟩
    have h0 : t0 ∈ c.times z := ⟨ht0, ht0z⟩
    refine ⟨t0, ?_⟩
    ext t
    simp only [mem_singleton_iff]
    constructor
    · intro ht
      rcases lt_trichotomy t t0 with h | h | h
      · exact absurd h (key t t0 ht h0)
      · exact h
      · exact absurd h (key t0 t h0 ht)
    · rintro rfl
      exact h0

/-- Visiting a point exactly once is measurable. -/
theorem measurableSet_visits_one (z : Sph) : MeasurableSet {c : Curve | c.visits z = 1} := by
  have e : {c : Curve | c.visits z = 1} = {c : Curve | ∃ t ∈ Icc (0 : ℝ) 1, c.run t = z} ∩
      ⋂ p : ℚ, ⋂ q : ℚ, {c : Curve | 0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) ≤ 1 →
        ¬((∃ s ∈ Icc 0 (p : ℝ), c.run s = z) ∧ ∃ t ∈ Icc (q : ℝ) 1, c.run t = z)} := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact visits_eq_one_iff c z
  rw [e]
  refine (measurableSet_hit le_rfl zero_le_one le_rfl z).inter
    (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_)
  by_cases h : 0 ≤ (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) ≤ 1
  · have e' : {c : Curve | 0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) ≤ 1 →
        ¬((∃ s ∈ Icc 0 (p : ℝ), c.run s = z) ∧ ∃ t ∈ Icc (q : ℝ) 1, c.run t = z)} =
        ({c : Curve | ∃ s ∈ Icc 0 (p : ℝ), c.run s = z} ∩
          {c : Curve | ∃ t ∈ Icc (q : ℝ) 1, c.run t = z})ᶜ := by
      ext c
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]
      exact ⟨fun hc => hc h.1 h.2.1 h.2.2, fun hc _ _ _ => hc⟩
    rw [e']
    exact ((measurableSet_hit le_rfl h.1 (h.2.1.le.trans h.2.2) z).inter
      (measurableSet_hit (h.1.trans h.2.1.le) h.2.2 le_rfl z)).compl
  · have e' : {c : Curve | 0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) ≤ 1 →
        ¬((∃ s ∈ Icc 0 (p : ℝ), c.run s = z) ∧ ∃ t ∈ Icc (q : ℝ) 1, c.run t = z)} = univ := by
      ext c
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ h
    rw [e']
    exact MeasurableSet.univ

/-! ### The single visit from the restart -/

/-- **The restart data at the first visit of `z`** (IG.tex 7224-7230): a stopping rule `τ` and a
past event `B` at `τ` with `τ > 0` on `B`, where the restarted word has its cumulatives at `0` in
`(-2, avoid K)` (adjacent weights `0, s`), such that along every run, almost surely, `B` holds
before the lifetime and a restarted path that never returns to its start forces a single visit
of `z` (the single access). -/
def FirstVisitRestart (K : ℝ) (w : Word) (z : Sph) : Prop :=
  ∃ (τ : Stage → ℝ≥0) (B : Set Stage), StopRule w τ ∧ PastAt w τ B ∧ (∀ a ∈ B, 0 < τ a) ∧
    (∀ a ∈ B, ∀ s, (a.reword w (τ a)).cum s 0 ∈ Ioo (-2) (avoid K)) ∧
    ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X → ∀ᵐ ω ∂e.law,
      X ω ∈ B ∧ (τ (X ω) : ℝ≥0∞) < (X ω).life ∧
        (NoReturn (rpath w (τ (X ω)) (X ω)) →
          (Curve.ofRaw (PathMeasurable.raw (X ω))).visits z = 1)

/-- **The single visit from the restart at a stopping rule.** Lemma bandcontacts for the
restarted chord, through the Markov property at the stopping rule. -/
theorem visit_of_restart {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ordered) {z : Sph}
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hFV : FirstVisitRestart K w z) :
    ∀ᵐ c ∂chordal K w, c.visits z = 1 := by
  obtain ⟨τ, B, hτ, hB, hB0, hQ, hcorr⟩ := hFV
  have hK0 : 0 < K := by linarith
  obtain ⟨ν, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hK0 hw
  obtain ⟨F, Bm, hEv⟩ := hR.2.1
  have hT := ae_rpath_stop_of hK0 hEv hτ hB hB0
    (fun w' => ∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) hQ measurableSet_noReturn
    (fun w' hw' hq => (hband w' hw' hq).mono fun c hc => noReturn_of_times hc)
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hK0 hw hR, ae_map_iff hpm.aemeasurable (measurableSet_visits_one z)]
  filter_upwards [hT, hcorr e X hR] with ω h1 h2
  exact h2.2.2 (h1 h2.1 h2.2.1)

/-- **Node 15.3 from the restart at the first visit**: the frozen conclusion, from Lemma
bandcontacts and the restart data at every point of the tested intervals. -/
theorem n15_3_of_restart (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hFV : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → FirstVisitRestart K w (realPt x)) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  N15_3P.n15_3_of_visit K hK w hw hc s J hs hf
    fun I hIJ hIo hIc hIm x hx hcum =>
      visit_of_restart hK.1 hw.1 hband (hFV I hIJ hIo hIc hIm x hx hcum)

end IGBlueprint.Lib.N15_3R
