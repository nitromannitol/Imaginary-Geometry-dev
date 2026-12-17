import IGBlueprint.Lib.StageMarkovStop
import IGBlueprint.Lib.N15_1Markov
import InteractingSLE.Spec.AuditFix.MarkovMain

/-!
# Node 15.3: the restart of a run at a stopping rule (IG.tex 7224-7230)

"Restart there with adjacent weights `0, s` … Lemma bandcontacts excludes a return."

The restart at the first visit of a prescribed point is a restart at a random time read from the
past of the stage. This file gives the stage Markov property of a run at such a time.

* `StopRule w τ`: a time `τ` on stages whose sublevel sets `{τ ≤ t}` are past events at `t`;
  `PastAt w τ B`: an event `B` whose traces `B ∩ {τ ≤ t}` are past events at `t`.
* `isStoppingTime_of_rule`, `measurableSet_pastAt`: along a run, `τ` is a stopping time of the
  run's filtration and `B` is in its σ-algebra.
* `goodStart_of_path`: the positions at a positive time before the lifetime are ordered and
  separated.
* **`run_markov_stop`**: along a run, given a past event `B` at `τ` with `τ > 0` on `B`, the path
  restarted at `τ` before the lifetime has the chord of the restarted word as conditional law.
* **`ae_rpath_stop`**: an almost sure property of the chords of every ready word holds almost
  surely for the path restarted at `τ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3Strong

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.StageMarkovStop IGBlueprint.Lib.N15_1M
  IGBlueprint.Lib.N2_1

/-- **A stopping rule on stages**: its sublevel sets are past events. -/
def StopRule (w : Word) (τ : Stage → ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, PastMeasurable w t {a | τ a ≤ t}

/-- **A past event at a stopping rule.** -/
def PastAt (w : Word) (τ : Stage → ℝ≥0) (B : Set Stage) : Prop :=
  ∀ t : ℝ≥0, PastMeasurable w t (B ∩ {a | τ a ≤ t})

variable {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
  {F : Filtration ℝ≥0 e.sigma} {Bm : ℝ≥0 → e.space → ℝ} {τ : Stage → ℝ≥0}

/-- Along a run, a stopping rule is a stopping time of the run's filtration. -/
theorem isStoppingTime_of_rule (hEv : Evolves K w e.law F (Stage.toDrive ∘ X) Bm)
    (hτ : StopRule w τ) : IsStoppingTime F fun ω => ((τ (X ω) : ℝ≥0) : WithTop ℝ≥0) := by
  intro t
  have h := measurableSet_of_past hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 (hτ t)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, WithTop.coe_le_coe]

/-- Along a run, a past event at a stopping rule is in the σ-algebra of the stopping time. -/
theorem measurableSet_pastAt (hEv : Evolves K w e.law F (Stage.toDrive ∘ X) Bm)
    (hτ : StopRule w τ) {B : Set Stage} (hB : PastAt w τ B) :
    MeasurableSet[(isStoppingTime_of_rule hEv hτ).measurableSpace] (X ⁻¹' B) := by
  have hlev : ∀ t : ℝ≥0, MeasurableSet[F t]
      (X ⁻¹' B ∩ {ω | ((τ (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) := by
    intro t
    have h := measurableSet_of_past hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 (hB t)
    convert h using 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, WithTop.coe_le_coe]
  rw [IsStoppingTime.measurableSet]
  refine ⟨?_, hlev⟩
  have hU : X ⁻¹' B = ⋃ n : ℕ,
      (X ⁻¹' B ∩ {ω | ((τ (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_ge (τ (X ω))
      exact ⟨n, h, hn⟩
    · rintro ⟨-, h, -⟩
      exact h
  rw [hU]
  exact MeasurableSet.iUnion fun n =>
    le_iSup (fun t => (F t : MeasurableSpace e.space)) (n : ℝ≥0) _ (hlev n)

/-- **Ordered separated positions** at a positive time before the lifetime of an integrated path. -/
theorem goodStart_of_path {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → ℝ} {VL : Fin nL → ℝ≥0 → ℝ}
    {VR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR W VL VR b ζ) {t : ℝ≥0} (ht : 0 < t)
    (htζ : (t : ℝ≥0∞) < ζ) :
    (((fun i => VL i t - W t), fun j => VR j t - W t) : St nL nR) ∈ GoodStart := by
  refine ⟨⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩, ?_⟩
  · have h := hp.2.2.2.2.2.2.1 t htζ hij
    simp only at h ⊢
    linarith
  · have h := hp.2.2.2.2.2.2.2.1 t htζ i
    simp only
    linarith
  · have h := hp.2.2.2.2.2.2.2.2.2.1 t htζ hij
    simp only at h ⊢
    linarith
  · have h := hp.2.2.2.2.2.2.2.2.1 t htζ j
    simp only
    linarith
  · exact InteractingSLE.Sec2.Restart.sepStart_restart hp ht htζ

/-- **The stage Markov property of a run at a stopping rule.** Along a run, for a past event `B`
at a stopping rule `τ` with `τ > 0` on `B`, the path restarted at `τ` before the lifetime has the
chord of the restarted word `reword (X ω) w (τ (X ω))` as conditional law. -/
theorem run_markov_stop (hK : 0 < K) (hEv : Evolves K w e.law F (Stage.toDrive ∘ X) Bm)
    (hτ : StopRule w τ) {B : Set Stage} (hB : PastAt w τ B) (hB0 : ∀ a ∈ B, 0 < τ a)
    {A : Set Curve} (hA : MeasurableSet A) :
    e.law (X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life}) ∩ {ω | rpath w (τ (X ω)) (X ω) ∈ A}) =
      ∫⁻ ω in X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life}),
        chordal K ((X ω).reword w (τ (X ω))) A ∂e.law := by
  have := hEv.1
  set hT := isStoppingTime_of_rule hEv hτ with hTdef
  have hlt : MeasurableSet[hT.measurableSpace] {ω | ((τ (X ω) : ℝ≥0) : ℝ≥0∞) < (X ω).life} :=
    InteractingSLE.AuditFix.Markov.measurableSet_lt_lifetime hEv.2 hT
  have hA₀ : MeasurableSet[hT.measurableSpace] (X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life})) :=
    (measurableSet_pastAt hEv hτ hB).inter hlt
  have hf : Measurable (N61_1.pathOf ∘ Ψ w) := N61_1.measurable_pathOf.comp (measurable_Ψ w)
  have hmain := hist_markov_stop hK hEv.2 hT hA₀ (fun ω h => h.2) (fun ω h => hB0 _ h.1)
    (hf hA)
  have e1 : X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life}) ∩ {ω | rpath w (τ (X ω)) (X ω) ∈ A} =
      X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life}) ∩
        shiftHistT (fun s ω => (X ω).W s) (fun i s ω => (X ω).toDrive.left w i s)
          (fun j s ω => (X ω).toDrive.right w j s) (fun ω => (X ω).life)
          (fun ω => τ (X ω)) ⁻¹' ((N61_1.pathOf ∘ Ψ w) ⁻¹' A) := rfl
  rw [e1]
  refine hmain.trans ?_
  refine setLIntegral_congr_fun_ae (hT.measurableSpace_le _ hA₀) ?_
  filter_upwards [hEv.2.2.2.2.2] with ω hp hω
  have hg := goodStart_of_path hp (hB0 _ hω.1) hω.2
  have hc : chordal K (wd w (stSt w (τ (X ω)) (X ω))) =
      (histLaw K w.ρL w.ρR (stSt w (τ (X ω)) (X ω))).map (N61_1.pathOf ∘ Ψ w) :=
    chordal_wd hK hg
  show _ = chordal K (wd w (stSt w (τ (X ω)) (X ω))) A
  rw [hc, Measure.map_apply hf hA]
  rfl

/-- **Markov transfer at a stopping rule**: an almost sure property of the chords of every ready
word holds almost surely for the path restarted at `τ` before the lifetime, on a past event at
`τ` where `τ > 0` and the restarted words satisfy a condition `Q`. -/
theorem ae_rpath_stop_of (hK : 0 < K) (hEv : Evolves K w e.law F (Stage.toDrive ∘ X) Bm)
    (hτ : StopRule w τ) {B : Set Stage} (hB : PastAt w τ B) (hB0 : ∀ a ∈ B, 0 < τ a)
    (Q : Word → Prop) (hQ : ∀ a ∈ B, Q (a.reword w (τ a)))
    {P : Set Curve} (hP : MeasurableSet P)
    (hall : ∀ w' : Word, w'.ready → Q w' → ∀ᵐ c ∂chordal K w', c ∈ P) :
    ∀ᵐ ω ∂e.law, X ω ∈ B → (τ (X ω) : ℝ≥0∞) < (X ω).life → rpath w (τ (X ω)) (X ω) ∈ P := by
  have := hEv.1
  have h := run_markov_stop hK hEv hτ hB hB0 hP.compl
  set hT := isStoppingTime_of_rule hEv hτ
  have hA₀ : MeasurableSet (X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life})) :=
    hT.measurableSpace_le _ ((measurableSet_pastAt hEv hτ hB).inter
      (InteractingSLE.AuditFix.Markov.measurableSet_lt_lifetime hEv.2 hT))
  have hzero : ∫⁻ ω in X ⁻¹' (B ∩ {a | (τ a : ℝ≥0∞) < a.life}),
      chordal K ((X ω).reword w (τ (X ω))) Pᶜ ∂e.law = 0 := by
    refine (setLIntegral_congr_fun_ae (g := fun _ => 0) hA₀ ?_).trans lintegral_zero
    filter_upwards [hEv.2.2.2.2.2] with ω hp hω
    exact ae_iff.1 (hall _ (ready_reword_of_path hp hω.2) (hQ _ hω.1))
  rw [hzero] at h
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h
  simp only [mem_ofPred_eq, not_imp] at hω
  exact ⟨⟨hω.1, hω.2.1⟩, hω.2.2⟩

/-- **Markov transfer at a stopping rule**, for a property of the chords of every ready word. -/
theorem ae_rpath_stop (hK : 0 < K) (hEv : Evolves K w e.law F (Stage.toDrive ∘ X) Bm)
    (hτ : StopRule w τ) {B : Set Stage} (hB : PastAt w τ B) (hB0 : ∀ a ∈ B, 0 < τ a)
    {P : Set Curve} (hP : MeasurableSet P)
    (hall : ∀ w' : Word, w'.ready → ∀ᵐ c ∂chordal K w', c ∈ P) :
    ∀ᵐ ω ∂e.law, X ω ∈ B → (τ (X ω) : ℝ≥0∞) < (X ω).life → rpath w (τ (X ω)) (X ω) ∈ P :=
  ae_rpath_stop_of hK hEv hτ hB hB0 (fun _ => True) (fun _ _ => trivial) hP
    fun w' hw' _ => hall w' hw'

end IGBlueprint.Lib.N15_3Strong
