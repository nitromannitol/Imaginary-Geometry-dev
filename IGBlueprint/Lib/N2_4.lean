import IGBlueprint.Lib.N2_5Stage
import InteractingSLE.Spec.Sec4.RepulsionNoncollision
import InteractingSLE.Spec.Zhan.SeparatedOneSided

/-!
# Node 2.4: one right force point

Conjunct 1 of node 2.4 (Lemma 2.4 of IG I, first item): for a single right force mark at
`x > 0` of weight `ρ ≥ q/2 - 2`, the force point never meets the driver. On every experiment
this is Leo's noncollision theorem `InteractingSLE.Sec4.aux6Statement` (the one right mark has
admissible partial sums by `InteractingSLE.Zhan.hasAdmissiblePartialSums_right`), together with
the initial gap `x > 0`. It passes to the stage law through a measurable meeting event.

* `w1`: the word `⟨[], [(x, ρ)]⟩`, equal to `Word.one .right x ρ` (`one_right`).
* `ordered_one`: it is an ordered force word.
* `measurableSet_touchSet`: meeting of the first right force point and the driver is a
  measurable event of a stage with continuous drive.
* `ae_of_runs_touch`: transfer from every experiment to a stage law.
* `ae_no_touch`: no meeting on an experiment.
* `exists_contact`: a meeting up to the lifetime gives a first meeting.
* `conj1`: the first conjunct of node 2.4.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_4

open IGBlueprint

/-- One right mark at `x` of weight `ρ`. -/
def w1 (x ρ : ℝ) : Word := ⟨[], [(x, ρ)]⟩

theorem one_right (x ρ : ℝ) : Word.one .right x ρ = w1 x ρ := by
  simp [Word.one, Side.select, w1]

theorem ordered_one {x ρ : ℝ} (hx : 0 ≤ x) : (w1 x ρ).ordered := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    have hi0 : i = 0 := by simpa [w1] using hi
    have hj0 : j = 0 := by simpa [w1] using hj
    subst hi0
    subst hj0
    exact le_rfl
  · obtain ⟨i, hi⟩ := i
    have hi0 : i = 0 := by simpa [w1] using hi
    subst hi0
    exact hx

theorem measurable_drive_obs :
    Measurable (fun a : Stage => a.W) ∧ Measurable (fun a : Stage => a.V) ∧
      Measurable (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mD : Measurable (fun a : Stage => a.toDrive) := measurable_fst.comp hS
  exact ⟨(measurable_fst.comp hDr).comp mD,
    (measurable_fst.comp (measurable_snd.comp hDr)).comp mD,
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD⟩

/-- Stages with continuous drive whose first right force point meets the driver. -/
def touchSet : Set Stage :=
  {a | (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧ ∃ t : ℝ≥0, a.V .right 0 t = a.W t}

theorem measurableSet_touchSet : MeasurableSet touchSet := by
  obtain ⟨mW, mV, mc⟩ := measurable_drive_obs
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D : Set ℝ≥0 := insert 0 D₀ with hD
  have hDc : D.Countable := hD₀c.insert 0
  have hDd : Dense D := hD₀d.mono (subset_insert _ _)
  have mg : ∀ d : ℝ≥0, Measurable (fun a : Stage => a.V .right 0 d - a.W d) := fun d =>
    ((measurable_pi_apply d).comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply Side.right).comp mV))).sub ((measurable_pi_apply d).comp mW)
  have hmeas : MeasurableSet
      ({a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩
      ⋃ n : ℕ, ⋂ m : ℕ, ⋃ d ∈ D ∩ Iic (n : ℝ≥0),
        (fun a : Stage => a.V .right 0 d - a.W d) ⁻¹' Metric.ball (0 : ℝ) (1 / ((m : ℝ) + 1))) := by
    refine (mc (measurableSet_singleton true)).inter (MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun m => MeasurableSet.biUnion (hDc.mono inter_subset_left)
        fun d _ => ?_)
    exact (mg d) Metric.isOpen_ball.measurableSet
  convert hmeas using 1
  ext a
  constructor
  · rintro ⟨hc, t, he⟩
    have hgc : Continuous (fun u => a.V .right 0 u - a.W u) := (hc.2 _ _).sub hc.1
    refine ⟨decide_eq_true hc, mem_iUnion.2 ⟨⌈t⌉₊, mem_iInter.2 fun m => ?_⟩⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hgc t _ hm
    obtain ⟨d, hdD, hdt, hdist⟩ : ∃ d ∈ D, d ≤ t ∧ dist d t < δ := by
      rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h0 | h0
      · refine ⟨0, mem_insert _ _, (zero_le : (0 : ℝ≥0) ≤ t), ?_⟩
        rw [← h0, dist_self]
        exact hδ
      · set c : ℝ≥0 := (δ / 2).toNNReal with hc'
        have hc0 : 0 < c := Real.toNNReal_pos.2 (by linarith)
        obtain ⟨d, hdD, hd1, hd2⟩ := hDd.exists_between (tsub_lt_self h0 hc0)
        refine ⟨d, hdD, hd2.le, ?_⟩
        have h1 : (t : ℝ) ≤ ((t - c : ℝ≥0) : ℝ) + (c : ℝ) := by
          exact_mod_cast (le_tsub_add : t ≤ t - c + c)
        have h2 : ((t - c : ℝ≥0) : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have h3 : (d : ℝ) < t := by exact_mod_cast hd2
        have hcδ : (c : ℝ) = δ / 2 := Real.coe_toNNReal _ (by linarith)
        rw [NNReal.dist_eq, abs_of_neg (by linarith)]
        linarith
    refine mem_biUnion ⟨hdD, hdt.trans (Nat.le_ceil t)⟩ ?_
    have h4 : dist (a.V .right 0 d - a.W d) (a.V .right 0 t - a.W t) < 1 / ((m : ℝ) + 1) :=
      hball d hdist
    rw [he, sub_self] at h4
    exact h4
  · rintro ⟨h1, h2⟩
    have hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := of_decide_eq_true h1
    have hgc : Continuous (fun u => a.V .right 0 u - a.W u) := (hc.2 _ _).sub hc.1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    have hch : ∀ m : ℕ, ∃ d : ℝ≥0, d ∈ Icc 0 (n : ℝ≥0) ∧
        dist (a.V .right 0 d - a.W d) 0 < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨d, ⟨-, hdn⟩, hdb⟩ := mem_iUnion₂.1 (mem_iInter.1 hn m)
      exact ⟨d, ⟨(zero_le : (0 : ℝ≥0) ≤ d), hdn⟩, hdb⟩
    choose f hfK hfd using hch
    obtain ⟨t, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hfK
    have hA : Tendsto (fun m => a.V .right 0 (f (φ m)) - a.W (f (φ m))) atTop
        (𝓝 (a.V .right 0 t - a.W t)) := (hgc.tendsto t).comp hlim
    have hB : Tendsto (fun m => a.V .right 0 (f (φ m)) - a.W (f (φ m))) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun m => dist_nonneg) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (hfd (φ m)).le.trans ?_
      have hle : (m : ℝ) ≤ φ m := by exact_mod_cast hφ.id_le m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h0 : a.V .right 0 t - a.W t = 0 := tendsto_nhds_unique hA hB
    exact ⟨hc, t, sub_eq_zero.1 h0⟩

/-- Transfer of a non-meeting statement from the experiments to the stage law. -/
theorem ae_of_runs_touch {q : ℝ} {w : Word} {μ : Measure Stage} (hμ : IsStageLaw q w μ)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).V .right 0 t ≠ (X ω).W t) :
    ∀ᵐ a ∂μ, ∀ t : ℝ≥0, a.V .right 0 t ≠ a.W t := by
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  obtain ⟨-, -, mc⟩ := measurable_drive_obs
  have hXm : Measurable X := hR.1
  subst hmap
  have h1 : ∀ᵐ a ∂(e.law.map X), a ∉ touchSet := by
    rw [ae_map_iff (p := fun a : Stage => a ∉ touchSet) hXm.aemeasurable
      measurableSet_touchSet.compl]
    filter_upwards [h e X hR] with ω hω hbad
    obtain ⟨-, t, he⟩ := hbad
    exact hω t he
  have h2 : ∀ᵐ a ∂(e.law.map X),
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true := by
    rw [ae_map_iff (p := fun a : Stage =>
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true) hXm.aemeasurable
      (mc (measurableSet_singleton true))]
    filter_upwards [hR.2.2] with ω hω using decide_eq_true ⟨hω.1.1, hω.1.2.1⟩
  filter_upwards [h1, h2] with a ha hc t he
  exact ha ⟨of_decide_eq_true hc, t, he⟩

/-- **No meeting on an experiment.** A single right force point at `x > 0` of weight at least
`q/2 - 2` stays strictly right of the driver at all times. -/
theorem ae_no_touch {q x ρ : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : avoid q ≤ ρ)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).V .right 0 t ≠ (X ω).W t := by
  obtain ⟨-, ⟨F, B, -, hE⟩, -⟩ := hR
  have hadm : InteractingSLE.Sec4.HasAdmissiblePartialSums q (w1 x ρ).ρL (w1 x ρ).ρR
      (w1 x ρ).xL (w1 x ρ).xR :=
    InteractingSLE.Zhan.hasAdmissiblePartialSums_right (ρR := (w1 x ρ).ρR) hρ (w1 x ρ).xR
  have h := InteractingSLE.Sec4.aux6Statement hq (w1 x ρ).xL (w1 x ρ).xR (w1 x ρ).ρL
    (w1 x ρ).ρR e.law F _ _ _ B _ (ordered_one hx.le) hadm hE
  filter_upwards [h, hE.2.2.2.2] with ω hω hp
  intro t
  have h01 : 0 < (w1 x ρ).right.length := by simp [w1]
  rcases eq_zero_or_pos t with rfl | h0
  · have e1 : (X ω).W 0 = 0 := hp.1
    have e2 : (X ω).V .right 0 0 = x := hp.2.2.1 ⟨0, h01⟩
    rw [e1, e2]
    exact hx.ne'
  · exact ((hω.2 t h0).2 ⟨0, h01⟩).ne'

/-- A meeting up to the lifetime gives a first meeting (a contact) when the drive is
continuous. -/
theorem exists_contact {a : Drive} (hW : Continuous a.W) (hV : Continuous (a.V .right 0))
    (h : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.V .right 0 t = a.W t) :
    ∃ t, a.contact .right 0 t := by
  set S : Set ℝ≥0 := {t | a.V .right 0 t = a.W t} with hSdef
  have hS : IsClosed S := isClosed_eq hV hW
  obtain ⟨t, ht, he⟩ := h
  have hne : S.Nonempty := ⟨t, he⟩
  refine ⟨sInf S, ?_, hS.csInf_mem hne (OrderBot.bddBelow S), fun v hv hve => ?_⟩
  · exact (ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) he)).trans ht
  · exact (not_le.2 hv) (csInf_le (OrderBot.bddBelow S) hve)

/-- **Node 2.4, first conjunct.** -/
theorem conj1 (q ρ x : ℝ) (hq : 0 < q) (hx : 0 < x) (hρ : avoid q ≤ ρ) :
    ∀ᵐ a ∂stageLaw q (.one .right x ρ), ¬ ∃ t, a.toDrive.contact .right 0 t := by
  rw [one_right]
  have hμ : IsStageLaw q (w1 x ρ) (stageLaw q (w1 x ρ)) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq (ordered_one hx.le))
  filter_upwards [ae_of_runs_touch hμ fun e X hR => ae_no_touch hq hx hρ hR] with a ha
  rintro ⟨t, -, he, -⟩
  exact ha t he

end IGBlueprint.Lib.N2_4
