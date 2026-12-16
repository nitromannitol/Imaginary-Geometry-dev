import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Supplement.G12RemBridge

/-!
# Node 2.5 through Lemma G12 of Leo's library

The stochastic core of 2.5 (a separated mark `x` with nearer cumulatives above `-2` and
cumulative through `x` above `q/2 - 4` is never the landing point of its first swallowing) is
Lemma G12 of the IG I supplement (§7.9), formalized in Leo's library as
`InteractingSLE.Supp7.G12.ae_trace_ne_of_rightCovered2` / `ae_trace_ne_of_leftCovered2`: on any
integrated evolution, the trace never visits such a point, terminal value included. Leo proves
it when some mark of the same side lies strictly nearer than `x` (the "covered" case); the case
without a nearer mark is Leo's open `G12Remainder3Statement`.

* `continuous_eta_of_generated`: a generated stage has a continuous trace.
* `measurableSet_badSet`: visiting `x` up to the lifetime is a measurable event of a stage with
  continuous trace.
* `ae_of_runs`: transfer of a non-visit statement from every experiment to its stage law.
* `ae_ne_of_runs`: the non-visit on an experiment (Lemma G12, covered case).
* `n2_5_covered`: the statement of node 2.5 under the extra hypothesis of a nearer mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_5

open IGBlueprint

/-- A generated stage has a continuous trace (continuous up to the lifetime, frozen after). -/
theorem continuous_eta_of_generated {a : Stage} (h : a.generated) : Continuous a.η := by
  obtain ⟨hg, -, hfrz, -⟩ := h
  have hc := hg.2.1
  by_cases hl : a.life = ⊤
  · have hu : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} = univ := by
      ext t
      simp [hl]
    rw [hu] at hc
    exact continuousOn_univ.mp hc
  · set L := a.life.toNNReal with hLdef
    have hL : (L : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
    have heq : a.η = fun t => a.η (min t L) := by
      funext t
      rcases le_total t L with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        exact hfrz t (by rw [← hL]; exact_mod_cast h)
    rw [heq]
    refine hc.comp_continuous (continuous_id.min continuous_const) fun t => ?_
    show ((min t L : ℝ≥0) : ℝ≥0∞) ≤ a.life
    rw [← hL]
    exact_mod_cast min_le_right t L

theorem measurable_stage_obs :
    Measurable (fun a : Stage => a.η) ∧ Measurable (fun a : Stage => decide (Continuous a.η)) ∧
      Measurable (fun a : Stage => a.life) := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mD : Measurable (fun a : Stage => a.toDrive) := measurable_fst.comp hS
  exact ⟨measurable_fst.comp (measurable_snd.comp hS), measurable_snd.comp (measurable_snd.comp hS),
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD⟩

/-- Stages with continuous trace that visit `x` up to the lifetime. -/
def badSet (x : ℝ) : Set Stage :=
  {a | Continuous a.η ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = (x : ℂ)}

theorem measurableSet_badSet (x : ℝ) : MeasurableSet (badSet x) := by
  obtain ⟨mη, mηb, ml⟩ := measurable_stage_obs
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D : Set ℝ≥0 := insert 0 D₀ with hD
  have hDc : D.Countable := hD₀c.insert 0
  have hDd : Dense D := hD₀d.mono (subset_insert _ _)
  have hmeas : MeasurableSet ({a : Stage | decide (Continuous a.η) = true} ∩
      ⋃ n : ℕ, ⋂ m : ℕ, ⋃ d ∈ D ∩ Iic (n : ℝ≥0),
        ({a : Stage | (d : ℝ≥0∞) ≤ a.life} ∩
          (fun a : Stage => a.η d) ⁻¹' Metric.ball (x : ℂ) (1 / ((m : ℝ) + 1)))) := by
    refine (mηb (measurableSet_singleton true)).inter (MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun m => MeasurableSet.biUnion (hDc.mono inter_subset_left)
        fun d _ => ?_)
    exact (ml measurableSet_Ici).inter
      (((measurable_pi_apply d).comp mη) Metric.isOpen_ball.measurableSet)
  convert hmeas using 1
  ext a
  constructor
  · rintro ⟨hc, t, ht, he⟩
    refine ⟨decide_eq_true hc, mem_iUnion.2 ⟨⌈t⌉₊, mem_iInter.2 fun m => ?_⟩⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hc t _ hm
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
    refine mem_biUnion ⟨hdD, ?_⟩ ⟨?_, ?_⟩
    · exact hdt.trans (Nat.le_ceil t)
    · exact (ENNReal.coe_le_coe.2 hdt).trans ht
    · have h4 := hball d hdist
      rw [he] at h4
      exact h4
  · rintro ⟨h1, h2⟩
    have hc : Continuous a.η := of_decide_eq_true h1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    have hch : ∀ m : ℕ, ∃ d : ℝ≥0, d ∈ Icc 0 (n : ℝ≥0) ∩ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} ∧
        dist (a.η d) x < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨d, ⟨-, hdn⟩, hdl, hdb⟩ := mem_iUnion₂.1 (mem_iInter.1 hn m)
      exact ⟨d, ⟨⟨(zero_le : (0 : ℝ≥0) ≤ d), hdn⟩, hdl⟩, hdb⟩
    choose f hfK hfd using hch
    have hK : IsCompact (Icc 0 (n : ℝ≥0) ∩ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) :=
      isCompact_Icc.inter_right (isClosed_le ENNReal.continuous_coe continuous_const)
    obtain ⟨t, htK, φ, hφ, hlim⟩ := hK.tendsto_subseq hfK
    have hA : Tendsto (fun m => a.η (f (φ m))) atTop (𝓝 (a.η t)) := (hc.tendsto t).comp hlim
    have hB : Tendsto (fun m => a.η (f (φ m))) atTop (𝓝 (x : ℂ)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun m => dist_nonneg) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (hfd (φ m)).le.trans ?_
      have hle : (m : ℝ) ≤ φ m := by exact_mod_cast hφ.id_le m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨hc, t, htK.2, tendsto_nhds_unique hA hB⟩

/-- Transfer of a non-visit statement from the experiments to the stage law. -/
theorem ae_of_runs {q : ℝ} {w : Word} {μ : Measure Stage} (hμ : IsStageLaw q w μ) (x : ℝ)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ)) :
    ∀ᵐ a ∂μ, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.η t ≠ (x : ℂ) := by
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  obtain ⟨-, mηb, -⟩ := measurable_stage_obs
  have hXm : Measurable X := hR.1
  have hcont : ∀ᵐ ω ∂e.law, Continuous (X ω).η := by
    filter_upwards [hR.2.2] with ω hω using continuous_eta_of_generated hω.2
  subst hmap
  have h1 : ∀ᵐ a ∂(e.law.map X), a ∉ badSet x := by
    rw [ae_map_iff (p := fun a : Stage => a ∉ badSet x) hXm.aemeasurable
      (measurableSet_badSet x).compl]
    filter_upwards [h e X hR] with ω hω hbad
    obtain ⟨-, t, ht, he⟩ := hbad
    exact hω t ht he
  have h2 : ∀ᵐ a ∂(e.law.map X), decide (Continuous a.η) = true := by
    rw [ae_map_iff (p := fun a : Stage => decide (Continuous a.η) = true) hXm.aemeasurable
      (mηb (measurableSet_singleton true))]
    filter_upwards [hcont] with ω hω using decide_eq_true hω
  filter_upwards [h1, h2] with a ha hc t ht he
  exact ha ⟨of_decide_eq_true hc, t, ht, he⟩

/-- **Lemma G12 on an experiment (covered case).** -/
theorem ae_ne_of_runs {q : ℝ} {w : Word} {s : Side} {x : ℝ} (hq : 0 < q) (hw : w.ordered)
    (hsep : x ∈ s.ray) (hcov : ∃ y ∈ w.sites s, |y| < |x|) (hprev : w.nearerLegal s x)
    (hn : crit q < w.cum s |x|) {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  haveI := hP
  have hc : crit q = q / 2 - 4 := rfl
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = x := abs_of_pos hx0
    have hpos : ∀ i, 0 ≤ w.xR i := hw.2.2.2
    have hcum : ∀ r, w.cum .right r =
        ∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0 := fun r => rfl
    have hS : q / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonneg (hpos i)]
    obtain ⟨y, ⟨b, hyb⟩, hy⟩ := hcov
    have hyb' : (y, b) ∈ w.right := hyb
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hyb'
    have hxj : w.xR j = y := by
      show (w.right.get j).1 = y
      rw [hj]
    have hjx : w.xR j < x := by
      have := hpos j
      rw [hxj] at this
      rw [abs_of_nonneg this, hxa] at hy
      rw [hxj]
      exact hy
    have hne : (Finset.univ.filter (fun i => w.xR i < x)).Nonempty :=
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjx⟩⟩
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ w.xR hne
    have hi0x : w.xR i0 < x := (Finset.mem_filter.1 hi0).2
    have hS' : -2 < ∑ i ∈ Finset.univ.filter (fun i => w.xR i < x), w.ρR i := by
      have h := hprev (w.xR i0) (hpos i0) (by rw [hxa]; exact hi0x)
      rw [hcum] at h
      rw [Finset.sum_filter]
      convert h using 1
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonneg (hpos i)]
      constructor
      · intro hi
        exact hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      · intro hi
        exact lt_of_le_of_lt hi hi0x
    have h := InteractingSLE.Supp7.G12.ae_trace_ne_of_rightCovered2 (η := fun ω => (X ω).η)
      hq hw hE (by filter_upwards [hae] with ω hω using hω.2.1) hx0 hS ⟨⟨i0, hi0x⟩, hS'⟩
    filter_upwards [h] with ω hω t ht
    exact hω t ht
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = -x := abs_of_neg hx0
    have hneg : ∀ i, w.xL i ≤ 0 := hw.2.1
    have hcum : ∀ r, w.cum .left r =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0 := fun r => rfl
    have hS : q / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => x ≤ w.xL i), w.ρL i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonpos (hneg i)]
      constructor <;> intro h <;> linarith
    obtain ⟨y, ⟨b, hyb⟩, hy⟩ := hcov
    have hyb' : (y, b) ∈ w.left := hyb
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hyb'
    have hxj : w.xL j = y := by
      show (w.left.get j).1 = y
      rw [hj]
    have hjx : x < w.xL j := by
      have := hneg j
      rw [hxj] at this
      rw [abs_of_nonpos this, hxa] at hy
      rw [hxj]
      linarith
    have hne : (Finset.univ.filter (fun i => x < w.xL i)).Nonempty :=
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjx⟩⟩
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ w.xL hne
    have hi0x : x < w.xL i0 := (Finset.mem_filter.1 hi0).2
    have hS' : -2 < ∑ i ∈ Finset.univ.filter (fun i => x < w.xL i), w.ρL i := by
      have h := hprev (-w.xL i0) (by linarith [hneg i0]) (by rw [hxa]; linarith)
      rw [hcum] at h
      rw [Finset.sum_filter]
      convert h using 1
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonpos (hneg i)]
      constructor
      · intro hi
        have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        linarith
      · intro hi
        linarith
    have h := InteractingSLE.Supp7.G12.ae_trace_ne_of_leftCovered2 (η := fun ω => (X ω).η)
      hq hw hE (by filter_upwards [hae] with ω hω using hω.2.1) hx0 hS ⟨⟨i0, hi0x⟩, hS'⟩
    filter_upwards [h] with ω hω t ht
    exact hω t ht

/-- **Node 2.5 when a mark of the same side lies strictly nearer than `x`.** The trace never
visits `x` up to the lifetime; in particular not at the first swallowing of `x`. -/
theorem n2_5_covered (q : ℝ) (w : Word) (s : Side) (x : ℝ) (hq : 0 < q) (hw : w.ordered)
    (hsep : x ∈ s.ray) (hcov : ∃ y ∈ w.sites s, |y| < |x|) (hprev : w.nearerLegal s x)
    (hn : crit q < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw q w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  have hμ : IsStageLaw q w (stageLaw q w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq hw)
  filter_upwards [ae_of_runs hμ x fun e X hR => ae_ne_of_runs hq hw hsep hcov hprev hn hR]
    with a ha t ht
  exact ha t ht.2.1


end IGBlueprint.Lib.N2_5
