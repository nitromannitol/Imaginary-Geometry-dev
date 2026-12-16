import IGBlueprint.External.Beffara
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N17_2Chart
import InteractingSLE.Spec.Dimension.Finite

/-!
# Node 4.7, first conjunct: the interior dimension of an ordinary stage

IG.tex 1551-1565. For `0 < κ ≤ 4` the interior part of the trace of an ordinary finite-word stage
has Hausdorff dimension at most `1 + κ/8` (`\cite[Theorem, p.~2]{Beffara}`).

* `ae_dimH_le_of_gaps`, `ae_dimH_le`: Leo's localization of a finite-force evolution
  (`exists_brownian_localization`, the first-visit cover `dimH_image_inter_H_le_of_cover`) with
  Beffara's bound (`External.Beffara.dimH_trace`) transferred through the localized change of law, in place
  of Leo's weaker interior bound.
* `ae_dim_runs`: the bound for the path of every run of a stage law.
* `conj1_of_meas`: the first conjunct of node 4.7, given that the dimension condition is a
  measurable set of curves.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_7Dim

open InteractingSLE InteractingSLE.Dimension QuantumZipper QuantumZipper.RS

/-! ### Beffara's bound for finite-force evolutions -/

/-- Leo's (DU7) argument with Beffara's exponent: from nonzero gaps at interior tips. -/
theorem ae_dimH_le_of_gaps {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hgaps : ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η t ∈ QuantumZipper.H →
        (∀ i, W t ω ≠ VL i t ω) ∧ ∀ i, W t ω ≠ VR i t ω) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      dimH (η '' {t | (t : ℝ≥0∞) < ζ ω} ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + κ / 8) := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hloc := fun p : ℚ × ℕ =>
    exists_brownian_localization hκ hE ((p.1 : ℝ).toNNReal) (p.2 : ℝ≥0) (hδ p.2)
  choose X hXm μ hμprob hμBM hac hXeq using hloc
  have hgood : ∀ p : ℚ × ℕ, ∀ᵐ ω ∂P, (∀ u : ℝ, 0 ≤ u → Tendsto
        (fun y : ℝ => fwdMapInv (drive κ canonBM (X p ω)) u (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (trace (drive κ canonBM (X p ω)) u))) ∧
      dimH (trace (drive κ canonBM (X p ω)) '' Ici 0 ∩ QuantumZipper.H) ≤
        ENNReal.ofReal (1 + κ / 8) := fun p => by
    have := hμprob p
    have hB : ∀ᵐ f ∂μ p, dimH (trace (drive κ canonBM f) '' Ici 0 ∩ QuantumZipper.H) ≤
        ENNReal.ofReal (1 + κ / 8) := by
      filter_upwards [IGBlueprint.External.Beffara.dimH_trace hκ (μ p) canonBM (hμBM p)]
        with f hf
      refine (dimH_mono inter_subset_left).trans ?_
      exact (le_of_eq hf).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    filter_upwards [ae_trace_good_of_absolutelyContinuous hκ hκ8 (hXm p).aemeasurable
      (hμBM p) (hac p), ae_of_ae_map (hXm p).aemeasurable ((hac p).ae_le hB)] with ω h1 h2
    exact ⟨h1.1, h2⟩
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hXeq, hgaps, hE.2.2.2.2] with ω hg hx hgap hp
    η hη
  have hw : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  refine dimH_image_inter_H_le_of_cover hη hw hp.1 (κ := κ) (fun p : ℚ × ℕ => (p.1 : ℝ).toNNReal)
    (fun p => X p ω) (fun p => (hg p).1) (fun p => (hg p).2) ?_
  intro t₁ ht₁ ht₁ζ hzH
  obtain ⟨hgL, hgR⟩ := hgap η hη t₁ ht₁ζ hzH
  obtain ⟨ε, hε, hεgap⟩ := exists_gap_half_lt hw hp.2.2.2.2.1 hp.2.2.2.2.2.1 ht₁ζ
  have ht₁r : (0 : ℝ) < t₁ := by exact_mod_cast ht₁
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max ((t₁ : ℝ) - ε) 0 < t₁ from
    max_lt (by linarith) ht₁r)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  set a : ℝ≥0 := (q : ℝ).toNNReal with ha
  have haq : (a : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hat₁ : a < t₁ := by rw [← NNReal.coe_lt_coe, haq]; exact hq2
  have hevn : ∀ᶠ n : ℕ in atTop, ((∀ i, 1 / ((n : ℝ) + 1) < |W t₁ ω - VL i t₁ ω| / 2) ∧
      ∀ i, 1 / ((n : ℝ) + 1) < |W t₁ ω - VR i t₁ ω| / 2) ∧ t₁ - a ≤ (n : ℝ≥0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ((Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_)).and
      (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_))).and
      ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop (t₁ - a))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgL i)))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgR i)))
  obtain ⟨n, ⟨hnL, hnR⟩, hnT⟩ := hevn.exists
  refine ⟨(q, n), hat₁, fun t ht => ?_⟩
  have htn : t ≤ (n : ℝ≥0) := by
    refine le_trans ?_ hnT
    rw [le_tsub_iff_left hat₁.le]
    exact ht
  have htζ : ((a + t : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) ht₁ζ
  refine hx (q, n) t htn htζ fun s hs1 hs2 => ?_
  have hsd : dist s t₁ < ε := by
    rw [NNReal.dist_eq, abs_lt]
    have h1 : (a : ℝ) ≤ s := by exact_mod_cast hs1
    have h2 : (s : ℝ) ≤ t₁ := by exact_mod_cast hs2.trans ht
    constructor <;> [linarith [le_max_left ((t₁ : ℝ) - ε) 0]; linarith]
  obtain ⟨hL, hR⟩ := hεgap s hsd
  constructor
  · intro i
    rcases hL i with h | h
    · exact (hnL i).le.trans h.le
    · exact absurd h (hgL i)
  · intro i
    rcases hR i with h | h
    · exact (hnR i).le.trans h.le
    · exact absurd h (hgR i)

/-- **Beffara's bound for a finite-force evolution**, for every set of times up to the lifetime. -/
theorem ae_dimH_le {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {nL nR : ℕ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      dimH (η '' {t | (t : ℝ≥0∞) ≤ ζ ω} ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + κ / 8) := by
  filter_upwards [ae_dimH_le_of_gaps hκ hκ8 hE hE.ae_forall_ne_of_mem_H] with ω h η hη
  exact dimH_image_le_inter_H_le (h η hη)

/-! ### Paths of stages -/

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] sphMetric sph_secondCountable

theorem range_subset_of_matchCost {f g : RawCurve} (h : matchCost f g = 0) :
    range f ⊆ range g := by
  rintro _ ⟨u, rfl⟩
  have hc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost f g < ε by rw [h]; exact hε)
  exact ⟨g (e u), ⟨_, rfl⟩,
    (dist_le_sdist _ _).trans_lt ((le_mc f g e u).trans_lt he)⟩

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, N17_2Chart.run_coe c u⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  have hq : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := N17_2Chart.ofRaw_rep _
  have h0 : matchCost (Curve.ofRaw p).rep p = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  rw [trace_eq_range]
  exact Subset.antisymm (range_subset_of_matchCost h0)
    (range_subset_of_matchCost (by rw [matchCost_comm]; exact h0))

theorem mem_image_of_generated {a : Stage} (h : a.generated) (t : ℝ≥0) :
    a.η t ∈ a.η '' {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} := by
  by_cases ht : (t : ℝ≥0∞) ≤ a.life
  · exact ⟨t, ht, rfl⟩
  · push_neg at ht
    exact ⟨a.life.toNNReal, ENNReal.coe_toNNReal_le_self, (h.2.2.1 t ht.le).symm⟩

/-- The finite interior points of the path of a generated stage are trace points. -/
theorem finiteTrace_subset {a : Stage} (h : a.generated) :
    IGBlueprint.H ∩ a.path.finiteTrace ⊆
      a.η '' {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} ∩ QuantumZipper.H := by
  rintro z ⟨hzH, hz⟩
  refine ⟨?_, hzH⟩
  have hg := good_of_generated h
  change pt z ∈ a.path.trace at hz
  rw [path_eq_raw hg, trace_ofRaw] at hz
  obtain ⟨u, hu⟩ := hz
  rw [raw_apply, if_pos hg] at hu
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · have e : a.η ((u : ℝ) / (1 - u)).toNNReal = z := OnePoint.coe_injective hu
    rw [← e]
    exact mem_image_of_generated h _
  · unfold Stage.endPoint at hu
    split_ifs at hu with h2
    · exact absurd hu (OnePoint.infty_ne_coe z)
    · have e : a.η a.life.toNNReal = z := OnePoint.coe_injective hu
      rw [← e]
      exact mem_image_of_generated h _

/-- **The dimension bound along every run** of an ordinary stage law. -/
theorem ae_dim_runs {k : ℝ} {w : Word} (hk : ordinary k) {e : Experiment}
    {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, dimH (IGBlueprint.H ∩ (X ω).path.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  haveI := hEv.1
  have hD := ae_dimH_le hk.1 (by linarith [hk.2]) hEv.2
  filter_upwards [hD, hae] with ω hd hfg
  exact (dimH_mono (finiteTrace_subset hfg.2)).trans (hd (X ω).η hfg.2.1)

/-- **Node 4.7, first conjunct**, given that the dimension condition is a measurable set of
curves. -/
theorem conj1_of_meas (hS : ∀ d : ℝ,
      MeasurableSet {c : Curve | dimH (IGBlueprint.H ∩ c.finiteTrace) ≤ ENNReal.ofReal d}) :
    ∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
      ∀ᵐ c ∂chordal k w, dimH (IGBlueprint.H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) := by
  intro k hk w hw
  have hSL : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hSL
  show ∀ᵐ c ∂(stageLaw k w).map Stage.path, _
  rw [ae_map_iff (aemeasurable_path hk.1 hw.1) (hS _)]
  have h1 : ∀ᵐ a ∂stageLaw k w, a ∈ good ∧
      dimH (IGBlueprint.H ∩ (Curve.ofRaw (raw a)).finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good ∧
      dimH (IGBlueprint.H ∩ (Curve.ofRaw (raw a)).finiteTrace) ≤ ENNReal.ofReal (1 + k / 8)) hXa
      (measurableSet_good.inter (measurable_path' (hS _)))]
    filter_upwards [ae_dim_runs hk hR, hR.2.2] with ω hd hfg
    have hg := good_of_generated hfg.2
    exact ⟨hg, by rw [← path_eq_raw hg]; exact hd⟩
  filter_upwards [h1] with a ha
  rw [path_eq_raw ha.1]
  exact ha.2

end IGBlueprint.Lib.N4_7Dim
