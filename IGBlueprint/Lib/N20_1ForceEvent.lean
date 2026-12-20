import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.N20_2Exact
import IGBlueprint.Lib.N20_2Late

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1ForceEvent

open N20_1Z

private theorem exists_pos_of_ae_iUnion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (ha : ∀ᵐ ω ∂P, ω ∈ ⋃ n, E n) :
    ∃ n, 0 < P (E n) := by
  by_contra h
  push Not at h
  have hnull : P (⋃ n, E n) = 0 := measure_iUnion_null_iff.2 fun n => le_antisymm (h n) bot_le
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [ha, measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω hn
    exact hn hω
  have hzero : P univ = 0 := by simpa using ae_iff.1 hfalse
  exact one_ne_zero (measure_univ.symm.trans hzero)

/-- A countable event recording a positive distance of the late tip from a designated
circle point. -/
def tipAvoid (z : ℂ) (ε : ℝ) : Set Radial :=
  {r | ∃ N : ℕ, ∀ j, N ≤ j → ∀ a c : ℕ, ε ≤ ‖N20_1T.tipM (grid j a c) r.W - z‖}

theorem measurableSet_tipAvoid_of_measurable {z : Radial → ℂ} (hz : Measurable z) (ε : ℝ) :
    MeasurableSet {r | r ∈ tipAvoid (z r) ε} := by
  have h : {r | r ∈ tipAvoid (z r) ε} = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), ⋂ a : ℕ, ⋂ c : ℕ,
      {r : Radial | ε ≤ ‖N20_1T.tipM (grid j a c) r.W - z r‖} := by
    ext r
    simp [tipAvoid]
  rw [h]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun a => MeasurableSet.iInter fun c => ?_
  exact measurableSet_le measurable_const
    ((((N20_1T.measurable_tipM _).comp N20_1T.measurable_W).sub hz).norm)

theorem measurableSet_tipAvoid (z : ℂ) (ε : ℝ) : MeasurableSet (tipAvoid z ε) :=
  measurableSet_tipAvoid_of_measurable (z := fun _ => z) measurable_const ε

/-- With a continuous valid path, the grid event controls all later times. -/
theorem eventually_tip_avoid {z : ℂ} {ε : ℝ} {r : Radial} (hc : Continuous r.W)
    (hv : r.valid) (hl : r.life = ⊤) (h : r ∈ tipAvoid z ε) :
    ∀ᶠ t in atTop, ε ≤ ‖r.tip t - z‖ := by
  obtain ⟨N, hN⟩ := h
  have htc : Continuous r.tip := by
    have h := hv.1
    rw [hl] at h
    have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := by
      ext t
      simp
    rwa [hu, continuousOn_univ] at h
  refine eventually_atTop.2 ⟨N, fun t ht => ?_⟩
  obtain ⟨x, rfl⟩ := exists_add_of_le ht
  have hlim := ((htc.tendsto _).comp (tendsto_grid N x)).sub (tendsto_const_nhds (x := z))
  refine ge_of_tendsto' hlim.norm fun c => ?_
  have h' := hN N le_rfl ⌊x * (c + 1)⌋₊ c
  rwa [N20_1T.tipM_eq hc (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))] at h'

/-- The grid event follows from avoidance of an open ball on all sufficiently late times. -/
theorem tipAvoid_of_eventually {z : ℂ} {ε : ℝ} {r : Radial} (hc : Continuous r.W)
    (hv : r.valid) (hl : r.life = ⊤) (h : ∀ᶠ t in atTop, ε ≤ ‖r.tip t - z‖) :
    r ∈ tipAvoid z ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  refine ⟨⌈T⌉₊, fun j hj a c => ?_⟩
  have hj' : T ≤ (j : ℝ≥0) := (Nat.le_ceil T).trans (Nat.cast_le.2 hj)
  have hgrid : (j : ℝ≥0) ≤ grid j a c := by unfold grid; exact le_self_add
  rw [N20_1T.tipM_eq hc (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))]
  exact hT _ (hj'.trans hgrid)

/-- At a fixed sided starting gap of π, the law gives a positive-probability
measurable event on which a deterministic ball around the marked point is avoided. -/
theorem exists_pos_tipAvoid {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ n : ℕ, 0 < OneRadial q ρ μ w π (tipAvoid (cis (w + π)) (1 / ((n : ℝ) + 1))) := by
  let z := cis (w + π)
  let μr := OneRadial q ρ μ w π
  have hπ : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  haveI : IsProbabilityMeasure μr := N20_1G.prob hρ hπ
  have hgood := N20_1G.good hq hρ (w := w) (μ := μ) hπ
  have hs := N20_2.n20_2_of_rightLanding q ρ μ w hq hρ (N20_2.rightLanding hq hρ)
  have ha : ∀ᵐ r ∂μr, r ∈ ⋃ n : ℕ, tipAvoid z (1 / ((n : ℝ) + 1)) := by
    filter_upwards [hgood, hs] with r hg hs'
    obtain ⟨hl, hv, hc, -⟩ := hg
    obtain ⟨N, hN, htail, -⟩ := hs'
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨n, tipAvoid_of_eventually hc hv hl (htail.mono fun t ht => ?_)⟩
    have hnot : r.tip t ∉ Metric.ball z ε := fun h => ht (hball h)
    have hge : ε ≤ ‖r.tip t - z‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot
    exact hn.le.trans hge
  exact exists_pos_of_ae_iUnion ha

/-- Dense interior observations detect whether a finite-time target closure avoids a
fixed open ball. -/
def domainAvoid (z : ℂ) (ε : ℝ) : Set Radial :=
  {r | ∃ t : ℕ, ∀ y ∈ Sd ∩ D, ε ≤ ‖radialInv (N20_1T.toC r.W) t y - z‖}

theorem measurableSet_domainAvoid_of_measurable {z : Radial → ℂ} (hz : Measurable z) (ε : ℝ) :
    MeasurableSet {r | r ∈ domainAvoid (z r) ε} := by
  have h : {r | r ∈ domainAvoid (z r) ε} = ⋃ t : ℕ, ⋂ y ∈ Sd ∩ D,
      {r : Radial | ε ≤ ‖radialInv (N20_1T.toC r.W) t y - z r‖} := by
    ext r
    simp [domainAvoid]
  rw [h]
  have hcount : (Sd ∩ D).Countable :=
    (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_left
  refine MeasurableSet.iUnion fun t => MeasurableSet.biInter hcount fun y hy => ?_
  exact measurableSet_le measurable_const
    (((((N20_1T.continuous_radialInv_point t (mem_ball_zero_iff.1 hy.2)).measurable).comp
      (N20_1T.measurable_toC.comp N20_1T.measurable_W)).sub hz).norm)

theorem measurableSet_domainAvoid (z : ℂ) (ε : ℝ) : MeasurableSet (domainAvoid z ε) :=
  measurableSet_domainAvoid_of_measurable (z := fun _ => z) measurable_const ε

theorem domainAvoid_of_disjoint {z : ℂ} {ε : ℝ} {r : Radial} (hc : Continuous r.W)
    {t : ℝ≥0} (h : Disjoint (Metric.ball z ε) (closure (r.dom t))) : r ∈ domainAvoid z ε := by
  let n : ℕ := ⌈t⌉₊
  refine ⟨n, fun y hy => ?_⟩
  rw [N20_1T.toC_of_continuous hc]
  simp only [ContinuousMap.coe_mk]
  have hbij := RadGen.bijOn_radialInv (RadSew.contW hc (n : ℝ≥0))
  have hym : radialInv r.W n y ∈ r.dom n := hbij.mapsTo hy.2
  have hnt : t ≤ (n : ℝ≥0) := Nat.le_ceil t
  have hyt : radialInv r.W n y ∈ closure (r.dom t) :=
    subset_closure (N20_2.radialDomain_anti hnt hym)
  have hnot : radialInv r.W n y ∉ Metric.ball z ε := fun hyb => Set.disjoint_left.1 h hyb hyt
  simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot

theorem disjoint_of_domainAvoid {z : ℂ} {ε : ℝ} {r : Radial} (hc : Continuous r.W)
    (h : r ∈ domainAvoid z ε) : ∃ t : ℕ, Disjoint (Metric.ball z ε) (closure (r.dom t)) := by
  obtain ⟨t, ht⟩ := h
  rw [N20_1T.toC_of_continuous hc] at ht
  simp only [ContinuousMap.coe_mk] at ht
  have hinv := (radialInv_differentiableOn (RadSew.contW hc (t : ℝ≥0))).continuousOn
  have hbound : ∀ y ∈ D, ε ≤ ‖radialInv r.W t y - z‖ := by
    intro y hy
    have hdense : Dense Sd := (TopologicalSpace.exists_countable_dense ℂ).choose_spec.2
    have hcl : y ∈ closure (D ∩ Sd) := hdense.open_subset_closure_inter Metric.isOpen_ball hy
    haveI : NeBot (𝓝[D ∩ Sd] y) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim := ((hinv y hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := D ∩ Sd) (a := y))
    exact ge_of_tendsto (hlim.sub (tendsto_const_nhds (x := z))).norm
      (eventually_nhdsWithin_of_forall fun x hx => ht x ⟨hx.2, hx.1⟩)
  refine ⟨t, Set.disjoint_left.2 fun y hyb hyc => ?_⟩
  have hclosed : IsClosed {u : ℂ | ε ≤ ‖u - z‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hdom : r.dom t ⊆ {u : ℂ | ε ≤ ‖u - z‖} := by
    change radialDomain r.W t ⊆ _
    rw [← (RadGen.bijOn_radialInv (RadSew.contW hc (t : ℝ≥0))).image_eq]
    rintro u ⟨x, hx, rfl⟩
    exact hbound x hx
  exact (not_lt_of_ge (closure_minimal hdom hclosed hyc)) (by simpa [dist_eq_norm] using hyb)

/-- In the colliding regime the same deterministic ball can be avoided by both the
late tip and a finite-time target closure, with positive probability. -/
theorem exists_pos_jointAvoid {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    ∃ n : ℕ, let ε := 1 / ((n : ℝ) + 1); let z := cis (w + π)
      0 < OneRadial q ρ μ w π (tipAvoid z ε ∩ domainAvoid z ε) := by
  let z := cis (w + π)
  let μr := OneRadial q ρ μ w π
  have hπ : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  haveI : IsProbabilityMeasure μr := N20_1G.prob hρ hπ
  have hgood := N20_1G.good hq hρ (w := w) (μ := μ) hπ
  have hs := N20_2.n20_2_of_rightLanding q ρ μ w hq hρ (N20_2.rightLanding hq hρ)
  apply exists_pos_of_ae_iUnion (P := μr)
  filter_upwards [hgood, hs] with r hg hs'
  obtain ⟨hl, hv, hc, -⟩ := hg
  obtain ⟨N, hN, htail, -, hdom⟩ := hs'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨t, ht⟩ := hdom hρa
  refine mem_iUnion.2 ⟨n, ?_, domainAvoid_of_disjoint hc (ht.mono_left ?_)⟩
  · refine tipAvoid_of_eventually hc hv hl (htail.mono fun s hs => ?_)
    have hnot : r.tip s ∉ Metric.ball z ε := fun h => hs (hball h)
    have hz : ε ≤ ‖r.tip s - z‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot
    exact hn.le.trans hz
  · exact (Metric.ball_subset_ball hn.le).trans hball

end IGBlueprint.Lib.N20_1ForceEvent
