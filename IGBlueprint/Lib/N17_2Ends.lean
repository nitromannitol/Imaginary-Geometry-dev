import IGBlueprint.Lib.N17_2Cell
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Pockets

/-!
# Node 17.2: the ends of the reversed law

Almost every curve of `reverseLaw P` is a chord of `half` from `pt 0` to `pole` passing through any
given point of `frontier half` (`ae_reverse`), when almost every curve of `P` is a chord with
`frontier half` in its trace. The sets involved are closed: `isClosed_mem_trace`,
`continuous_finish`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_2Ends

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Chart

attribute [local instance] sphMetric sph_secondCountable

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, run_coe c u⟩

theorem range_subset_trace {q : RawCurve} {c : Curve} (h : matchCost q c.rep = 0) :
    range q ⊆ c.trace := by
  have hc : IsClosed (range c.rep) := (isCompact_range c.rep.continuous).isClosed
  rw [trace_eq_range]
  rintro _ ⟨u, rfl⟩
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost q c.rep < ε by rw [h]; exact hε)
  exact ⟨c.rep (e u), ⟨_, rfl⟩, (dist_le_sdist _ _).trans_lt ((le_mc q c.rep e u).trans_lt he)⟩

theorem range_subset_trace_ofRaw (q : RawCurve) : range q ⊆ (Curve.ofRaw q).trace :=
  range_subset_trace (by rw [matchCost_comm]; exact N17_2Rev.matchCost_rep_ofRaw q)

theorem isClosed_mem_trace (z : Sph) : IsClosed {c : Curve | z ∈ c.trace} := by
  refine isClosed_of_closure_subset fun c hc => ?_
  rw [mem_setOf_eq, trace_eq_range]
  have hcl : IsClosed (range c.rep) := (isCompact_range c.rep.continuous).isClosed
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨d, hd, hdc⟩ := Metric.mem_closure_iff.1 hc ε hε
  rw [mem_setOf_eq, trace_eq_range] at hd
  obtain ⟨s, hs⟩ := hd
  have hmc : matchCost d.rep c.rep < ε := by
    rw [← dist_ofRaw, ofRaw_rep, ofRaw_rep, dist_comm]
    exact hdc
  obtain ⟨e, he⟩ := exists_mc_lt hmc
  refine ⟨c.rep (e s), ⟨_, rfl⟩, ?_⟩
  rw [← hs]
  exact (dist_le_sdist _ _).trans_lt ((le_mc d.rep c.rep e s).trans_lt he)

theorem finish_eq_out (c : Curve) : c.finish = (Quot.out c) 1 := by
  have h := N4_3Rep.finish_ofRaw (Quot.out c)
  rwa [show Curve.ofRaw (Quot.out c) = c from Quot.out_eq c] at h

theorem sdist_finish_le (a b : Curve) : sdist a.finish b.finish ≤ dist a b := by
  rw [finish_eq_out, finish_eq_out, dist_eq_fd]
  show sdist _ _ ≤ matchCost (Quot.out a) (Quot.out b)
  rw [IGBlueprint.Lib.CurveBorel.matchCost_eq]
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨e, rfl⟩
  have := le_mc (Quot.out a) (Quot.out b) e 1
  rwa [N17_2Glue.iso_one e] at this

theorem continuous_finish : Continuous Curve.finish := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  exact (dist_le_sdist _ _).trans (sdist_finish_le a b)

/-! ### `changeEnds` -/

theorem changeEnds_eq (c : Curve) :
    changeEnds c = Curve.ofRaw (comp exchange (N17_2Rev.revRaw c.rep)
      N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _)) := by
  unfold changeEnds
  rw [N17_2Rev.rev_eq c,
    map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn]

theorem start_changeEnds (c : Curve) : (changeEnds c).start = exchange c.finish := by
  rw [changeEnds_eq, N4_3Rep.start_ofRaw]
  show exchange (c.rep (unitInterval.symm 0)) = exchange (c.run 1)
  rw [unitInterval.symm_zero]
  exact congrArg exchange (run_coe c 1).symm

theorem finish_changeEnds (c : Curve) : (changeEnds c).finish = exchange c.start := by
  rw [changeEnds_eq, N4_3Rep.finish_ofRaw]
  show exchange (c.rep (unitInterval.symm 1)) = exchange (c.run 0)
  rw [unitInterval.symm_one]
  exact congrArg exchange (run_coe c 0).symm

theorem image_trace_subset (c : Curve) : exchange '' c.trace ⊆ (changeEnds c).trace := by
  rw [changeEnds_eq]
  refine Subset.trans ?_ (range_subset_trace_ofRaw _)
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨unitInterval.symm ⟨s, hs⟩, ?_⟩
  show exchange (c.rep (unitInterval.symm (unitInterval.symm ⟨s, hs⟩))) = exchange (c.run s)
  rw [unitInterval.symm_symm]
  exact congrArg exchange (run_coe c ⟨s, hs⟩).symm

theorem trace_changeEnds_subset {c : Curve} (hc : c.trace ⊆ closure half) :
    (changeEnds c).trace ⊆ closure half := by
  rw [changeEnds_eq]
  exact N17_2Comp.trace_ofRaw_subset isClosed_closure fun u =>
    N17_2Raw.mapsTo_exchange (hc (rep_mem_trace c _))

theorem exchange_pole : exchange pole = pt 0 := by
  show dilation (-1) (invert pole) = pt 0
  rw [SphereTopology.invert_pole]
  show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
  rw [mul_zero]

theorem exchange_pt_zero : exchange (pt 0) = pole := by
  show dilation (-1) (invert (pt 0)) = pole
  rw [SphereTopology.invert_pt_zero]
  rfl

theorem exists_exchange {z : Sph} (hz : z ∈ frontier half) :
    ∃ z' ∈ frontier half, exchange z' = z := by
  rcases N17_2Far.frontier_half_cases hz with rfl | ⟨r, rfl⟩
  · refine ⟨pt 0, ?_, exchange_pt_zero⟩
    have h := N17_2Far.pt_real_mem 0
    rwa [Complex.ofReal_zero] at h
  · by_cases hr : r = 0
    · subst hr
      refine ⟨pole, N17_2Far.pole_mem_frontier, ?_⟩
      rw [exchange_pole, Complex.ofReal_zero]
    · refine ⟨pt ((-r⁻¹ : ℝ) : ℂ), N17_2Far.pt_real_mem _, ?_⟩
      have hne : ((-r⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast neg_ne_zero.2 (inv_ne_zero hr)
      rw [N17_2Raw.exchange_pt hne]
      congr 1
      push_cast
      rw [inv_neg, inv_inv]
      ring

/-- **The ends of the reversed law.** -/
theorem ae_reverse (P : Measure Curve) (hae : ∀ᵐ c ∂P, halfChord c ∧ frontier half ⊆ c.trace)
    {z : Sph} (hz : z ∈ frontier half) : ∀ᵐ c ∂reverseLaw P, halfChord c ∧ z ∈ c.trace := by
  let S : Set Curve := {c | (c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half) ∧
    z ∈ c.trace}
  have hS : MeasurableSet S :=
    ((N4_3Start.measurableSet_start _).inter
      ((isClosed_eq continuous_finish continuous_const).measurableSet.inter
        (isClosed_traceIn (K := closure half) isClosed_closure).measurableSet)).inter
      (isClosed_mem_trace z).measurableSet
  have h : ∀ᵐ c ∂P.map changeEnds, c ∈ S := by
    refine (ae_map_iff N17_2Rev.measurable_changeEnds.aemeasurable
      (p := fun c => c ∈ S) hS).2 ?_
    obtain ⟨z', hz', hzz⟩ := exists_exchange hz
    filter_upwards [hae] with c hc
    obtain ⟨⟨h0, h1, htr⟩, hfr⟩ := hc
    show (_ ∧ _ ∧ _) ∧ _
    refine ⟨⟨?_, ?_, trace_changeEnds_subset htr⟩, ?_⟩
    · rw [start_changeEnds, h1, exchange_pole]
    · rw [finish_changeEnds, h0, exchange_pt_zero]
    · exact image_trace_subset c ⟨z', hfr hz', hzz⟩
  filter_upwards [h] with c hc
  exact hc

end IGBlueprint.Lib.N17_2Ends
