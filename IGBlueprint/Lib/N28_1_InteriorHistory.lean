import IGBlueprint.Lib.N28_1TipCode
import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N20_1StartEvent

/-! Q011 A. The full initial open-disk history condition is Borel in
the stopped record. Each compact positive-time subinterval has a
strict norm margin, measured by countably many causal tip reads. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1InteriorHistory

open N20_1 N20_1Z

def interiorHistory (s : ℝ≥0) : Set Hist :=
  {h | ∀ n : ℕ,∃ m : ℕ,∀ t∈segmentSamples s,
    ‖N20_1T.tipM (max (s/((n:ℝ≥0)+1)) t) h.1‖≤1-1/((m:ℝ)+1)}

theorem measurableSet_interiorHistory (s : ℝ≥0) : MeasurableSet (interiorHistory s) := by
  have he : interiorHistory s=⋂ n : ℕ,⋃ m : ℕ,⋂ t∈segmentSamples s,
      {h : Hist | ‖N20_1T.tipM (max (s/((n:ℝ≥0)+1)) t) h.1‖≤1-1/((m:ℝ)+1)} := by
    ext h;simp [interiorHistory]
  rw [he]
  refine MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun m=>
    MeasurableSet.biInter (segmentSamples_countable s) fun t ht=>?_
  exact measurableSet_le ((N20_1T.measurable_tipM _).comp measurable_fst).norm measurable_const

theorem tipM_past {r : Radial} (hW : Continuous r.W) {s t : ℝ≥0} (ht : t≤ s)
    (hg : diskGenerated r.W t) : N20_1T.tipM t (r.past s).1=r.tip t := by
  let V := (r.past s).1
  have hV : Continuous V := hW.comp (continuous_const.min continuous_id)
  have hprefix (u : ℝ≥0) (hu : u≤t) : cis (V u)=cis (r.W u) := by
    simp [V,Radial.past,min_eq_right (hu.trans ht)]
  have hg' := (N20_0.diskGenerated_prefix_of_cis hprefix).2 hg
  rw [N20_1T.tipM_eq hV hg']
  exact (N20_0.radial_geometry_prefix_of_cis hprefix t le_rfl).2.2.2

/-- This is precisely the interior condition on the actual positive
prefix. Time zero is excluded because the launch is on the circle. -/
theorem interiorHistory_iff {r : Radial} {s : ℝ≥0} (hs : 0 < s) (hW : Continuous r.W)
    (hc : Continuous r.tip) (hg : ∀ t≤ s,diskGenerated r.W t) :
    r.past s∈interiorHistory s ↔ MapsTo r.tip (Ioc 0 s) D := by
  let a (n : ℕ) : ℝ≥0 := s/((n:ℝ≥0)+1)
  have ha (n : ℕ) : 0<a n := div_pos hs (by positivity)
  have has (n : ℕ) : a n≤ s := div_le_self (zero_le) (by exact le_add_of_nonneg_left zero_le)
  constructor
  · intro hh t ht
    obtain ⟨n,hn⟩ := exists_nat_gt ((s:ℝ)/(t:ℝ))
    have hat : a n≤t := by
      apply NNReal.coe_le_coe.1
      change (s:ℝ)/((n:ℝ)+1)≤t
      have hmul := (div_lt_iff₀ (show (0:ℝ)<t by exact_mod_cast ht.1)).1 hn
      exact (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2 (by nlinarith)
    obtain ⟨m,hm⟩ := hh n
    let C := {v : ℝ≥0 | ‖r.tip (max (a n) v)‖≤1-1/((m:ℝ)+1)}
    have hC : IsClosed C := isClosed_le (hc.comp (continuous_const.max continuous_id)).norm continuous_const
    have hsub : segmentSamples s⊆C := by
      intro v hv
      have hvs : max (a n) v≤ s := max_le (has n) (segmentSamples_subset s hv)
      have he := hm v hv
      change ‖N20_1T.tipM (max (a n) v) (r.past s).1‖≤_ at he
      rwa [tipM_past hW hvs (hg _ hvs)] at he
    have htC := closure_minimal hsub hC (Iic_subset_closure_segmentSamples s ht.2)
    change ‖r.tip (max (a n) t)‖≤_ at htC
    rw [max_eq_right hat] at htC
    apply mem_ball_zero_iff.2 (htC.trans_lt _)
    have hp : 0<1/((m:ℝ)+1) := by positivity
    linarith
  · intro h n
    obtain ⟨u,hu,hmax⟩ := (isCompact_Icc (a:=a n) (b:=s)).exists_isMaxOn
      ⟨s,⟨has n,le_rfl⟩⟩ hc.norm.continuousOn
    have huD := mem_ball_zero_iff.1 (h ⟨(ha n).trans_le hu.1,hu.2⟩)
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.2 huD)
    refine ⟨m,fun t ht=>?_⟩
    have hts : max (a n) t≤ s := max_le (has n) (segmentSamples_subset s ht)
    rw [show s/((n:ℝ≥0)+1)=a n from rfl,tipM_past hW hts (hg _ hts)]
    have hh : ‖r.tip (max (a n) t)‖≤‖r.tip u‖ := hmax ⟨le_max_left _ _,hts⟩
    linarith

end IGBlueprint.Lib.N28_1InteriorHistory

#print axioms IGBlueprint.Lib.N28_1InteriorHistory.interiorHistory
#print axioms IGBlueprint.Lib.N28_1InteriorHistory.measurableSet_interiorHistory
#print axioms IGBlueprint.Lib.N28_1InteriorHistory.tipM_past
#print axioms IGBlueprint.Lib.N28_1InteriorHistory.interiorHistory_iff
