import IGBlueprint.Lib.N73_1FinGood
import IGBlueprint.Lib.N73_1FinAs
import IGBlueprint.Lib.SimpleRaw
import IGBlueprint.Lib.N14_2FinLaw
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N24_5I
import IGBlueprint.S73ChangesData

/-! The curves of regular rays: they lie on the carrier of the statement, their
laws are carried by compact subsets of it, and nearby rays give nearby curves. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N24_5 IGBlueprint.Lib.N24_5Ray

attribute [-instance] curveTopology

/-- Proper curves, simple ones when `b` holds. -/
def carrier (b : Prop) : Set Curve := {c | c ∈ properCurves ∧ (b → c.Simple)}

theorem openTrace_sub {p : RawCurve} (h : p 0 ≠ p 1) :
    (Curve.ofRaw p).openTrace ⊆ p '' {u | u ≠ 0 ∧ u ≠ 1} := by
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (eq_of_clock_eq p (zero_le_one : (0 : unitInterval) ≤ 1) (by rw [clock_zero, ← h'])) h
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨u, hu⟩ := Phi_surj p hL ⟨t, ht.1.le, ht.2.le⟩
  have hu' : (Curve.ofRaw p).run t = p u := by
    rw [run_mk _ ⟨ht.1.le, ht.2.le⟩, rep_ofRaw hL, ← hu, q_Phi p hL]
  refine ⟨u, ⟨?_, ?_⟩, hu'.symm⟩
  · rintro rfl
    rw [Phi_zero p hL] at hu
    exact ht.1.ne (congrArg Subtype.val hu)
  · rintro rfl
    rw [Phi_one p hL] at hu
    exact ht.2.ne' (congrArg Subtype.val hu)

theorem pathFun_one (e : PlaneRay) : pathFun e 1 = pole := by
  unfold pathFun
  simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]

theorem pathFun_mid (e : PlaneRay) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    pathFun e t = pt (e.η (Real.log (t / (1 - t)))) := by
  unfold pathFun
  simp only [not_le.2 h0, h1, ↓reduceIte]

variable {b : Prop} {r r' : PlaneRay}

theorem Good.path_mem (h : Good b r) : r.path ∈ carrier b := by
  rw [path_eq_ofRaw h.gen h.trans]
  set p := rawPath h.gen h.trans
  have hp (u : unitInterval) : p u = pathFun r u := rfl
  have p0 : p 0 = pt 0 := pathFun_zero r
  have p1 : p 1 = pole := pathFun_one r
  have hmid {u : unitInterval} (hu : u ≠ 0 ∧ u ≠ 1) : p u = pt (r.η (Real.log ((u : ℝ) / (1 - u)))) :=
    pathFun_mid r (lt_of_le_of_ne u.2.1 fun h => hu.1 (Subtype.ext h.symm))
      (lt_of_le_of_ne u.2.2 fun h => hu.2 (Subtype.ext h))
  have hmid0 {u : unitInterval} (hu : u ≠ 0 ∧ u ≠ 1) : p u ≠ pt 0 := by
    rw [hmid hu]; exact fun hh => h.ne _ (OnePoint.coe_injective hh)
  have hmid1 {u : unitInterval} (hu : u ≠ 0 ∧ u ≠ 1) : p u ≠ pole := by
    rw [hmid hu]; exact SphereRiemann.pt_ne_pole _
  have h01 : p 0 ≠ p 1 := by rw [p0, p1]; exact SphereRiemann.pt_ne_pole _
  refine ⟨⟨by rw [start_ofRaw, p0], by rw [finish_ofRaw, p1], ?_⟩, fun hb => ?_⟩
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨u, hu, rfl⟩ := openTrace_sub h01 hx
    rcases hx' with hx' | hx'
    · exact hmid0 hu hx'
    · exact hmid1 hu hx'
  · refine (SimpleRaw.simple_ofRaw fun u v huv => ?_).1
    by_cases hu0 : u = 0
    · by_contra hne
      by_cases hv1 : v = 1
      · exact h01 (by rw [← hu0, ← hv1]; exact huv)
      · exact hmid0 ⟨fun h => hne (hu0.trans h.symm), hv1⟩ (by rw [← huv, hu0, p0])
    by_cases hu1 : u = 1
    · by_contra hne
      by_cases hv0 : v = 0
      · exact h01 (by rw [← hu1, ← hv0]; exact huv.symm)
      · exact hmid1 ⟨hv0, fun h => hne (hu1.trans h.symm)⟩ (by rw [← huv, hu1, p1])
    by_cases hv0 : v = 0
    · exact (hmid0 ⟨hu0, hu1⟩ (by rw [huv, hv0, p0])).elim
    by_cases hv1 : v = 1
    · exact (hmid1 ⟨hu0, hu1⟩ (by rw [huv, hv1, p1])).elim
    rw [hmid ⟨hu0, hu1⟩, hmid ⟨hv0, hv1⟩] at huv
    have h1 := h.inj hb (OnePoint.coe_injective huv)
    have pos {w : unitInterval} (hw0 : w ≠ 0) (hw1 : w ≠ 1) : 0 < (w : ℝ) ∧ 0 < 1 - (w : ℝ) :=
      ⟨lt_of_le_of_ne w.2.1 fun h => hw0 (Subtype.ext h.symm),
        sub_pos.2 (lt_of_le_of_ne w.2.2 fun h => hw1 (Subtype.ext h))⟩
    obtain ⟨a1, a2⟩ := pos hu0 hu1
    obtain ⟨a3, a4⟩ := pos hv0 hv1
    have h2 := Real.log_injOn_pos (div_pos a1 a2) (div_pos a3 a4) h1
    rw [div_eq_div_iff a2.ne' a4.ne'] at h2
    exact Subtype.ext (by linarith)

theorem measurableSet_carrier (b : Prop) : MeasurableSet (carrier b) := by
  have h1 : MeasurableSet properCurves := by
    have e : properCurves = {c : Curve | c.start = pt 0} ∩ ({c : Curve | c.finish = pole} ∩
        ({c : Curve | pt 0 ∉ c.openTrace} ∩ {c : Curve | pole ∉ c.openTrace})) := by
      ext c
      simp only [properCurves, mem_ofPred_eq, mem_inter_iff, Set.disjoint_right, mem_insert_iff,
        mem_singleton_iff, forall_eq_or_imp, forall_eq]
    rw [e]
    letI := sphMetric
    letI := sph_secondCountable
    letI := sph_borel'
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ((N14_2Fin.measurableSet_avoid _).inter
      (N14_2Fin.measurableSet_avoid _)))
    · exact (N1_1.measurable_run 0) (measurableSet_singleton _)
    · exact (N1_1.measurable_run 1) (measurableSet_singleton _)
  by_cases hb : b
  · have e : carrier b = properCurves ∩ {c | c.Simple} := by ext c; simp [carrier, hb]
    rw [e]
    exact h1.inter N15_6P.measurableSet_simple
  · have e : carrier b = properCurves := by ext c; simp [carrier, hb]
    rw [e]
    exact h1

/-- A finite law on a Polish space is carried by compact subsets of any Borel
set of full measure. -/
theorem tightIn_of_ae {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂μ, x ∈ A) : TightIn μ A := by
  intro ε hε
  obtain ⟨K, hKA, hK, hlt⟩ := hA.exists_isCompact_diff_lt (measure_ne_top μ A) hε.ne'
  refine ⟨K, hKA, hK, ?_⟩
  refine (measure_mono_ae ?_).trans hlt.le
  filter_upwards [h] with x hx hxK
  exact ⟨hx, hxK⟩

theorem path_eq_M (h : Good b r) : r.path = pathM r := path_eq_pathM (mem_regSet h.gen h.trans)

theorem map_path {M : Measure PlaneRay} (h : ∀ᵐ r ∂M, Good b r) :
    M.map PlaneRay.path = M.map pathM := Measure.map_congr (h.mono fun _ hr => path_eq_M hr)

theorem aemeasurable_path {M : Measure PlaneRay} (h : ∀ᵐ r ∂M, Good b r) :
    AEMeasurable PlaneRay.path M :=
  measurable_pathM.aemeasurable.congr (h.mono fun _ hr => (path_eq_M hr).symm)

/-- The law of the curve of a regular ray is carried by compact sets of the carrier. -/
theorem tight_path {M : Measure PlaneRay} [IsProbabilityMeasure M] (h : ∀ᵐ r ∂M, Good b r) :
    TightIn (M.map PlaneRay.path) (carrier b) := by
  haveI : IsProbabilityMeasure (M.map PlaneRay.path) := prob_map (aemeasurable_path h)
  haveI : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  refine tightIn_of_ae (measurableSet_carrier b) ?_
  exact (ae_map_iff (aemeasurable_path h) (measurableSet_carrier b)).2 (h.mono fun _ hr => hr.path_mem)

/-- Uniformly close rays have close curves. -/
theorem path_dist {b' : Prop} (h : Good b r) (h' : Good b' r') {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ t, sdist (pt (r.η t)) (pt (r'.η t)) ≤ δ) : dist r.path r'.path ≤ δ := by
  rw [path_eq_ofRaw h.gen h.trans, path_eq_ofRaw h'.gen h'.trans, dist_ofRaw]
  refine (matchCost_le_mc _ _ (OrderIso.refl _)).trans (mc_le _ _ _ fun u => ?_)
  change sdist (pathFun r u) (pathFun r' u) ≤ δ
  unfold pathFun
  split_ifs
  · rw [sdist_self]; exact hδ
  · exact hd _
  · rw [sdist_self]; exact hδ

end IGBlueprint.Lib.N73_1Fin
