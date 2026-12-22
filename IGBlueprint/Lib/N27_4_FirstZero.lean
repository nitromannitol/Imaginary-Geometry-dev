import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Node 27.4: a measurable first zero read at rational times (cards 71 and 72)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric

namespace IGBlueprint.Lib.N27_4

/-- The rational stop `q` is past a zero of the sample `x` on `[r, q]`. -/
def PastZero (r : ℚ) (x : ℚ → ℝ) (q : ℚ) : Prop :=
  (r : ℝ) < q ∧ ∀ j : ℕ, ∃ p : ℚ, (r : ℝ) ≤ p ∧ (p : ℝ) ≤ q ∧ x p < 1 / ((j : ℝ) + 1)

/-- The first zero after `r`, capped at `1`, read from the values at rational times. -/
def firstZero (r : ℚ) (x : ℚ → ℝ) : ℝ :=
  sInf (insert 1 {b : ℝ | ∃ q : ℚ, b = q ∧ PastZero r x q})

open Classical in
theorem firstZero_eq_iInf (r : ℚ) (x : ℚ → ℝ) :
    firstZero r x = ⨅ i : Option ℚ, i.elim (1 : ℝ) (fun q => if PastZero r x q then (q : ℝ) else 1) := by
  have e : insert 1 {b : ℝ | ∃ q : ℚ, b = q ∧ PastZero r x q} =
      range fun i : Option ℚ => i.elim (1 : ℝ) (fun q => if PastZero r x q then (q : ℝ) else 1) := by
    ext b
    constructor
    · rintro (rfl | ⟨q, rfl, hq⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some q, if_pos hq⟩
    · rintro ⟨_ | q, rfl⟩
      · exact mem_insert _ _
      · by_cases hq : PastZero r x q
        · exact mem_insert_of_mem _ ⟨q, if_pos hq, hq⟩
        · change (if PastZero r x q then (q : ℝ) else 1) ∈ _
          rw [if_neg hq]
          exact mem_insert _ _
  unfold firstZero iInf
  rw [e]

theorem measurableSet_pastZero (r q : ℚ) : MeasurableSet {x : ℚ → ℝ | PastZero r x q} := by
  have e : {x : ℚ → ℝ | PastZero r x q} = {_x : ℚ → ℝ | (r : ℝ) < q} ∩
      ⋂ j : ℕ, ⋃ (p : ℚ) (_ : (r : ℝ) ≤ p ∧ (p : ℝ) ≤ q), {x | x p < 1 / ((j : ℝ) + 1)} := by
    ext x
    simp only [PastZero, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop, and_assoc]
  rw [e]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => ?_)
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply p) measurable_const

theorem measurable_firstZero (r : ℚ) : Measurable (firstZero r) := by
  classical
  have e : firstZero r = fun x => ⨅ i : Option ℚ,
      i.elim (1 : ℝ) (fun q => if PastZero r x q then (q : ℝ) else 1) :=
    funext (firstZero_eq_iInf r)
  rw [e]
  refine Measurable.iInf fun i => ?_
  cases i with
  | none => exact measurable_const
  | some q => exact Measurable.ite (measurableSet_pastZero r q) measurable_const measurable_const

/-- The value of `firstZero` is the first zero of any continuous function carrying the sample up
to that zero. Nothing is assumed after `u`. -/
theorem firstZero_eq {r : ℚ} {x : ℚ → ℝ} {u : ℝ} (hru : (r : ℝ) < u) (hu1 : u < 1)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (r : ℝ) u))
    (hFx : ∀ p : ℚ, (p : ℝ) ∈ Icc (r : ℝ) u → F p = x p)
    (hpos : ∀ t ∈ Ico (r : ℝ) u, 0 < F t) (hu0 : F u = 0) :
    firstZero r x = u := by
  have hlow : ∀ b ∈ insert 1 {b : ℝ | ∃ q : ℚ, b = q ∧ PastZero r x q}, u ≤ b := by
    rintro b (rfl | ⟨q, rfl, hrq, hq⟩)
    · exact hu1.le
    by_contra hlt
    push Not at hlt
    have hsub : Icc (r : ℝ) q ⊆ Icc (r : ℝ) u := Icc_subset_Icc le_rfl hlt.le
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hrq.le) (hF.mono hsub)
    have htpos : 0 < F t := hpos t ⟨ht.1, ht.2.trans_lt hlt⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt htpos
    obtain ⟨p, hp1, hp2, hp3⟩ := hq j
    have h1 : F t ≤ F p := hmin ⟨hp1, hp2⟩
    rw [hFx p (hsub ⟨hp1, hp2⟩)] at h1
    exact absurd (hp3.trans hj) (not_lt.2 h1)
  have hbdd : BddBelow (insert 1 {b : ℝ | ∃ q : ℚ, b = q ∧ PastZero r x q}) := ⟨u, hlow⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
    (le_csInf (insert_nonempty _ _) hlow)
  obtain ⟨q, huq, hqa⟩ := exists_rat_btwn (lt_min ha hu1)
  refine (csInf_le hbdd (mem_insert_of_mem _ ⟨q, rfl, hru.trans huq, fun j => ?_⟩)).trans
    (hqa.le.trans (min_le_left _ _))
  have hcw : ContinuousWithinAt F (Icc (r : ℝ) u) u := hF u (right_mem_Icc.2 hru.le)
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousWithinAt_iff.1 hcw (1 / ((j : ℝ) + 1))
    Nat.one_div_pos_of_nat
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max (r : ℝ) (u - δ) < u from
    max_lt hru (by linarith))
  have hpI : (p : ℝ) ∈ Icc (r : ℝ) u := ⟨(le_max_left _ _).trans hp1.le, hp2.le⟩
  refine ⟨p, hpI.1, hp2.le.trans huq.le, ?_⟩
  have h1 := hδF hpI (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (r : ℝ) (u - δ)], by linarith⟩)
  rw [hu0, Real.dist_eq, sub_zero] at h1
  rw [← hFx p hpI]
  exact (le_abs_self _).trans_lt h1

/-- Card 71: the first zero of a family with measurable coordinates is measurable. -/
theorem measurable_firstZero_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℚ → ℝ}
    (hf : ∀ q, Measurable fun ω => f ω q) (r : ℚ) : Measurable fun ω => firstZero r (f ω) :=
  (measurable_firstZero r).comp (measurable_pi_iff.2 hf)

/-- The first entrance of a continuous path in a closed set, read from the distances at rational
times. Nothing is assumed about the path after `u`. -/
theorem firstZero_infDist_eq {X : Type*} [PseudoMetricSpace X] {r : ℚ} {u : ℝ}
    (hru : (r : ℝ) < u) (hu1 : u < 1) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc (r : ℝ) u))
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty)
    (hout : ∀ t ∈ Ico (r : ℝ) u, γ t ∉ K) (hin : γ u ∈ K) :
    firstZero r (fun q => infDist (γ q) K) = u :=
  firstZero_eq (F := fun t => infDist (γ t) K) hru hu1
    ((continuous_infDist_pt K).comp_continuousOn hγ) (fun _ _ => rfl)
    (fun t ht => (hK.notMem_iff_infDist_pos hKne).1 (hout t ht))
    (infDist_zero_of_mem hin)

end IGBlueprint.Lib.N27_4
