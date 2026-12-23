import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_ObsChart

/-!
Part of the piece `goodOn_of_trueData` (PiecesData): the clauses of `OuterObservation.good` which need no geometry of the
receivers. On `Base` the two observed lines end at the pole, the disk chart exists, and the seed disks are as required; the
marks `jumps` are sorted in one turn whatever the lines are.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- On `Base` a path starts off the pole and `0` lies off the two observed lines. -/
theorem base_off (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) :
    (line e x γ false).start ≠ pole ∧
      pt 0 ∉ (line e x γ false).trace ∪ (line e x γ true).trace := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htimes, -, hfin, -, -, -, -, hfront, -⟩ := hj.1 false
  constructor
  · intro hs
    have h0 : (0 : ℝ) ∈ (line e x γ false).times pole := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    rw [htimes] at h0
    exact zero_ne_one (mem_singleton_iff.1 h0)
  · intro h0
    have h1 := hfront hfin
    rw [connectedComponentIn_eq_empty (show pt 0 ∉ ((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ from
      fun hc => hc h0), frontier_empty] at h1
    exact h1

/-- **The chart clauses of `good`** on `Base`, for any decoration. -/
theorem chart_of_base (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) :
    let M := obs e δ x γ
    M.paths.1.finish = pole ∧ M.paths.2.finish = pole ∧
      M.diskChart (pt 0) = pt 0 ∧ Extended M.diskChart disc M.region ∧
      0 < (deriv (localCoord M.diskChart) 0).re ∧ (deriv (localCoord M.diskChart) 0).im = 0 ∧
      (∀ z ∉ closure disc, M.diskChart z = pole) ∧
      (∀ j, M.seeds j ∈ points (M.auxiliary j)) ∧
      Disjoint (points (M.auxiliary false)) (points (M.auxiliary true)) := by
  intro M
  obtain ⟨hs, h0⟩ := base_off e x γ h
  obtain ⟨-, -, -, -, -, hdis, hj⟩ := h
  have hF : (line e x γ false).finish = pole := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj.1 false
    exact hf
  have hT : (line e x γ true).finish = pole := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj.1 true
    exact hf
  have hchart := Classical.epsilon_spec (p := fun f : SphereMap => f (pt 0) = pt 0 ∧ Extended f disc M.region ∧
    0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole)
    (Lib.N78_ObsChart.exists_obs_chart _ _ hF hT hs h0)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hchart
  refine ⟨hF, hT, h1, h2, h3, h4, h5, fun j => ?_, hdis⟩
  obtain ⟨-, -, -, -, -, -, hseed, -⟩ := hj.1 j
  exact hseed

namespace Datum

/-- **The jump clause of `good`**: the marks are in increasing order in one turn. -/
theorem jumps_sorted (p : PairParameters) (e : Exp) (m : Curve × Curve) :
    ((jumps p e m).map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ jumps p e m, a.1 ∈ Ico 0 fullTurn := by
  have hT : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  unfold jumps
  split_ifs with h
  · set l := h.toFinset.sort (· ≤ ·) with hl
    have hmem : ∀ b ∈ l, b ∈ Ioo (0 : ℝ) fullTurn := fun b hb => by
      have hb' : b ∈ breaks p e m := by
        rw [hl, Finset.mem_sort, Set.Finite.mem_toFinset] at hb
        exact hb
      exact hb'.1
    have hmap : ∀ (f : ℝ → ℝ → ℝ),
        (List.zipWith (fun a b => (b, f a b)) (0 :: l) l).map Prod.fst = l := by
      intro f
      have key : ∀ (s t : List ℝ), t.length ≤ s.length →
          (List.zipWith (fun a b => (b, f a b)) s t).map Prod.fst = t := by
        intro s t
        induction t generalizing s with
        | nil => simp
        | cons b t ih =>
          intro hlen
          cases s with
          | nil => simp at hlen
          | cons a s => simpa using ih s (by simpa using hlen)
      exact key _ _ (by simp)
    constructor
    · rw [List.map_cons, hmap, List.pairwise_cons]
      exact ⟨fun b hb => (hmem b hb).1, (h.toFinset.sortedLT_sort).pairwise⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨le_rfl, hT⟩
      · have h1 : a.1 ∈ l := by
          rw [← hmap (fun a b => heightFrom p e m b - heightFrom p e m a)]
          exact List.mem_map_of_mem ha
        exact ⟨(hmem _ h1).1.le, (hmem _ h1).2⟩
  · exact ⟨by simp, by simp⟩

/-- The receiver interval consists of angles of `receiverSet`, whether or not it is bounded or the middle angle is
defined. -/
theorem ends_subset (e : Exp) (m : Curve × Curve) (j : Bool) :
    Ioo (receiverEnds e m j).1 (receiverEnds e m j).2 ⊆ receiverSet e m j := by
  intro y hy
  set μ := midAngle e m j with hμ
  set R := receiverSet e m j with hR
  set S1 := {y | y ≤ μ ∧ Icc y μ ⊆ R} with hS1
  set S2 := {y | μ ≤ y ∧ Icc μ y ⊆ R} with hS2
  have h1 : sInf S1 < y := hy.1
  have h2 : y < sSup S2 := hy.2
  by_cases hm : μ ∈ R
  · have n1 : S1.Nonempty := ⟨μ, le_rfl, by simpa using hm⟩
    have n2 : S2.Nonempty := ⟨μ, le_rfl, by simpa using hm⟩
    rcases le_total y μ with hle | hle
    · obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt n1 h1
      exact hz.2 ⟨hzy.le, hle⟩
    · obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup n2 h2
      exact hz.2 ⟨hle, hyz.le⟩
  · have e1 : S1 = ∅ := eq_empty_of_forall_notMem fun z hz => hm (hz.2 ⟨hz.1, le_rfl⟩)
    have e2 : S2 = ∅ := eq_empty_of_forall_notMem fun z hz => hm (hz.2 ⟨le_rfl, hz.1⟩)
    rw [e1, Real.sInf_empty] at h1
    rw [e2, Real.sSup_empty] at h2
    exact absurd (h1.trans h2) (lt_irrefl _)

/-- The two receivers do not meet on the circle, when the arc of one line misses the other line. -/
theorem receivers_disjoint (e : Exp) (m : Curve × Curve) (hsub : ∀ j, e.arc j ⊆ unitInterval)
    (hoff : Disjoint ((lineOf m false).run '' e.arc false) (lineOf m true).trace) :
    Disjoint (cis '' Ioo (receiverEnds e m false).1 (receiverEnds e m false).2)
      (cis '' Ioo (receiverEnds e m true).1 (receiverEnds e m true).2) := by
  rw [disjoint_left]
  rintro w ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have h1 := (ends_subset e m false ha).1
  have h2 := (ends_subset e m true hb).1
  have he : edge e m b = edge e m a := by
    simp only [edge, hab]
  rw [he] at h2
  exact disjoint_left.1 hoff h1 (image_mono (hsub true) h2)

end Datum

/-- **Disjoint receivers** on `Base`, for the true marks. -/
theorem receivers_disjoint_of_base (p : PairParameters) (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ)
    (hδ : δ e (line e x γ false, line e x γ true) = Datum.trueDec p e (line e x γ false, line e x γ true)) :
    let M := obs e δ x γ
    Disjoint (cis '' M.receivers false) (cis '' M.receivers true) := by
  intro M
  have hE : M.receiverEnds = Datum.receiverEnds e (line e x γ false, line e x γ true) :=
    show (δ e (line e x γ false, line e x γ true)).1 = _ by rw [hδ]; rfl
  unfold OuterObservation.receivers
  rw [hE]
  obtain ⟨-, -, -, -, -, -, hj⟩ := h
  refine Datum.receivers_disjoint e _ (fun j => ?_) ?_
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, harc, -⟩ := hj.1 j
    exact Ioo_subset_Icc_self.trans (harc.trans Ioo_subset_Icc_self)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hoff, -⟩ := hj.1 false
    exact hoff

#print axioms base_off
#print axioms chart_of_base
#print axioms Datum.jumps_sorted
#print axioms receivers_disjoint_of_base

end IGBlueprint.E3
