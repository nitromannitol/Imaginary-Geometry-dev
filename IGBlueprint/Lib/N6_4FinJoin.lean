import IGBlueprint.Lib.N6_4FinRestart

/-!
# Node 6.4: cutting a chord at the first visit of the far part and gluing it back

* `map_joinC`: reading the two pieces of a simple chord in a chart and gluing them is reading the
  whole chord.
* `live_split`, `cut_dead`: the cut and the tail of the rule `farStop j`.
* `mapM F`: a Borel version of `c ↦ c.map F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov

theorem trace_part_sub {c : Curve} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (c.part u v).trace ⊆ c.trace := by
  rw [N15_1.trace_part c hu huv hv]
  rintro _ ⟨t, -, rfl⟩
  exact N9_8.run_mem_trace c t

theorem finish_part_map {c : Curve} {F : SphereMap} (hc : c.trace ⊆ closure half)
    (hF : ContinuousOn F (closure half)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ((c.part u v).map F).finish = F (c.run v) := by
  rw [finish_map_on ((trace_part_sub hu huv hv).trans hc) hF, N1_1J.part_finish]

theorem start_part_map {c : Curve} {F : SphereMap} (hc : c.trace ⊆ closure half)
    (hF : ContinuousOn F (closure half)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ((c.part u v).map F).start = F (c.run u) := by
  rw [start_map_on ((trace_part_sub hu huv hv).trans hc) hF, N1_1J.part_start]

theorem map_joinC {c : Curve} {F : SphereMap} (hs : c.Simple) (hc : c.trace ⊆ closure half)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    N1_1J.joinC ((c.part 0 τ).map F, (c.part τ 1).map F) = c.map F := by
  have hτI : τ ∈ unitInterval := ⟨hτ.1.le, hτ.2.le⟩
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  set A := (c.part 0 τ).map F with hA
  set B := (c.part τ 1).map F with hB
  have hAf : A.finish = F (c.run τ) := finish_part_map hc hF le_rfl hτ.1.le hτ.2.le
  have hAs : A.start = F (c.run 0) := start_part_map hc hF le_rfl hτ.1.le hτ.2.le
  have hBs : B.start = F (c.run τ) := start_part_map hc hF hτ.1.le hτ.2.le le_rfl
  have hBf : B.finish = F (c.run 1) := finish_part_map hc hF hτ.1.le hτ.2.le le_rfl
  have hne : ∀ {x y : ℝ}, x ∈ unitInterval → y ∈ unitInterval → x ≠ y →
      F (c.run x) ≠ F (c.run y) := fun hx hy h he =>
    h (hs hx hy (hi (hc (N9_8.run_mem_trace c _)) (hc (N9_8.run_mem_trace c _)) he))
  have hab : A.finish = B.start := by rw [hAf, hBs]
  rw [N1_1J.joinC_eq_join hab]
  obtain ⟨θ, hθ0, hθ1, hpa, hpb⟩ := N1_1J.join_parts hab
    ⟨1, h1I, by
      show A.finish ≠ A.start
      rw [hAf, hAs]
      exact hne hτI h0I hτ.1.ne'⟩ (by rw [hBs, hBf]; exact hne hτI h1I hτ.2.ne)
  set D := Curve.join A B
  set q := N17_2Chart.comp F c.rep hF fun u => hc (N17_2Chart.rep_mem_trace c u) with hq
  have hm : ∀ {x y : ℝ} {x' y' : ℝ}, D.part x y = (c.part x' y').map F →
      matchCost (N17_2Raw.piece D.rep x y) (N17_2Raw.piece q x' y') ≤ 0 := by
    intro x y x' y' h
    rw [← CurveBorel.fd_ofRaw, hq, ← N17_2Raw.part_map cpt_half hc hF, ← h]
    have e : D.part x y = Curve.ofRaw (N17_2Raw.piece D.rep x y) := by
      rw [N17_2Glue.part_eq]
      congr 1
      ext s
      show N17_2Glue.partRaw D x y s = _
      rw [N17_2Glue.partRaw_apply, N17_2Window.run_eq]
      rfl
    rw [← e, fd_self]
  have hle : matchCost D.rep q ≤ 0 := by
    refine N17_2Raw.matchCost_le_of_pieces (A := {0, 1}) (u := N1_1J.u2 θ) (v := N1_1J.v2 θ)
      (u' := N1_1J.u2 τ) (v' := N1_1J.v2 τ) (N1_1J.data2 hθ0 hθ1) (N1_1J.data2 hτ.1 hτ.2)
      (fun i hi j hj hij => ?_) fun i hi => ?_
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · simp [N1_1J.u2, N1_1J.v2]
      · simp [N1_1J.u2, N1_1J.v2]
      · exact absurd rfl hij
    · rcases hi with rfl | rfl
      · simp only [N1_1J.u2, N1_1J.v2, ite_true]
        exact hm hpa
      · simp only [N1_1J.u2, N1_1J.v2, one_ne_zero, ↓reduceIte]
        exact hm hpb
  have hd : dist D (c.map F) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    rw [N17_2Chart.map_eq cpt_half hc hF, ← N17_2Chart.ofRaw_rep D, CurveBorel.dist_ofRaw]
    exact hle
  exact dist_eq_zero.1 hd

/-! ### The cut and the tail -/

theorem mem_hits {j : ℝ} {c : Curve} (hc : c.finish = pole) : c ∈ (farStop j).hits :=
  not_disjoint_iff.2 ⟨c.run 1, N9_8.run_mem_trace c 1, by
    rw [show c.run 1 = pole from hc]; exact pole_far j⟩

theorem cut_dead {j : ℝ} {c : Curve} (hc : c.finish = pole) (h : c ∉ (farStop j).live) :
    (farStop j).cut c = c := by
  by_contra hne
  exact h ⟨mem_hits hc, hne⟩

theorem live_split {j : ℝ} (hj : 0 < j) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (h : c ∈ (farStop j).live) : ∃ τ ∈ Ioo (0 : ℝ) 1, (farStop j).cut c = c.part 0 τ ∧
      (farStop j).tail c = c.part τ 1 := by
  have hm := N15_3G1Cut.firstTime_mem c (far j)
  set τ := c.firstTime (far j) with hτ
  have hcut : (farStop j).cut c = c.part 0 τ := rfl
  have h1 : τ ≠ 1 := fun h1 => h.2 (by rw [hcut, h1, part_zero_one'])
  have h0 : τ ≠ 0 := fun h0 => by
    have h2 := N4_6ClosedHit.first_hits (isClosed_far j) h.1
    rw [← hτ, h0, show c.run 0 = pt 0 from hc.1] at h2
    have h3 : realPt 0 ∈ far j := by simpa [realPt] using h2
    exact absurd (real_far.1 h3) (not_le.2 hj)
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hm.1 (Ne.symm h0), lt_of_le_of_ne hm.2 h1⟩
  refine ⟨τ, hτ', hcut, ?_⟩
  show c.after ((farStop j).cut c) = _
  rw [hcut]
  refine after_part (N1_1.Lc_pos_of_ne fun he => ?_) hm
  exact absurd (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he) zero_ne_one

/-! ### A Borel version of the pushforward by a chart -/

def mapM (F : SphereMap) : Curve → Curve :=
  {c : Curve | c.trace ⊆ closure half}.piecewise (fun c => c.map F) id

theorem mapM_eq {F : SphereMap} {c : Curve} (hc : c.trace ⊆ closure half) :
    mapM F c = c.map F := piecewise_eq_of_mem _ _ _ hc

theorem measurable_mapM {F : SphereMap} (hF : ContinuousOn F (closure half)) :
    Measurable (mapM F) :=
  ContinuousOn.measurable_piecewise (N17_2Chart.continuousOn_map cpt_half hF) continuousOn_id
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

end IGBlueprint.Lib.N6_4Fin
