import IGBlueprint.Lib.N78_MzaCho
import IGBlueprint.Lib.N78_MzaLin
import IGBlueprint.Lib.N78_MylDpB
import IGBlueprint.Lib.N78_MxjArr

/-!
# Node 78.1, `cx_mass`, `LandStep`: the boundary line arrives in the receiver

`arrives_line`: the part of the boundary line after the stop, up to the edge, is in the plane a piece of the moving path which ends at its arrival on the observed line.
In the disk chart this path ends in the receiver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mza

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxy (look edgeOf Arrives)

attribute [-instance] IGBlueprint.curveTopology

/-- A path which is seen near the point `θ` at the end arrives. -/
theorem arrives_of {o : OuterObservation} (ho : o.good) {l : Lens} {s : Bool} {θ : ℝ} (hθ : θ ∈ o.receivers s) {f : ℝ → Sph} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ v ∈ Ico (0:ℝ) 1, f v ≠ f 1) (h : ∀ n, ∃ a < (1:ℝ), ∀ v ∈ Ioo a 1, Seen o θ n (look l (f v))) : Arrives o l s (Curve.ofFun f) := by
  obtain ⟨φ, c⟩ := N62_7Fin.exists_clocked hf
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ : ∀ v ∈ Ico (0:ℝ) 1, φ v < 1 := fun v hv => by
    have hv' := Ico_subset_Icc_self hv
    refine (c.maps hv').2.lt_of_ne fun e => hne v hv ?_
    rw [← c.run v hv', ← c.run 1 h01, e, c.one]
  refine ⟨ho, θ, hθ, fun n => ?_⟩
  obtain ⟨a, ha, h1⟩ := h n
  have ha' : max a 0 ∈ Ico (0:ℝ) 1 := ⟨le_max_right _ _, max_lt ha one_pos⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (hφ _ ha'))
  refine ⟨m, fun t t1 t2 => ?_⟩
  have t3 : φ (max a 0) < t := by linarith
  have t4 : (t:ℝ) ∈ Icc (0:ℝ) 1 := ⟨(c.maps (Ico_subset_Icc_self ha')).1.trans t3.le, t2.le⟩
  obtain ⟨v, hv, e⟩ := c.surj t4
  rw [← e, c.run v hv]
  refine h1 v ⟨(le_max_left a 0).trans_lt (lt_of_not_ge fun h => absurd (c.mono hv (Ico_subset_Icc_self ha') h) (not_le.2 (e ▸ t3))), ?_⟩
  refine hv.2.lt_of_ne fun e' => ?_
  rw [e', c.one] at e
  exact absurd e.symm t2.ne

variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray}

/-- From the arrival on the path is on the observed line. -/
theorem tail_on (j : Bool) (hB : Base e x γ) {v : ℝ} (hv : v ∈ Icc (arrive e x γ j) 1) : (pr x j).run v ∈ (line e x γ j).trace := by
  have hm : arrive e x γ j ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have hon : (aux e x γ j).finish ∈ (pr x j).trace := (hB.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1
  have hs : (pr x j).run (arrive e x γ j) = (aux e x γ j).finish := (N17_2Step.firstTime_spec hon).2
  have hj : (aux e x γ j).finish = ((pr x j).part (arrive e x γ j) 1).start := by
    rw [N60_4Fin.part_start, hs]
  rw [line, N7_3Pocket.trace_join hj, N15_1.trace_part _ hm.1 hm.2 le_rfl]
  exact Or.inr ⟨v, hv, rfl⟩

theorem lines_of (j : Bool) : (line e x γ j).trace ⊆ (obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace := by
  cases j
  · exact subset_union_left
  · exact subset_union_right

/-- Before the arrival the path is in the region, off the lines. -/
theorem before_in (j : Bool) (hB : Base e x γ) {v : ℝ} (hv : v ∈ Ico 0 (arrive e x γ j)) : (pr x j).run v ∈ (obs e δ x γ).region :=
  (hB.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.2.2.2.2.1 ⟨v, hv, rfl⟩

theorem region_off {o : OuterObservation} {q : Sph} (h : q ∈ o.region) : q ∉ o.paths.1.trace ∪ o.paths.2.trace := connectedComponentIn_subset _ _ h

/-- **The path is seen near the receiver before its arrival.** -/
theorem seen_path {p : PairParameters} {j : Bool} (hB : Base e x γ) (hG : DecorGood p e δ x γ) : ∃ θ ∈ (obs e δ x γ).receivers j, ∀ n,
    ∃ a < arrive e x γ j, ∀ v ∈ Ioo a (arrive e x γ j), 0 ≤ v → Seen (obs e δ x γ) θ n ((pr x j).run v) := by
  obtain ⟨ho, -, hG⟩ := hG
  obtain ⟨θ, hθ, hT⟩ := hG j
  refine ⟨θ, hθ, fun n => ?_⟩
  have hU : {q : Sph | q ≠ pole ∧ ‖value q - cis θ‖ < 1 / ((n:ℝ) + 1)} ∈ 𝓝 (pt (cis θ)) := by
    have h1 : ContinuousAt value (pt (cis θ)) := N78_FlfFin.value_at (OnePoint.coe_ne_infty _)
    have h2 : ∀ᶠ q in 𝓝 (pt (cis θ)), ‖value q - cis θ‖ < 1 / ((n:ℝ) + 1) := by
      have h3 : ContinuousAt (fun q => ‖value q - cis θ‖) (pt (cis θ)) := (h1.sub continuousAt_const).norm
      refine h3.eventually (gt_mem_nhds ?_)
      show ‖cis θ - cis θ‖ < _
      rw [sub_self, norm_zero]; positivity
    exact inter_mem (isOpen_ne.mem_nhds (show pt (cis θ) ≠ pole from OnePoint.coe_ne_infty _)) h2
  have h1 := hT.eventually hU
  obtain ⟨a, ha, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h1
  refine ⟨a, ha, fun v hv h0 => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hv
  have hr := before_in (δ := δ) j hB ⟨h0, hv.2⟩
  rw [← ho.2.2.2.1.1.2.2.1.image_eq] at hr
  have h5 : InverseOn (obs e δ x γ).diskChart disc ((pr x j).run v) ∈ disc ∧
      (obs e δ x γ).diskChart (InverseOn (obs e δ x γ).diskChart disc ((pr x j).run v)) = (pr x j).run v :=
    Classical.epsilon_spec (p := fun y => y ∈ disc ∧ (obs e δ x γ).diskChart y = (pr x j).run v) hr
  obtain ⟨⟨z, hz, ez⟩, h6⟩ := h5
  rw [← ez] at h6 h4
  exact ⟨z, mem_ball_zero_iff.1 hz, (show ‖z - cis θ‖ < _ from h4).le, h6⟩

/-- What is used about the moving path `M`: it meets the lines at the time `A` first, it goes on along them, and it is seen near the receiver. -/
structure Lands (o : OuterObservation) (s : Bool) (M : Curve) (A : ℝ) : Prop where
  ends : M.start ≠ M.finish
  after : ∀ v ∈ Icc A 1, M.run v ∈ o.paths.1.trace ∪ o.paths.2.trace
  before : ∀ v ∈ Ico 0 A, M.run v ∉ o.paths.1.trace ∪ o.paths.2.trace
  seen : ∃ θ ∈ o.receivers s, ∀ n, ∃ a < A, ∀ v ∈ Ioo a A, 0 ≤ v → Seen o θ n (M.run v)

theorem edge_closed {o : OuterObservation} {l : Lens} (hlk : ContinuousOn (look l) (closure half)) : IsClosed (edgeOf l o) := by
  have e1 : edgeOf l o = (closure half ∩ {pole}) ∪ {z ∈ closure half | look l z ∈ o.paths.1.trace ∪ o.paths.2.trace} := by
    ext z; simp only [edgeOf, mem_ofPred_eq, mem_union, mem_inter_iff, mem_singleton_iff]; tauto
  rw [e1]
  exact (isClosed_closure.inter isClosed_singleton).union (hlk.preimage_isClosed_of_isClosed isClosed_closure
    ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)))

section Line

variable {o : OuterObservation} {j : Bool} {M X : Curve} {l : Lens} {A s t : ℝ} {g : ℝ → ℝ}

/-- The first time on the edge. -/
theorem edge_time (L : Lands o j M A) (hlk : ContinuousOn (look l) (closure half)) (hXs : X.trace ⊆ closure half) (hXp : ∀ u ∈ Ico (0:ℝ) 1, X.run u ≠ pole)
    (h0 : 0 ≤ s) (h1 : t ≤ 1) (g1 : MonotoneOn g (Icc 0 1)) (g2 : MapsTo g (Icc 0 1) (Icc s t)) (g3 : ∀ v ∈ Icc s t, ∃ u ∈ Icc (0:ℝ) 1, g u = v)
    (g4 : ∀ u ∈ Icc (0:ℝ) 1, look l (X.run u) = M.run (g u)) (hAm : A ∈ Icc s t) :
    X.run (X.firstTime (edgeOf l o)) ∈ edgeOf l o ∧ A ≤ g (X.firstTime (edgeOf l o)) ∧ ∀ u ∈ Icc (0:ℝ) 1, u < X.firstTime (edgeOf l o) → g u < A := by
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hst : s ≤ t := hAm.1.trans hAm.2
  have g5 : g 1 = t := by
    obtain ⟨u, hu, e1⟩ := g3 t ⟨hst, le_rfl⟩
    exact le_antisymm (g2 h01).2 (e1 ▸ g1 hu h01 hu.2)
  have on : ∀ u ∈ Icc (0:ℝ) 1, A ≤ g u → X.run u ∈ edgeOf l o := fun u hu h => by
    refine ⟨hXs ⟨u, hu, rfl⟩, Or.inr ?_⟩
    rw [g4 u hu]
    exact L.after _ ⟨h, (g2 hu).2.trans h1⟩
  have off : ∀ u ∈ Ico (0:ℝ) 1, g u < A → X.run u ∉ edgeOf l o := fun u hu h he => by
    rcases he.2 with h2 | h2
    · exact hXp u hu h2
    · rw [g4 u (Ico_subset_Icc_self hu)] at h2
      exact L.before _ ⟨h0.trans (g2 (Ico_subset_Icc_self hu)).1, h⟩ h2
  have hTm : X.firstTime (edgeOf l o) ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have hit : X.run (X.firstTime (edgeOf l o)) ∈ edgeOf l o := by
    obtain ⟨u, hu, e1⟩ := g3 A hAm
    exact N4_6ClosedHit.first_hits (edge_closed hlk) (not_disjoint_iff.2 ⟨_, ⟨u, hu, rfl⟩, on u hu e1.ge⟩)
  refine ⟨hit, le_of_not_gt fun h => ?_, fun u hu h => lt_of_not_ge fun h2 => N78_MxpB.ThroughMap.not_before hu h (on u hu h2)⟩
  rcases hTm.2.eq_or_lt with h2 | h2
  · rw [h2, g5] at h; exact absurd hAm.2 (not_le.2 h)
  · exact off _ ⟨hTm.1, h2⟩ h hit

/-- **A piece of the moving path up to its arrival, with the clock of the lens.** -/
theorem arrives_piece (ho : o.good) (L : Lands o j M A) (h0 : 0 ≤ s) (g1 : MonotoneOn g (Icc 0 1)) (g2 : MapsTo g (Icc 0 1) (Icc s t))
    (g3 : ∀ v ∈ Icc s t, ∃ u ∈ Icc (0:ℝ) 1, g u = v) (g4 : ∀ u ∈ Icc (0:ℝ) 1, look l (X.run u) = M.run (g u)) (hAm : A ∈ Icc s t)
    {E : Set Sph} {T a : ℝ} (hTm : T ∈ Icc (0:ℝ) 1) (hit : X.run T ∈ E) (bef : ∀ u ∈ Icc (0:ℝ) 1, u < T → X.run u ∉ E) (gT : A ≤ g T)
    (hlt : ∀ u ∈ Icc (0:ℝ) 1, u < T → g u < A) (ha : a ∈ Icc (0:ℝ) 1) (haT : a < T) : Arrives o l j (X.part a T) := by
  have hin : ∀ v ∈ Icc (0:ℝ) 1, a + (T - a) * v ∈ Icc a T := fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hin' : ∀ v ∈ Icc (0:ℝ) 1, a + (T - a) * v ∈ Icc (0:ℝ) 1 := fun v hv => ⟨ha.1.trans (hin v hv).1, (hin v hv).2.trans hTm.2⟩
  obtain ⟨θ, hθ, hs⟩ := L.seen
  refine arrives_of ho hθ ((N1_2.continuousOn_run X).comp (by fun_prop) hin') (fun v hv he => ?_) fun n => ?_
  · refine bef _ (hin' v (Ico_subset_Icc_self hv)) (by nlinarith [hv.2]) ?_
    rw [he, mul_one, add_sub_cancel]; exact hit
  · obtain ⟨b, hb, h2⟩ := hs n
    have h3 : g a < A := hlt a ha haT
    obtain ⟨c, c1, c2⟩ := exists_between (max_lt hb h3)
    obtain ⟨u, hu, e1⟩ := g3 c ⟨(g2 ha).1.trans ((le_max_right b _).trans c1.le), c2.le.trans hAm.2⟩
    have hua : a < u := lt_of_not_ge fun h => absurd (g1 hu ha h) (not_le.2 (e1 ▸ (le_max_right b _).trans_lt c1))
    have huT : u < T := lt_of_not_ge fun h => absurd (gT.trans (g1 hTm hu h)) (not_le.2 (e1 ▸ c2))
    refine ⟨(u - a) / (T - a), (div_lt_one (by linarith)).2 (by linarith), fun v hv => ?_⟩
    have hv0 : 0 ≤ v := (div_nonneg (by linarith) (by linarith)).trans hv.1.le
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv0, hv.2.le⟩
    have h4 : u < a + (T - a) * v := by
      have := (div_lt_iff₀ (by linarith : (0:ℝ) < T - a)).1 hv.1
      linarith
    have h5 : a + (T - a) * v < T := by nlinarith [hv.2]
    rw [g4 _ (hin' v hv')]
    refine h2 _ ⟨?_, hlt _ (hin' v hv') h5⟩ (h0.trans (g2 (hin' v hv')).1)
    exact (le_max_left b _).trans_lt (c1.trans_le (e1 ▸ g1 hu (hin' v hv') h4.le))

/-- **The boundary line arrives.** -/
theorem arrives_line (ho : o.good) (L : Lands o j M A) (hlk : ContinuousOn (look l) (closure half)) (hXs : X.trace ⊆ closure half)
    (hXp : ∀ u ∈ Ico (0:ℝ) 1, X.run u ≠ pole) (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) (hX : X.map (look l) = M.part s t)
    {q : Sph} (hw : q ∈ look l '' X.trace) (hq : A = M.firstTime {q}) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hoff : Disjoint (X.part 0 a).trace (edgeOf l o)) :
    Arrives o l j ((X.part a 1).through (edgeOf l o)) := by
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_time L.ends (hlk.mono hXs) h0 hst h1 hX
  have hAm : A ∈ Icc s t := by
    obtain ⟨_, ⟨u, hu, rfl⟩, e1⟩ := hw
    rw [g4 u hu] at e1
    have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    constructor
    · by_contra h
      have h2 : X.run 0 ∈ (X.part 0 a).trace := by
        rw [N15_1.trace_part X le_rfl ha.1 ha.2]; exact ⟨0, ⟨le_rfl, ha.1⟩, rfl⟩
      refine disjoint_left.1 hoff h2 ⟨hXs ⟨0, h01, rfl⟩, Or.inr ?_⟩
      rw [g4 0 h01]; exact L.after _ ⟨(not_le.1 h).le.trans (g2 h01).1, (g2 h01).2.trans h1⟩
    · rw [hq]
      exact (N4_1.firstTime_le ⟨h0.trans (g2 hu).1, (g2 hu).2.trans h1⟩ (show M.run (g u) ∈ ({q} : Set Sph) from e1)).trans (g2 hu).2
  obtain ⟨hit, gT, hlt⟩ := edge_time L hlk hXs hXp h0 h1 g1 g2 g3 g4 hAm
  have hTm : X.firstTime (edgeOf l o) ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have haT : a < X.firstTime (edgeOf l o) := lt_of_not_ge fun h =>
    disjoint_left.1 hoff (by rw [N15_1.trace_part X le_rfl ha.1 ha.2]; exact ⟨_, ⟨hTm.1, h⟩, rfl⟩) hit
  rw [← through_tail X _ (edge_closed hlk) a ha.1 haT.le]
  exact arrives_piece ho L h0 g1 g2 g3 g4 hAm hTm hit (fun u hu h => N78_MxpB.ThroughMap.not_before hu h) gT hlt ha haT

end Line

/-- The moving path of a trial. -/
theorem lands_of {p : PairParameters} {j : Bool} (hB : Base e x γ) (hG : DecorGood p e δ x γ) : Lands (obs e δ x γ) j (pr x j) (arrive e x γ j) where
  ends := by
    have h : ∀ A : Curve, A ∈ properCurves → A.start ≠ A.finish := fun A hA => by rw [hA.1, hA.2.1]; exact OnePoint.coe_ne_infty _
    cases j; exacts [h _ hB.1, h _ hB.2.1]
  after v hv := lines_of j (tail_on j hB hv)
  before v hv := region_off (before_in j hB hv)
  seen := seen_path hB hG

end IGBlueprint.Lib.N78_Mza
