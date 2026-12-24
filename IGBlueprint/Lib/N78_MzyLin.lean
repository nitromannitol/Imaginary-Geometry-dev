import IGBlueprint.Lib.N78_MzyRun
import IGBlueprint.Lib.N78_MzyBas
import IGBlueprint.Lib.N78_MzeEdg

/-!
# Node 78.1, `TrialBackStep`: the second trial has the lines of the first

`Two`: a first trial with `Base`, a second path with the same held path, the same seed lines `L`, `Lh` with the same continuation `C`, and a boundary line `X₂` which comes to the lines of the
first trial for the first time in the receiver arc. Then this is the time at which `L` comes to `X₂` (`Two.time_eq`), and the auxiliary of the held path and both lines are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Myu
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_SlnFin (phys)
open IGBlueprint.Lib.N78_Mze (junk)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- The points of the two lines. -/
def Wl (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Set Sph := (line e x γ false).trace ∪ (line e x γ true).trace

theorem line_sub (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (i : Bool) : (line e x γ i).trace ⊆ Wl e x γ := by
  cases i
  · exact subset_union_left
  · exact subset_union_right

structure Two (e : Exp) (j : Bool) (l lh : Lens) (a b : Passage) (zm zh : ℂ) (T : Curve) (K : Set Sph) (L C Lh X₁ X₂ : Curve) (x y : DirectedPair) (γ γ' : Ray × Ray)
    (t₁ t₁' r₁ s₁ u₁ t₂ t₂' r₂ s₂ u₂ q : ℝ) : Prop where
  base : Base e x γ
  lifts : orderedLifts a b (pr x j, pr x (!j))
  inc : l.incident a (a.translate 1)
  inch : lh.incident a (a.translate 1)
  same : look lh = look l
  junk : junk.finish ∉ (pr x j).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole
  lnm : Ln zm L
  lnh : Ln zh Lh
  run₁ : Runs l T K L C X₁ (pr x (!j)) t₁ t₁' r₁ s₁ u₁
  aux₁m : aux e x γ (!j) = (L.through X₁.trace).map (atInfinity l.project)
  aux₁h : aux e x γ j = (Lh.through X₁.trace).map (atInfinity lh.project)
  held : pr y j = pr x j
  run₂ : Runs l T K L C X₂ (pr y (!j)) t₂ t₂' r₂ s₂ u₂
  aux₂m : aux e y γ' (!j) = (L.through X₂.trace).map (atInfinity l.project)
  aux₂h : aux e y γ' j = (Lh.through X₂.trace).map (atInfinity lh.project)
  qI : q ∈ I
  off : ∀ v ∈ Ico 0 q, look l (X₂.run v) ∉ Wl e x γ
  on : look l (X₂.run q) ∈ (line e x γ (!j)).run '' e.arc (!j)

/-- A path `M` with its auxiliary: the auxiliary is the seed line up to `X`, read by `look`. -/
theorem aux_look {e : Exp} {y : DirectedPair} {γ : Ray × Ray} {i : Bool} {l : Lens} {z : ℂ} {T : Curve} {K : Set Sph} {L C X M : Curve} {t t' r s u : ℝ} (hv : l.valid)
    (hl : ContinuousOn (look l) (closure half)) (hL : Ln z L) (R : Runs l T K L C X M t t' r s u)
    (ha : aux e y γ i = (L.through X.trace).map (atInfinity l.project)) :
    aux e y γ i = (L.part 0 (L.firstTime X.trace)).map (look l) ∧ (aux e y γ i).finish = M.run u := by
  obtain ⟨a1, a2⟩ := hL.head hv hl (first_mem L X.trace).1 R.first_lt
  have h : aux e y γ i = (L.part 0 (L.firstTime X.trace)).map (look l) := by rw [ha]; exact a1
  exact ⟨h, by rw [h, a2, R.meet, R.hit]⟩

namespace Two

variable {e : Exp} {j : Bool} {l lh : Lens} {a b : Passage} {zm zh : ℂ} {T : Curve} {K : Set Sph} {L C Lh X₁ X₂ : Curve} {x y : DirectedPair} {γ γ' : Ray × Ray}
  {t₁ t₁' r₁ s₁ u₁ t₂ t₂' r₂ s₂ u₂ q : ℝ} (W : Two e j l lh a b zm zh T K L C Lh X₁ X₂ x y γ γ' t₁ t₁' r₁ s₁ u₁ t₂ t₂' r₂ s₂ u₂ q)
include W

theorem cont : ContinuousOn (look l) (closure half) := N78_Mxy.look_cont W.lifts.1.1 W.inc

theorem arrive₁ : arrive e x γ (!j) = u₁ := by
  have h := (aux_look W.inc.1 W.cont W.lnm W.run₁ W.aux₁m).2
  have hu := W.run₁.uI
  refine (N78_Mxv.single W.base (!j) ⟨?_, hu.2⟩ h.symm).symm
  exact (N78_Mwd.firstTime_spec (M := pr x (!j)) (p := (aux e x γ (!j)).finish) ⟨u₁, hu, h.symm⟩).2.2 u₁ hu h.symm

theorem line₁ : line e x γ (!j) = ((L.join C).map (look l)).join T := by
  unfold line
  rw [W.arrive₁, (aux_look W.inc.1 W.cont W.lnm W.run₁ W.aux₁m).1, W.run₁.line]

theorem line₁_trace : (line e x γ (!j)).trace = look l '' (L.trace ∪ C.trace) ∪ T.trace := by
  rw [W.line₁]; exact W.run₁.line_trace W.cont W.lnm.shut

theorem on_lines {w : Sph} (hw : w ∈ L.trace ∪ C.trace) : look l w ∈ Wl e x γ :=
  line_sub e x γ (!j) (by rw [W.line₁_trace]; exact Or.inl ⟨w, hw, rfl⟩)

/-- The first contact is on the seed line. -/
theorem time_eq : q = t₂ := by
  have R := W.run₂
  have hq1 : X₂.run q ∈ closure half := R.shut ⟨q, W.qI, rfl⟩
  have hnF : look l (X₂.run q) ∉ (pr x j).trace := fun h => disjoint_left.1 (arc_held W.base) h W.on
  have hq2 : X₂.run q ∈ half := by_contra fun hn => hnF (N78_Mze.edge_held W.lifts W.inc hq1 hn)
  have hq3 := (N78_Mze.look_open W.lifts W.inc hq2).1
  have t2I : t₂ ∈ I := ⟨R.t0.le, R.tt.le.trans R.t1⟩
  have h1 : look l (X₂.run q) ∈ (line e x γ (!j)).trace := by
    obtain ⟨v, hv, ev⟩ := W.on
    have hB := W.base
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b15, -⟩ := h7 (!j)
    have := b15 (Ioo_subset_Icc_self hv)
    rw [← ev]; exact ⟨v, ⟨this.1.le, this.2.le⟩, rfl⟩
  rw [W.line₁_trace] at h1
  have h2 : X₂.run t₂ ∈ L.trace ∪ C.trace := Or.inl (by rw [← R.meet]; exact ⟨_, first_mem L X₂.trace, rfl⟩)
  have hle : q ≤ t₂ := le_of_not_gt fun h => W.off t₂ ⟨t2I.1, h⟩ (W.on_lines h2)
  refine le_antisymm hle ?_
  rcases h1 with ⟨w, hw, ew⟩ | h1
  · have hwe : X₂.run q = w := N78_Mze.look_inj W.lifts W.inc hq2 (R.shut_all W.lnm.shut hw) ew.symm
    rw [R.all_on] at hw
    rcases hw with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · exact absurd (show L.run v ∈ X₂.trace by rw [ev, ← hwe]; exact ⟨q, W.qI, rfl⟩) (before_off hv.1 hv.2)
    · have : v = q := R.simple ⟨t2I.1.trans hv.1, hv.2⟩ W.qI (ev.trans hwe.symm)
      rw [← this]; exact hv.1
  · rw [← W.run₁.tail, N47_3Fin.trace_part _ (W.run₁.uI.1.trans W.run₁.us) W.run₁.s1 le_rfl] at h1
    obtain ⟨v, hv, ev⟩ := h1
    exact absurd (by rw [ev]; exact hq3) (W.run₁.out v hv)

theorem off' : ∀ v ∈ Ico 0 t₂, look l (X₂.run v) ∉ Wl e x γ := W.time_eq ▸ W.off

/-- The held auxiliary, read by `look`. -/
theorem held_tr : (aux e x γ j).trace = look l '' Lh.trace :=
  N78_Mze.held_trace W.base W.lifts W.inc W.inch W.same (N78_Mze.aux_junk W.base W.junk) W.lnh W.aux₁h

/-- **The held auxiliary is the same.** -/
theorem held_aux : aux e y γ' j = aux e x γ j := by
  have hB := W.base
  obtain ⟨-, -, -, -, a5, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, b8, b9, -⟩ := h7 j
  have hd : Disjoint (aux e x γ j).trace (aux e x γ (!j)).trace := by cases j; exacts [a5, a5.symm]
  have key : Lh.firstTime X₂.trace = 1 := by
    have hτ := first_mem Lh X₂.trace
    by_contra hne
    have hlt := lt_of_le_of_ne hτ.2 hne
    have hw : Lh.run (Lh.firstTime X₂.trace) ∈ half := W.lnh.half hτ.1 hlt
    have hw2 : Lh.run (Lh.firstTime X₂.trace) ∈ X₂.trace := by
      have hcl : IsClosed {t : ℝ | t ∈ I ∧ Lh.run t ∈ X₂.trace} := isClosed_Icc.inter
        ((isCompact_Icc.image (N17_2Window.continuous_run X₂)).isClosed.preimage (N17_2Window.continuous_run Lh))
      have hne' : {t : ℝ | t ∈ I ∧ Lh.run t ∈ X₂.trace}.Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        apply hne
        show sInf (insert 1 {t : ℝ | t ∈ I ∧ Lh.run t ∈ X₂.trace}) = 1
        rw [h0]; simp
      have hbb : BddBelow {t : ℝ | t ∈ I ∧ Lh.run t ∈ X₂.trace} := ⟨0, fun t ht => ht.1.1⟩
      have h1 := hcl.csInf_mem hne' hbb
      have h2 : Lh.firstTime X₂.trace = sInf {t : ℝ | t ∈ I ∧ Lh.run t ∈ X₂.trace} := by
        show sInf (insert 1 {t : ℝ | t ∈ I ∧ Lh.run t ∈ X₂.trace}) = _
        rw [csInf_insert hbb hne']
        exact inf_eq_right.2 h1.1.2
      rw [h2]; exact h1.2
    set w := Lh.run (Lh.firstTime X₂.trace) with hwdef
    have h3 : look l w ∈ (aux e x γ j).trace := by rw [W.held_tr]; exact ⟨w, ⟨_, hτ, rfl⟩, rfl⟩
    have h4 : look l w ∉ (pr x j).trace := (N78_Mze.look_open W.lifts W.inc hw).2
    have h5 : look l w ∈ (line e x γ j).trace := by rw [(N78_Mxi.arr W.base j).2.2]; exact Or.inl h3
    obtain ⟨v, hv, ev⟩ := hw2
    have hvt : t₂ ≤ v := le_of_not_gt fun h => W.off' v ⟨hv.1, h⟩ (by rw [ev]; exact line_sub e x γ j h5)
    have h6 : w ∈ L.trace ∪ C.trace := by rw [W.run₂.all_on]; exact Or.inr ⟨v, ⟨hvt, hv.2⟩, ev⟩
    have h7 : look l w ∈ (line e x γ (!j)).trace := by rw [W.line₁_trace]; exact Or.inl ⟨w, h6, rfl⟩
    rw [(N78_Mxi.arr W.base (!j)).2.2] at h7
    rcases h7 with h7 | ⟨v', hv', ev'⟩
    · exact disjoint_left.1 hd h3 h7
    · refine disjoint_left.1 b9 ⟨h3, fun h0 => h4 (by rw [show look l w = _ from h0]; exact b8)⟩ ?_
      rw [N78_Mwd.pr_union x j]
      exact Or.inr ⟨v', ⟨(N78_Mxi.arr W.base (!j)).1.1.trans hv'.1, hv'.2⟩, ev'⟩
  have h1 := held_line W.base j W.lifts W.inch W.lnh W.aux₁h
  rw [W.aux₂h, h1]
  unfold Curve.through
  rw [key, N60_4Fin.part_all]

/-- **The arrival of the second path.** -/
theorem second : arrive e y γ' (!j) = u₂ ∧ (∀ v ∈ Ico 0 u₂, (pr y (!j)).run v ∉ Wl e x γ) ∧ (aux e y γ' (!j)).finish = (pr y (!j)).run u₂ ∧
    (pr y (!j)).run u₂ ∈ (line e x γ (!j)).run '' e.arc (!j) := by
  have R := W.run₂
  have hf := (aux_look W.inc.1 W.cont W.lnm R W.aux₂m).2
  have h1 : (pr y (!j)).run u₂ ∈ (line e x γ (!j)).run '' e.arc (!j) := by rw [R.hit, ← W.time_eq]; exact W.on
  have h2 : (pr y (!j)).run u₂ ∈ Wl e x γ := by
    rw [R.hit, ← R.meet]
    exact W.on_lines (Or.inl ⟨_, first_mem L X₂.trace, rfl⟩)
  have hpast : ∀ v ∈ Icc 0 r₂, (pr y (!j)).run v ∉ Wl e x γ := fun v hv h => by
    have h3 : (pr y (!j)).run v ∈ K := R.past ▸ ⟨v, hv, rfl⟩
    rw [← W.run₁.past] at h3
    obtain ⟨v', hv', ev'⟩ := h3
    rw [← ev'] at h
    have h4 : v' < arrive e x γ (!j) := by
      rw [W.arrive₁]
      refine (hv'.2.trans W.run₁.ru).lt_of_ne fun h0 => ?_
      have h5 : r₁ = u₁ := le_antisymm W.run₁.ru (h0 ▸ hv'.2)
      have hc := part_sub W.run₁.shut le_rfl W.run₁.t0.le (W.run₁.tt.le.trans W.run₁.t1)
      have h8 : ((pr x (!j)).part r₁ u₁).start = ((X₁.part 0 t₁).map (look l)).start := by rw [W.run₁.head]
      rw [N47_3Fin.run_part_zero, N7_4.start_map_of_continuousOn shut_compact hc W.cont, N47_3Fin.run_part_zero, h5, W.run₁.hit] at h8
      have h9 : X₁.run t₁ ∈ half := by rw [← W.run₁.meet]; exact W.lnm.half (first_mem L X₁.trace).1 W.run₁.first_lt
      have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
      have h10 := W.run₁.simple ⟨W.run₁.t0.le, W.run₁.tt.le.trans W.run₁.t1⟩ h0I
        (N78_Mze.look_inj W.lifts W.inc h9 (W.run₁.shut ⟨0, h0I, rfl⟩) h8)
      exact W.run₁.t0.ne' h10
    have hB := W.base
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, -⟩ := h7 (!j)
    exact (connectedComponentIn_subset _ _ (b12 ⟨v', ⟨hv'.1, h4⟩, rfl⟩)) h
  obtain ⟨g1, g2⟩ := arrive_at W.cont R.simple R.shut R.t0 (R.tt.le.trans R.t1) R.r0 R.ru (R.us.trans R.s1) R.start_ne R.head W.off' hpast h2
  refine ⟨?_, g2, hf, h1⟩
  unfold arrive
  rw [hf]; exact g1

/-- **The lines are the same.** -/
theorem lines (i : Bool) : line e y γ' i = line e x γ i := by
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · unfold line arrive
    rw [W.held_aux, W.held]
  · rw [W.line₁]
    unfold line
    rw [W.second.1, (aux_look W.inc.1 W.cont W.lnm W.run₂ W.aux₂m).1, W.run₂.line]

/-- **The moving path is in the region before its arrival.** -/
theorem inside : (pr y (!j)).run '' Ico 0 (arrive e y γ' (!j)) ⊆ connectedComponentIn ((Wl e x γ)ᶜ) (pt 0) := by
  rw [W.second.1]
  rcases W.run₂.uI.1.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  refine (isPreconnected_Ico.image _ (N17_2Window.continuous_run _).continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, h0⟩, W.run₂.proper.1⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact W.second.2.1 v hv

/-- **`Moved`** for the second pair. -/
theorem moved (h1 : y.1 ∈ properCurves) (h2 : y.2 ∈ properCurves) (h3 : orderedLifts (liftA y) (liftB y) y) : Moved e j x y γ γ' where
  base := W.base
  first := h1
  second := h2
  lifts := h3
  held := W.held
  same := W.held_aux
  line := W.lines
  hits := by rw [W.second.2.2.1]; exact ⟨u₂, W.run₂.uI, rfl⟩
  foot := by rw [W.second.2.2.1]; exact W.second.2.2.2
  start := by
    have hB := W.base
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    obtain ⟨-, -, -, -, b5, -⟩ := h7 (!j)
    have key : ∀ {M X : Curve} {γ₀ : Ray × Ray} {y₀ : DirectedPair} {t t' r s u : ℝ}, Runs l T K L C X M t t' r s u →
        aux e y₀ γ₀ (!j) = (L.through X.trace).map (atInfinity l.project) → (aux e y₀ γ₀ (!j)).start = look l (L.run 0) := fun {M X _ _ _ _ _ _ _} R ha => by
      rw [(aux_look W.inc.1 W.cont W.lnm R ha).1, N7_4.start_map_of_continuousOn shut_compact
        (part_sub W.lnm.shut le_rfl (first_mem L X.trace).1 (first_mem L X.trace).2) W.cont, N47_3Fin.run_part_zero]
    rw [key W.run₂ W.aux₂m, ← key W.run₁ W.aux₁m, b5]
  inside := W.inside

end Two
end IGBlueprint.Lib.N78_Mzy
