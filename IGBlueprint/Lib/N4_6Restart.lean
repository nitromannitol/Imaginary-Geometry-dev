import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_1Graph
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N37_3MC

/-! # Node 4.6, the restart clauses from the restart laws (IG.tex 1834-1867)

"Thus Lemma optionalmark restarts with weights `v` there and zero on the new flank. Apply Lemma
windowgraph to these starts or to a given opening with its prescribed pair."

* `matches_of_flat`: two ordered words with no marks in the outer flat except at the opening,
  and with the same cumulative weights at the opening, match on the nest (identity launches).
* `atOpening_transfer`: an opening graph of one word is an opening graph of every matching ready
  word (node 4.1: equivalence of the experiments and a common graph).
* `MarkovInt`, `MarkovBd`: the restart laws at interior cut times and at landing ends, stated
  through null sets. The restarted pair `(liftedFuture, active)` lies in every measurable set that
  is of full measure for all admissible restarted words.
* `restartInt_of`, `restartBd_of`, `clause_one_of_markov`: clause one of node 4.6 from node 4.1
  and the two restart laws. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.CurveBorel

/-! ### Matching identity launches -/

theorem mem_sites_left {w : Word} (i : Fin w.left.length) : w.xL i ∈ w.sites .left :=
  ⟨w.ρL i, List.get_mem _ _⟩

theorem mem_sites_right {w : Word} (i : Fin w.right.length) : w.xR i ∈ w.sites .right :=
  ⟨w.ρR i, List.get_mem _ _⟩

theorem mem_marks_iff {w : Word} (hw : w.ordered) {N : Nest} (hu : unobstructed N w) {x : ℝ}
    (hx : x ∈ N.outer.flat) : x ∈ w.marks ↔ x = 0 := by
  have _ := hw
  constructor
  · rintro (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h
    · exact hu .left _ (mem_sites_left i) hx
    · exact hu .right _ (mem_sites_right i) hx
  · rintro rfl
    exact Or.inl rfl

theorem sum_left_eq_cum {w : Word} (hw : w.ordered) {N : Nest} (hN : N.valid)
    (hu : unobstructed N w) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) (hx0 : x < 0) :
    ∑ i ∈ Finset.univ.filter (fun i => x < w.xL i), w.ρL i = w.cum .left 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : w.xL i ≤ 0 := hw.2.1 i
  by_cases h : x < w.xL i
  · have hin : w.xL i ∈ N.outer.flat := ⟨(hx.1.trans h).le, hle.trans hN.2.2.1.2.1.le⟩
    have h0 : w.xL i = 0 := hu .left _ (mem_sites_left i) hin
    have h0' : |((w.atSide .left).get i).1| ≤ 0 := by
      show |w.xL i| ≤ 0
      rw [h0, abs_zero]
    rw [if_pos h]
    exact (if_pos h0').symm
  · have hne : ¬ |((w.atSide .left).get i).1| ≤ 0 := by
      show ¬ |w.xL i| ≤ 0
      intro ha
      have : w.xL i = 0 := abs_nonpos_iff.1 ha
      exact h (this ▸ hx0)
    rw [if_neg h]
    exact (if_neg hne).symm

theorem sum_right_eq_cum {w : Word} (hw : w.ordered) {N : Nest} (hN : N.valid)
    (hu : unobstructed N w) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) (hx0 : 0 ≤ x) :
    ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i = w.cum .right 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hge : 0 ≤ w.xR i := hw.2.2.2 i
  by_cases h : w.xR i ≤ x
  · have hin : w.xR i ∈ N.outer.flat := ⟨hN.2.2.1.1.le.trans hge, h.trans hx.2.le⟩
    have h0 : w.xR i = 0 := hu .right _ (mem_sites_right i) hin
    have h0' : |((w.atSide .right).get i).1| ≤ 0 := by
      show |w.xR i| ≤ 0
      rw [h0, abs_zero]
    rw [if_pos h]
    exact (if_pos h0').symm
  · have hne : ¬ |((w.atSide .right).get i).1| ≤ 0 := by
      show ¬ |w.xR i| ≤ 0
      intro ha
      have : w.xR i = 0 := abs_nonpos_iff.1 ha
      exact h (this ▸ hx0)
    rw [if_neg h]
    exact (if_neg hne).symm

theorem heights_eq {w : Word} (hw : w.ordered) {N : Nest} (hN : N.valid) (hu : unobstructed N w)
    (q : ℝ) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) :
    w.heights q x = if x < 0 then -(Real.pi / Real.sqrt q) * (1 + w.cum .left 0)
      else (Real.pi / Real.sqrt q) * (1 + w.cum .right 0) := by
  show InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR x = _
  unfold InteractingSLE.forceBoundaryData
  split_ifs with h
  · rw [sum_left_eq_cum hw hN hu hx h]
  · rw [sum_right_eq_cum hw hN hu hx (not_lt.1 h)]

/-- **Two words with no marks in the outer flat away from the opening, and with the same weights
at the opening, match on the nest.** -/
theorem matches_of_flat {N : Nest} (hN : N.valid) (q : ℝ) {w₀ w' : Word} (h₀ : w₀.ordered)
    (h' : w'.ordered) (hu₀ : unobstructed N w₀) (hu' : unobstructed N w')
    (hc : ∀ s, w₀.cum s 0 = w'.cum s 0) : (idLaunch w₀).matchesOn N q (idLaunch w') := by
  intro x hx
  have hxf : x ∈ N.outer.flat := ⟨hx.1.le, hx.2.le⟩
  have hw : ∀ w : Word, (idLaunch w).wall x = x := fun w => rfl
  refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => ?_⟩
  · show (idLaunch w₀).wall x ∈ w₀.marks ↔ (idLaunch w').wall x ∈ w'.marks
    rw [hw, hw, mem_marks_iff h₀ hu₀ hxf, mem_marks_iff h' hu' hxf]
  · show w₀.heights q ((idLaunch w₀).wall x) = w'.heights q ((idLaunch w').wall x)
    rw [hw, hw, heights_eq h₀ hN hu₀ q hx, heights_eq h' hN hu' q hx, hc .left, hc .right]

/-! ### Transfer of opening graphs -/

/-- **An opening graph of one word is an opening graph of every matching ready word.** -/
theorem atOpening_transfer {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) {N : Nest} (hN : N.valid)
    {w₀ w' : Word} (h₀ : w₀.ready) (h' : w'.ready)
    (hm : (idLaunch w₀).matchesOn N k (idLaunch w')) {G : Fld N.middle.inside → Curve}
    (hG : atOpening N k w₀ G) : atOpening N k w' G := by
  obtain ⟨hE, G', hG'm, hA, hB⟩ := h41 N (idLaunch w₀) (idLaunch w') hN
    (idLaunch_valid hN h₀) (idLaunch_valid hN h') hm
  refine ⟨hG.1, ?_⟩
  set D : Set (Curve × Fld N.middle.inside) := {y | G y.2 = G' y.2} with hD
  have hDm : MeasurableSet D :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) (hG'm.comp measurable_snd)
  have hexp : ∀ w : Word, w.ready → AEMeasurable (fun x : Curve × HField =>
      ((idLaunch w).segment N x.1, (idLaunch w).localField N k x.2)) (paired k w) := fun w hw =>
    ((aemeasurable_segment_curve hk hN (idLaunch_valid hN hw)).comp_measurable
      measurable_fst).prodMk
      ((measurable_localField hN (idLaunch_valid hN hw) k).comp measurable_snd).aemeasurable
  -- `G = G'` along the first experiment
  have h1 : ∀ᵐ y ∂(idLaunch w₀).experiment N k, y ∈ D := by
    refine (ae_map_iff (hexp w₀ h₀) hDm).2 ?_
    filter_upwards [hG.2, hA.1, ae_paired_geom hk h₀.1] with x hx hx' hg
    show G ((idLaunch w₀).localField N k x.2) = G' ((idLaunch w₀).localField N k x.2)
    rw [hx', localField_id hN k w₀, hx, segment_id hN h₀ hg.1 hg.2]
  have h2 : ∀ᵐ y ∂(idLaunch w').experiment N k, y ∈ D := hE.2.ae_le h1
  have h2' := (ae_map_iff (hexp w' h') hDm).1 h2
  filter_upwards [h2', hB.1, ae_paired_geom hk h'.1] with x hx hx' hg
  have hx2 : G ((idLaunch w').localField N k x.2) = G' ((idLaunch w').localField N k x.2) := hx
  rw [← localField_id hN k w', hx2, hx', segment_id hN h' hg.1 hg.2]

/-! ### The two opening words -/

theorem unobstructed_bare (N : Nest) : unobstructed N .bare := by
  intro s x ⟨b, hb⟩
  cases s <;> simp [Word.atSide, Side.select, Word.bare] at hb

theorem cum_bare (s : Side) : Word.bare.cum s 0 = 0 := by
  cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem unobstructed_one (N : Nest) (s : Side) (v : ℝ) : unobstructed N (.one s 0 v) := by
  intro s' x ⟨b, hb⟩ _
  cases s <;> cases s' <;> simp_all [Word.atSide, Side.select, Word.one]

theorem cum_one_self (s : Side) (v : ℝ) : (Word.one s 0 v).cum s 0 = v := by
  cases s
  · show (∑ i : Fin 1, if |([((0 : ℝ), v)].get i).1| ≤ 0 then ([((0 : ℝ), v)].get i).2 else 0) = v
    simp
  · show (∑ i : Fin 1, if |([((0 : ℝ), v)].get i).1| ≤ 0 then ([((0 : ℝ), v)].get i).2 else 0) = v
    simp

theorem cum_one_opp (s : Side) (v : ℝ) : (Word.one s 0 v).cum s.opp 0 = 0 := by
  cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem cum_eq_of_sides {w w' : Word} {s : Side} (h1 : w.cum s 0 = w'.cum s 0)
    (h2 : w.cum s.opp 0 = w'.cum s.opp 0) : ∀ s', w.cum s' 0 = w'.cum s' 0 := by
  intro s'
  cases s <;> cases s' <;> first | exact h1 | exact h2

/-! ### The restart laws -/

/-- **The restart law at interior cut times** (IG.tex 1834-1845, 1858-1867). At an interior cut
time of a valid prefix stop, the lifted future and the active field lie in every measurable set
that has full measure for all ready words with no marks in the outer flat and zero weights at the
opening. -/
def MarkovInt (N : Nest) (k : ℝ) : Prop :=
  ∀ (w : Word) (S : PrefixStop), w.ready → S.Valid →
    ∀ E : Set (Curve × HField), MeasurableSet E →
      (∀ w' : Word, w'.ready → unobstructed N w' → (∀ s, w'.cum s 0 = 0) →
        ∀ᵐ x ∂paired k w', x ∈ E) →
      ∀ᵐ p ∂coupled k w, p.1.path ∈ S.hits → ∀ t : ℝ≥0,
        (t : ℝ≥0∞) < p.1.life → p.1.segment t = S.cut p.1.path → p.1.η t ∈ H →
        unobstructed N (p.1.reword w t) → (p.1.liftedFuture t, p.1.active k p.2 t) ∈ E

/-- **The restart law at landing ends** (IG.tex 1840-1857). At a landing end on the bank of
cumulative weight `v`, the reworded weights at the opening are `v` and `0`. The lifted future and
the active field lie in every measurable set that has full measure for all ready words with these
weights and no marks in the outer flat away from the opening. -/
def MarkovBd (N : Nest) (k v : ℝ) (s : Side) : Prop :=
  ∀ w : Word, w.ready →
    ∀ E : Set (Curve × HField), MeasurableSet E →
      (∀ w' : Word, w'.ready → unobstructed N w' → w'.cum s 0 = v → w'.cum s.opp 0 = 0 →
        ∀ᵐ x ∂paired k w', x ∈ E) →
      ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0,
        p.1.landingEnd w s v t → unobstructed N (p.1.reword w t) →
          (p.1.reword w t).cum s 0 = v ∧ (p.1.reword w t).cum s.opp 0 = 0 ∧
          (p.1.liftedFuture t, p.1.active k p.2 t) ∈ E

/-- The set where the opening graph reads the pair. -/
def readSet (N : Nest) (G : Fld N.middle.inside → Curve) : Set (Curve × HField) :=
  {x | G (restrictField N.middle.inside x.2) = x.1.through N.inner.edge.trace}

theorem measurableSet_readSet {N : Nest} (hN : N.valid) {G : Fld N.middle.inside → Curve}
    (hG : Measurable G) : MeasurableSet (readSet N G) := by
  have hE : IsClosed N.inner.edge.trace := by
    have h := isClosed_E hN (idLaunch_valid hN ready_bare)
    simpa [idLaunch] using h
  exact measurableSet_eq_fun
    (hG.comp ((N25_2.measurable_restrictField (inside_le_hWin hN.2.1)).comp measurable_snd))
    ((N37_3.measurable_through hE).comp measurable_fst)

theorem ae_readSet {k : ℝ} {N : Nest} {w : Word} {G : Fld N.middle.inside → Curve}
    (hG : atOpening N k w G) : ∀ᵐ x ∂paired k w, x ∈ readSet N G := hG.2

/-- **The interior restart clause** from node 4.1 and the restart law. -/
theorem restartInt_of {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) {N : Nest} (hN : N.valid)
    (hM : MarkovInt N k) {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    RestartInt N k G := by
  intro w S hw hS
  have h := hM w S hw hS (readSet N G) (measurableSet_readSet hN hG.1) fun w' h' hu' hc' =>
    ae_readSet (atOpening_transfer hk h41 hN ready_bare h'
      (matches_of_flat hN k ready_bare.1 h'.1 (unobstructed_bare N) hu'
        fun s => (cum_bare s).trans (hc' s).symm) hG)
  filter_upwards [h] with p hp hhit t ht hcut hH hu
  exact hp hhit t ht hcut hH hu

/-- **The boundary restart clause** from node 4.1 and the restart law. -/
theorem restartBd_of {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) {N : Nest} (hN : N.valid)
    {s : Side} {v : ℝ} (hv : -2 < v) (hM : MarkovBd N k v s) {G : Fld N.middle.inside → Curve}
    (hG : atOpening N k (.one s 0 v) G) : RestartBd N k v s G := by
  intro w hw
  have h := hM w hw (readSet N G) (measurableSet_readSet hN hG.1) fun w' h' hu' hc1 hc2 =>
    ae_readSet (atOpening_transfer hk h41 hN (ready_one s hv) h'
      (matches_of_flat hN k (ready_one s hv).1 h'.1 (unobstructed_one N s v) hu'
        (cum_eq_of_sides ((cum_one_self s v).trans hc1.symm)
          ((cum_one_opp s v).trans hc2.symm))) hG)
  filter_upwards [h] with p hp t hl hu
  exact hp t hl hu

/-- **Clause one of node 4.6** from node 4.1 and the two restart laws. -/
theorem clause_one_of_markov {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) (s : Side) {v : ℝ}
    (hv : -2 < v) (hMI : ∀ N : Nest, N.valid → MarkovInt N k)
    (hMB : ∀ N : Nest, N.valid → MarkovBd N k v s) :
    ∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s :=
  clause_one_of hk h41 s hv (fun N hN _ hG => restartInt_of hk h41 hN (hMI N hN) hG)
    (fun N hN _ hG => restartBd_of hk h41 hN hv (hMB N hN) hG)

end IGBlueprint.Lib.N4_6
