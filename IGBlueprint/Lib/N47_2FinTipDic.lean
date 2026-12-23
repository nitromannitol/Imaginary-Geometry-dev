import IGBlueprint.Lib.N47_2FinTipCne
import IGBlueprint.Lib.N47_2FinSli

/-!
# Node 47.2, the tips of the light cone as tips of candidates

`cand e x l`: the candidate with the root `x` and the plan of the constant times `l`. `outward_run`: while every cut of the
switching program is at an interior tip, the outward program takes the same steps. `connector_rts`: the roots of the
first paper are connectors. `cand_valid`: these candidates are valid.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N40_1Fin (cut tip Al cs tm step_cut)
open IGBlueprint.Lib.N42_3Fin (Tips ratT)
open IGBlueprint.Lib.N42_1Fin (step_flow flow_fin ftime atStage_succ)

variable {k : ℝ} {b : Steps} {x : ℝ} {u : BoundaryPlan} {f : HField}

/-- A turn that flows for a constant time. -/
def ft (i : ℝ × ℝ≥0) : BoundaryTurn := ⟨i.1, .right, fun _ _ => (i.2 : ℝ≥0∞), fun _ _ => ⊤⟩

/-- The plan of a program of constant times. -/
def pl (l : List (ℝ × ℝ≥0)) : BoundaryPlan := l.map ft

theorem pl_strict {l : List (ℝ × ℝ≥0)} (hl : l ≠ []) (ha : ∀ i ∈ l, i.1 ∈ ordinaryAngles) : (pl l).strict := by
  have h1 : ∀ i ∈ pl l, i.θ ∈ ordinaryAngles := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact ha j hj
  refine ⟨⟨fun h => hl (List.map_eq_nil_iff.1 h), fun i hi => ?_, fun i hi j hj => ?_⟩, h1⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩
  · have h2 := h1 i hi
    have h3 := h1 j hj
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ### The steps -/

/-- The outward state `o` is the switching state `c`, read in the half-plane moved by `x`. -/
structure Rl (x : ℝ) (c : SwitchState) (o : Outward) : Prop where
  dn : o.state.done = false
  ch : c.chart = translate (x : ℂ) ∘ o.state.chart
  w : c.w = o.state.w
  h : c.h = o.state.h
  l : c.last = o.state.last

/-- The last event is a flow that was stopped before its natural end. -/
def Lst (o : Outward) : Prop := ∃ e, o.log.getLast? = some e ∧ 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false

theorem Rl.turn {c : SwitchState} {o : Outward} (h : Rl x c o) (θ : ℝ) : c.turn k θ = o.state.turn k θ := by
  unfold SwitchState.turn
  rw [h.w, h.l]

theorem Rl.strand {c : SwitchState} {o : Outward} (h : Rl x c o) (θ : ℝ) : c.strand k θ = o.state.strand k θ := by
  unfold SwitchState.strand
  rw [h.turn, h.h]

theorem Rl.step {c : SwitchState} {o : Outward} (h : Rl x c o) {i : ℝ × ℝ≥0}
    (ha : c.available k (i.1, fun _ _ => (i.2 : ℝ≥0∞))) (hi : u[o.index]? = some (ft i)) :
    ¬ o.ended u ∧ Rl x (cut c k (i.1, fun _ _ => (i.2 : ℝ≥0∞))) (o.step k u) ∧ (o.step k u).index = o.index + 1 ∧
      Lst (o.step k u) := by
  have hne : ¬ o.ended u := by
    unfold Outward.ended
    rw [h.dn]
    push Not
    exact ⟨by simp, (List.getElem?_eq_some_iff.1 hi).1⟩
  obtain ⟨a1, a2, a3, -⟩ := ha
  have a3 : (i.2 : ℝ≥0∞) < (c.strand k i.1).life := a3
  have a2 : 0 < (i.2 : ℝ≥0∞) := a2
  have hr : o.state.runs k (ft i).θ := ⟨h.dn, by rw [← h.turn]; exact a1.2⟩
  have hs : o.state.strand k (ft i).θ = c.strand k i.1 := (h.strand _).symm
  have ht : o.state.turn k (ft i).θ = c.turn k i.1 := (h.turn _).symm
  have e1 : ftime o k (ft i) = (i.2 : ℝ≥0∞) := by
    unfold ftime
    rw [hs]
    exact min_eq_left a3.le
  have e2 : tm c k (i.1, fun _ _ => (i.2 : ℝ≥0∞)) = i.2 := ENNReal.toNNReal_coe _
  have e3 : (ft i).test o.log (o.state.strand k (ft i).θ) = (i.2 : ℝ≥0∞) := rfl
  refine ⟨hne, ?_⟩
  rw [step_flow hne hi hr, flow_fin (by rw [e1]; exact ENNReal.coe_lt_top), e3, e1, hs, ht, ENNReal.toNNReal_coe]
  refine ⟨⟨rfl, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩
  · show c.chart ∘ (c.strand k i.1).zipChart (tm c k _) = _
    rw [e2, h.ch]; rfl
  · show (c.strand k i.1).reword (c.turn k i.1) (tm c k _) = _
    rw [e2]
  · show (c.strand k i.1).active k c.h (tm c k _) = _
    rw [e2, h.h]
  · exact ite_eq_left a3.le
  · exact ⟨_, List.getLast?_concat, a2, rfl, by simpa using a3⟩

/-- **The outward program takes the steps of the switching program.** -/
theorem outward_run (l : List (ℝ × ℝ≥0)) : ∀ (c : SwitchState) (o : Outward), Rl x c o →
    (∀ m (hm : m < l.length), u[o.index + m]? = some (ft l[m])) → Al k c (cs l) →
      Rl x (c.run k (cs l)) ((Outward.step k u)^[l.length] o) ∧ ((Outward.step k u)^[l.length] o).index = o.index + l.length ∧
        (∀ m < l.length, ¬ ((Outward.step k u)^[m] o).ended u) ∧ (l ≠ [] → Lst ((Outward.step k u)^[l.length] o)) := by
  induction l with
  | nil => exact fun c o h _ _ => ⟨h, rfl, fun m hm => absurd hm (Nat.not_lt_zero _), fun h => absurd rfl h⟩
  | cons i l ih =>
    intro c o h hu ha
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨h1, h2, h3, h4⟩ := h.step (u := u) ha1 (hu 0 (Nat.succ_pos _))
    obtain ⟨g1, g2, g3, g4⟩ := ih _ _ h2 (fun m hm => by
      rw [h3, add_assoc, add_comm 1 m]
      exact hu (m + 1) (Nat.succ_lt_succ hm)) ha2
    have e : c.run k (cs (i :: l)) = (cut c k (i.1, fun _ _ => (i.2 : ℝ≥0∞))).run k (cs l) := by
      rw [← step_cut ha1]; rfl
    refine ⟨by rw [e]; exact g1, ?_, fun m hm => ?_, fun _ => ?_⟩
    · show ((Outward.step k u)^[l.length] (o.step k u)).index = _
      rw [g2, h3, List.length_cons]; omega
    · cases m with
      | zero => exact h1
      | succ m => exact g3 m (Nat.lt_of_succ_lt_succ hm)
    · by_cases hl : l = []
      · subst hl; exact h4
      · exact g4 hl

/-- **A tip of the switching program is a tip of the outward program.** -/
theorem outward_tip {l : List (ℝ × ℝ≥0)} (hl : l ≠ []) (ha : Al k (st k b x f) (cs l)) :
    let o := Outward.result k (b.moved x) (pl l) (moveField hWin x 0 f)
    o.state.done = false ∧ Lst o ∧ tip ((st k b x f).run k (cs l)) = translate (x : ℂ) (o.state.chart (pt 0)) := by
  have h0 : Rl x (st k b x f) (Outward.initial k (b.moved x) (moveField hWin x 0 f)) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    funext z
    show translate (x : ℂ) z = translate (x : ℂ) (translate ((0 : ℝ) : ℂ) z)
    rw [N42_3Fin.translate_zero]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := outward_run (u := pl l) l _ _ h0 (fun m hm => by
    show (pl l)[0 + m]? = _
    unfold pl
    rw [zero_add, List.getElem?_map, List.getElem?_eq_getElem hm]; rfl) ha
  have e : Outward.count k (b.moved x) (pl l) (moveField hWin x 0 f) = l.length := by
    refine le_antisymm (Nat.sInf_le (Or.inr ?_)) (le_csInf ⟨l.length, Or.inr ?_⟩ fun n hn => not_lt.1 fun h => h3 n h hn)
    all_goals
      show (pl l).length ≤ ((Outward.step k (pl l))^[l.length] _).index
      rw [h2]
      unfold pl
      rw [List.length_map]
      exact Nat.le_add_left _ _
  have e' : Outward.result k (b.moved x) (pl l) (moveField hWin x 0 f) =
      (Outward.step k (pl l))^[l.length] (Outward.initial k (b.moved x) (moveField hWin x 0 f)) := by
    unfold Outward.result
    rw [e]; rfl
  intro o
  have ho : o = _ := e'
  rw [ho]
  exact ⟨h1.dn, h4 hl, congrFun h1.ch (pt 0)⟩

/-! ### The roots -/

theorem value_eq_right (hb : b.valid) {j t : ℝ} (hjt : j < t) (h : ∀ y ∈ Ioc j t, y ∉ b.changes) :
    PiecewiseConstantBoundaryData.rightLim b.value j = b.value t := by
  have h1 : ∀ y ∈ Ioc j t, b.value y = b.value t := fun y hy => by
    refine IsPreconnected.induction₂ isPreconnected_Ioc (fun y z => b.value y = b.value z) (fun y hy => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hy ⟨hjt, le_rfl⟩
    exact ((hb y (h y hy)).filter_mono nhdsWithin_le_nhds).mono fun z hz => hz.symm
  refine N5_2Fin.limR_eq ?_
  filter_upwards [Ioo_mem_nhdsGT hjt] with y hy using h1 y (Ioo_subset_Ioc_self hy)

theorem value_low (hb : b.valid) {c v : ℝ} (h0 : PiecewiseConstantBoundaryData.rightLim b.value 0 ≤ c)
    (hj : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet b.value b.changes, 0 < y → y ≤ v →
      PiecewiseConstantBoundaryData.rightLim b.value y ≤ c) :
    ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ v → t ∉ b.changes → (b.changes.filter fun y => 0 < y ∧ y < t).card = n → b.value t ≤ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht htv hn hc
    set S := b.changes.filter fun y => 0 < y ∧ y < t with hS
    by_cases hne : S.Nonempty
    · obtain ⟨hm, hmax⟩ := S.isGreatest_max' hne
      set j := S.max' hne
      obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hm
      have h1 := value_eq_right hb hj3 fun y hy hy' => by
        rcases hy.2.lt_or_eq with h2 | h2
        · exact absurd (hmax (Finset.mem_filter.2 ⟨hy', hj2.trans hy.1, h2⟩)) (not_le.2 hy.1)
        · exact hn (h2 ▸ hy')
      rw [← h1]
      by_cases hjs : j ∈ PiecewiseConstantBoundaryData.jumpSet b.value b.changes
      · exact hj j hjs hj2 (hj3.le.trans htv)
      · have h2 : PiecewiseConstantBoundaryData.leftLim b.value j = PiecewiseConstantBoundaryData.rightLim b.value j := by
          by_contra h
          exact hjs (Finset.mem_filter.2 ⟨hj1, h⟩)
        obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((N5_2Fin.eventually_limL hb j).and (Ioo_mem_nhdsLT hj2)).exists
        rw [← h2]
        show N5_2Fin.limL b.value j ≤ c
        rw [← hs2]
        refine ih _ ?_ s hs3.1 (hs3.2.le.trans (hj3.le.trans htv)) hs1 rfl
        rw [← hc]
        refine Finset.card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
        · obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_filter.2 ⟨g1, g2, g3.trans (hs3.2.trans hj3)⟩
        · exact absurd (Finset.mem_filter.1 (h hm)).2.2 (not_lt.2 hs3.2.le)
    · rw [← value_eq_right hb ht fun y hy hy' => ?_]
      · exact h0
      · rcases hy.2.lt_or_eq with h2 | h2
        · exact hne ⟨y, Finset.mem_filter.2 ⟨hy', hy.1, h2⟩⟩
        · exact hn (h2 ▸ hy')

/-- **The roots of the first paper are connectors.** -/
theorem connector_rts (hk : 0 < k) (hb : b.valid) (h : x ∈ rts k b) : b.connectorTo k x := by
  rcases h with rfl | h
  · exact Or.inl rfl
  unfold lowerArcRoots at h
  split_ifs at h with h0
  · obtain ⟨-, h1, h2⟩ := h
    refine Or.inr ⟨.right, show 0 < (1 : ℝ) * x by rwa [one_mul], fun t ht hn => ?_⟩
    have e : Side.sign .right * t = t := one_mul t
    rw [e] at hn ⊢
    have hl : 0 < lam k := N9_5Fin.lam_pos hk
    have h3 := value_low hb (c := π / 2 * chi k - lam k) (v := x) (by
        have h0 : PiecewiseConstantBoundaryData.rightLim b.value 0 - π / 2 * chi k ≤ -lam k := h0
        linarith) (fun y hy h3 h4 => by
        have h5 : PiecewiseConstantBoundaryData.rightLim b.value y - π / 2 * chi k ≤ -lam k := h2 y hy h3 h4
        linarith) _ t ht.1 (ht.2.le.trans (abs_of_pos h1).le) hn rfl
    show -1 + (1 : ℝ) * (b.value t + -(1 : ℝ) * π / 2 * chi k) / lam k ≤ -2
    have h4 : (1 : ℝ) * (b.value t + -(1 : ℝ) * π / 2 * chi k) / lam k ≤ -1 := by
      rw [div_le_iff₀ hl]; linarith
    linarith
  · exact absurd h (notMem_empty _)

/-! ### The candidates -/

/-- The candidate with the root `x` and the plan of the constant times `l`. -/
def cand (e : Sph) (x : ℝ) (l : List (ℝ × ℝ≥0)) : Candidate := ⟨e, x, pl l⟩

/-- The outward data at the target `e`. -/
def pf (K : ℝ) (w : Word) (e : Sph) : Steps := (cand e 0 []).profile K w

/-- The candidates of the target `e` with angles in `A`. -/
def cands (K : ℝ) (w : Word) (e : Sph) (A : Set ℝ) : Set Candidate :=
  {d | ∃ x ∈ rts (dual K) (pf K w e), ∃ l : List (ℝ × ℝ≥0), l ≠ [] ∧ (∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT) ∧ d = cand e x l}

theorem cands_countable {K : ℝ} {w : Word} {e : Sph} {A : Set ℝ} (hA : A.Countable) : (cands K w e A).Countable := by
  refine ((countable_rts (k := dual K) (b := pf K w e)).prod
    (N42_3Fin.countable_lists hA N42_3Fin.ratT_countable) |>.image fun p => cand e p.1 p.2).mono ?_
  rintro d ⟨x, hx, l, -, hl, rfl⟩
  exact ⟨(x, l), ⟨hx, hl⟩, rfl⟩

theorem cands_valid {K : ℝ} (hK : 4 < K) {w : Word} {e : Sph} (he : e ∈ frontier half) (h0 : e ≠ pt 0) {A : Set ℝ}
    (hA : A ⊆ ordinaryAngles) {d : Candidate} (hd : d ∈ cands K w e A) : d.e = e ∧ d.valid K w := by
  obtain ⟨x, hx, l, h1, h2, rfl⟩ := hd
  exact ⟨rfl, he, h0, pl_strict h1 fun i hi => hA (h2 i hi).1,
    connector_rts (N47_2Fin.dual_flowing hK).1 (N47_2Fin.profile_valid _ K w) hx⟩

end IGBlueprint.Lib.N47_2FinTip
