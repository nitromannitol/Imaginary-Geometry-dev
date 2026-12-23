import IGBlueprint.Lib.N43_3FinLaw

/-!
# Node 43.3: inputs with the same boundary

`Same a a'`: the two inputs have the same `K`, label and field, the same unsigned heights and the same cumulatives. Then the
second stage is the same (`Same.tail`). The complementary word of the complementary word is the old word up to the marks at the
opening (`same_compl`), so the launch of the exchanged input is the launch of the input itself (`launch_exchange`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {s : Side} {a a' : ArmInput}

/-! ### Words -/

theorem swap_swap (w : Word) : w.swap.swap = w := by
  unfold Word.swap
  simp [List.map_map, Function.comp_def]

theorem compl_side_swap (K : ℝ) (w : Word) (t : Side) :
    w.swap.complementSide K t = (w.complementSide K t.opp).map fun p => (-p.1, p.2) := by
  have e : w.swap.atSide t = (w.atSide t.opp).map fun p => (-p.1, p.2) := by cases t <;> rfl
  have e1 : w.swap.total t = w.total t.opp := by
    rw [N7_1H.total_eq, N7_1H.total_eq, e, List.map_map]; rfl
  unfold Word.complementSide
  rw [e1, e, List.map_cons, neg_zero, List.filter_map, ← List.map_reverse, List.map_map, List.map_map]
  congr 1
  refine congrArg₂ List.map ?_ ?_
  · funext p; simp [inv_neg]
  · congr 2; funext p; simp

theorem compl_swap (K : ℝ) (w : Word) : w.swap.complement K = (w.complement K).swap := by
  have h : ∀ t : Side, (w.swap.complement K).atSide t.opp = ((w.complement K).swap).atSide t.opp := fun t => by
    rw [atSide_compl, compl_side_swap]
    have e : ∀ (v : Word) (t : Side), v.swap.atSide t = (v.atSide t.opp).map fun p => (-p.1, p.2) := fun v t => by
      cases t <;> rfl
    rw [e, atSide_compl K w t.opp]
  have h1 : ∀ u v : Word, u.atSide .left = v.atSide .left → u.atSide .right = v.atSide .right → u = v := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h h'
    exact congrArg₂ Word.mk h h'
  exact h1 _ _ (h .right) (h .left)

/-- The marks of the twice complementary word: the marks at the opening are put together. -/
theorem atSide_compl2 (K : ℝ) (w : Word) (t : Side) : ((w.complement K).complement K).atSide t =
    (0, ((w.atSide t).map fun m => if m.1 = 0 then m.2 else 0).sum) :: (w.atSide t).filter fun m => m.1 ≠ 0 := by
  have h1 : t.opp.opp = t := by cases t <;> rfl
  have h2 := atSide_compl K (w.complement K) t.opp
  rw [h1] at h2
  rw [h2]
  unfold Word.complementSide
  have h3 := atSide_compl K w t
  rw [h3]
  have h4 : (w.complement K).total t.opp = crit K - ((w.atSide t).map fun m => if m.1 = 0 then m.2 else 0).sum := by
    rw [N7_1H.total_eq, h3]
    unfold Word.complementSide
    rw [List.map_cons, List.sum_cons, sum_tail' _ Prod.snd, N7_1H.total_eq, sub_add, sub_right_inj, sub_eq_iff_eq_add,
      ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    by_cases h0 : m.1 = 0 <;> simp [h0]
  rw [h4, sub_sub_cancel]
  congr 1
  unfold Word.complementSide
  rw [List.filter_cons, if_neg (by simp)]
  have h5 : ∀ l : Marks, (∀ m ∈ l, m.1 ≠ 0) →
      ((l.reverse.map fun m => (-(m.1)⁻¹, m.2)).filter fun m => m.1 ≠ 0) = l.reverse.map fun m => (-(m.1)⁻¹, m.2) := by
    intro l hl
    refine List.filter_eq_self.2 fun m hm => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have := hl p (List.mem_reverse.1 hp)
    simpa using this
  rw [h5 _ fun m hm => by simpa using (List.mem_filter.1 hm).2, ← List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id ((w.atSide t).filter fun m => m.1 ≠ 0)]
  refine List.map_congr_left fun m _ => ?_
  simp

/-- A sum which does not see the difference between the marks at the opening. -/
theorem sum_norm (l : Marks) (p : ℝ → Prop) [DecidablePred p] :
    (((0, (l.map fun m => if m.1 = 0 then m.2 else 0).sum) :: l.filter fun m => m.1 ≠ 0).map
      fun m => if p m.1 then m.2 else 0).sum = (l.map fun m => if p m.1 then m.2 else 0).sum := by
  rw [List.map_cons, List.sum_cons]
  induction l with
  | nil => simp
  | cons m l ih =>
    by_cases h : m.1 = 0
    · simp only [List.map_cons, List.sum_cons, h, if_true, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, if_false] at ih ⊢
      by_cases h0 : p 0
      · simp only [h0, if_true] at ih ⊢; linarith
      · simp only [h0, if_false] at ih ⊢; linarith
    · simp only [List.map_cons, List.sum_cons, h, if_false, List.filter_cons, ne_eq, not_false_eq_true, decide_true,
        if_true, zero_add] at ih ⊢
      linarith

/-- The same boundary. -/
def Alike (K : ℝ) (v w : Word) : Prop := v.unsigned K = w.unsigned K ∧ ∀ s r, v.cum s r = w.cum s r

theorem alike_compl (K : ℝ) (w : Word) : Alike K ((w.complement K).complement K) w := by
  set v := (w.complement K).complement K
  have hv : ∀ t, v.atSide t = (0, ((w.atSide t).map fun m => if m.1 = 0 then m.2 else 0).sum) ::
      (w.atSide t).filter fun m => m.1 ≠ 0 := atSide_compl2 K w
  have h1 : v.heights K = w.heights K := by
    funext x
    rw [N7_1H.heights_eq, N7_1H.heights_eq]
    have e1 : (v.left.map fun m => if x < m.1 then m.2 else 0).sum = (w.left.map fun m => if x < m.1 then m.2 else 0).sum := by
      rw [show v.left = _ from hv .left]; exact sum_norm _ fun y => x < y
    have e2 : (v.right.map fun m => if m.1 ≤ x then m.2 else 0).sum = (w.right.map fun m => if m.1 ≤ x then m.2 else 0).sum := by
      rw [show v.right = _ from hv .right]; exact sum_norm _ fun y => y ≤ x
    rw [e1, e2]
  have h2 : v.breaks = w.breaks := by
    ext x
    have key : ∀ u : Word, x ≠ 0 → (x ∈ u.breaks ↔ ∃ t, ∃ m ∈ u.atSide t, m.1 = x) := fun u h => by
      constructor
      · intro hx
        rcases Finset.mem_insert.1 hx with hx | hx
        · exact absurd hx h
        · obtain ⟨m, hm, e⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
          rcases List.mem_append.1 hm with h' | h'
          · exact ⟨.left, m, h', e⟩
          · exact ⟨.right, m, h', e⟩
      · rintro ⟨t, m, hm, rfl⟩; exact mem_breaks_of hm
    by_cases h : x = 0
    · subst h; exact iff_of_true (zero_mem_breaks _) (zero_mem_breaks _)
    · rw [key v h, key w h]
      refine exists_congr fun t => ?_
      rw [hv]
      constructor
      · rintro ⟨m, hm, e⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact absurd e.symm h
        · exact ⟨m, (List.mem_filter.1 hm).1, e⟩
      · rintro ⟨m, hm, e⟩
        exact ⟨m, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hm, by rw [e]; simpa using h⟩), e⟩
  refine ⟨?_, fun s r => ?_⟩
  · unfold Word.unsigned; rw [h1, h2]
  · rw [N6_3.cum_eq', N6_3.cum_eq', hv]
    exact sum_norm _ fun y => |y| ≤ r

/-! ### Inputs -/

structure Same (a a' : ArmInput) : Prop where
  K : a.K = a'.K
  z : a.z = a'.z
  h : a.h = a'.h
  word : Alike a.K a.w a'.w

namespace Same

variable (e : Same a a')
include e

theorem b : a.b = a'.b := e.word.1.trans (by rw [e.K]; rfl)

theorem initial (s : Side) : a.initial s = a'.initial s := by
  unfold ArmInput.initial ArmInput.incoming ArmInput.k
  rw [e.b, e.K, e.z, e.h]

theorem first : a.first = a'.first := e.initial _

theorem land (s : Side) : a.land s = a'.land s := by unfold ArmInput.land; rw [e.initial]

theorem x : a.x = a'.x := e.land _

theorem breaks : a.w.breaks = a'.w.breaks := congrArg Steps.changes e.b

theorem valid (l : ArmSlit) : l.valid a = l.valid a' := by unfold ArmSlit.valid; rw [e.first]

theorem slit : a.slit = a'.slit := by unfold ArmInput.slit; simp only [e.valid]

theorem cum (l : ArmSlit) : l.cum a = l.cum a' := by
  funext t; unfold ArmSlit.cum ArmInput.k; simp only [e.word.2, e.K]

theorem steps (l : ArmSlit) : l.steps a = l.steps a' := by
  unfold ArmSlit.steps ArmSlit.switches; simp only [e.cum, e.breaks, ArmInput.k, e.K]

theorem lword (l : ArmSlit) : l.word a = l.word a' := by unfold ArmSlit.word ArmInput.k; rw [e.steps, e.K]

theorem stage (l : ArmSlit) : l.stage a = l.stage a' := by
  unfold ArmSlit.stage; rw [e.lword]; unfold ArmSlit.actual ArmInput.k; rw [e.K, e.h]

theorem hit (l : ArmSlit) : l.hit a = l.hit a' := by
  unfold ArmSlit.hit ArmSlit.matchTimes; rw [e.stage]

theorem tail (l : ArmSlit) : l.tail a = l.tail a' := by
  unfold ArmSlit.tail ArmSlit.second; rw [e.stage, e.hit]

end Same

/-- Two exchanges give the input back. -/
theorem same_reversed (a : ArmInput) : Same a.reversed.reversed a := by
  refine ⟨rfl, ?_, exch_exch _ _, alike_compl _ _⟩
  show -(-a.z⁻¹)⁻¹ = a.z
  rw [inv_neg, neg_neg, inv_inv]

theorem mirrored_mirrored (a : ArmInput) : mirrored flip (mirrored flip a) = a := by
  unfold mirrored
  rw [swap_swap, flip_flip]
  simp

/-- **The mirror and the exchange of an input commute.** -/
theorem mirrored_reversed (a : ArmInput) : mirrored flip a.reversed = (mirrored flip a).reversed := by
  unfold mirrored ArmInput.reversed ArmInput.k
  simp only [compl_swap, flip_exch]
  congr 1
  rw [star_neg, star_inv₀, inv_neg]

end IGBlueprint.Lib.N43_3Fin
