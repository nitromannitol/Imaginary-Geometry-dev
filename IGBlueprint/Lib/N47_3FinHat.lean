import IGBlueprint.Lib.N47_3FinTrk
import IGBlueprint.Lib.N7_4FinZSB
import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N60_4FinWlk
import IGBlueprint.Lib.N37_4FinLawInhC
import IGBlueprint.Lib.N8_2FinNid

/-!
# Node 47.3, `ContStep`: one letter held for ever

`hold i`: the turn `i` without its tests. `hat v j i`: the first `j` letters of `v`, then `hold i`. `hat_eq`: the two runs are the same as long as the
letter `j` is not used up. `step_hold`: the last stage of the letter `j` is a beginning of the stage without tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)

local notation "𝕀" => unitInterval

variable {k : ℝ} {b : Steps} {v u : BoundaryPlan} {c x : Outward} {i : BoundaryTurn} {j m n : ℕ} {s : Side}

/-- The turn without its tests. -/
def hold (i : BoundaryTurn) : BoundaryTurn := ⟨i.θ, i.atTie, fun _ _ => ⊤, fun _ _ => ⊤⟩

/-- The first `j` letters, then the letter `i` for ever. -/
def hat (v : BoundaryPlan) (j : ℕ) (i : BoundaryTurn) : BoundaryPlan := v.take j ++ [hold i]

theorem hat_lt (h : m < j) (hj : j ≤ v.length) : (hat v j i)[m]? = v[m]? := by
  unfold hat
  rw [List.getElem?_append_left (by rw [List.length_take, min_eq_left hj]; exact h), List.getElem?_take, ite_eq_left h]

theorem hat_at (hj : j ≤ v.length) : (hat v j i)[j]? = some (hold i) := by
  unfold hat
  rw [List.getElem?_append_right (by rw [List.length_take, min_eq_left hj]), List.length_take, min_eq_left hj, Nat.sub_self]
  rfl

theorem hat_length (hj : j ≤ v.length) : (hat v j i).length = j + 1 := by
  unfold hat
  rw [List.length_append, List.length_take, min_eq_left hj]; rfl

theorem hat_mem {a : BoundaryTurn} (h : a ∈ hat v j i) : a ∈ v ∨ a = hold i := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.mem_of_mem_take h)
  · exact Or.inr (List.mem_singleton.1 h)

/-! ### The index -/

theorem index_flow : x.index ≤ (x.flow k i).index ∧ (x.flow k i).index ≤ x.index + 1 := by
  unfold Outward.flow Outward.push
  dsimp only
  split_ifs <;> constructor <;> omega

theorem index_walk : x.index ≤ (x.goAlong k i).index ∧ (x.goAlong k i).index ≤ x.index + 1 := by
  unfold Outward.goAlong Outward.push
  dsimp only
  split_ifs <;> constructor <;> omega

theorem index_step : x.index ≤ (x.step k v).index ∧ (x.step k v).index ≤ x.index + 1 := by
  by_cases he : x.ended v
  · rw [step_ended he]; constructor <;> omega
  obtain ⟨-, i, -, hidx⟩ := exists_turn he
  by_cases hr : x.state.runs k i.θ
  · rw [step_flow he hidx hr]; exact index_flow
  · rw [step_walk he hidx hr]; exact index_walk

theorem index_mono (hmn : m ≤ n) : (runOf k v c m).index ≤ (runOf k v c n).index := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [Run.succ_eq]; exact ih.trans index_step.1

/-! ### The runs are the same -/

theorem flow_hold (h : (x.flow k i).index = x.index) : x.flow k (hold i) = x.flow k i := by
  have h1 : ¬ i.test x.log (x.state.strand k i.θ) ≤ (x.state.strand k i.θ).life := fun h1 => by
    unfold Outward.flow Outward.push at h
    dsimp only at h
    rw [ite_eq_left h1] at h; omega
  have h2 : (x.state.strand k i.θ).life ≠ ⊤ := fun h2 => h1 (h2 ▸ le_top)
  have e2 : ftime x k (hold i) = (x.state.strand k i.θ).life := min_eq_right le_top
  have e3 : ftime x k i = (x.state.strand k i.θ).life := min_eq_right (not_le.1 h1).le
  rw [flow_fin (i := hold i) (by rw [e2]; exact lt_top_iff_ne_top.2 h2), flow_fin (i := i) (by rw [e3]; exact lt_top_iff_ne_top.2 h2), e2, e3]
  have e5 : ¬ (hold i).test x.log (x.state.strand k (hold i).θ) ≤ (x.state.strand k (hold i).θ).life := fun h => h2 (top_le_iff.1 h)
  rw [ite_eq_right e5, ite_eq_right h1, decide_eq_false e5, decide_eq_false h1,
    decide_eq_true (p := _ ≤ (hold i).test x.log (x.state.strand k (hold i).θ)) le_top,
    decide_eq_true (p := _ ≤ i.test x.log (x.state.strand k i.θ)) (not_le.1 h1).le]
  rfl

theorem walk_hold (h : (x.goAlong k i).index = x.index) : x.goAlong k (hold i) = x.goAlong k i := by
  set s := wside x k i with hs
  set L := Outward.lengthToVertex (x.state.turn k i.θ) s with hL
  have h1 : ¬ i.walk x.log s ≤ L := fun h1 => by
    unfold Outward.goAlong Outward.push at h
    dsimp only at h
    have h3 : i.walk x.log (Outward.forward (x.state.turn k i.θ) i.atTie) ≤
      Outward.lengthToVertex (x.state.turn k i.θ) (Outward.forward (x.state.turn k i.θ) i.atTie) := h1
    rw [ite_eq_left h3] at h; omega
  have h2 : L ≠ ⊤ := fun h2 => h1 (h2 ▸ le_top)
  have e1 : wside x k (hold i) = s := rfl
  have e2 : wtime x k (hold i) = L := min_eq_right le_top
  have e3 : wtime x k i = L := min_eq_right (not_le.1 h1).le
  have e4 : wend x k (hold i) = wend x k i := by unfold wend; rw [e1, e2, e3]
  rw [walk_fin (i := hold i) (by rw [e2]; exact lt_top_iff_ne_top.2 h2), walk_fin (i := i) (by rw [e3]; exact lt_top_iff_ne_top.2 h2), e4, e1, e2, e3]
  have e5 : ¬ (hold i).walk x.log s ≤ Outward.lengthToVertex (x.state.turn k (hold i).θ) s := fun h => h2 (top_le_iff.1 h)
  rw [ite_eq_right e5, ite_eq_right h1, decide_eq_false e5, decide_eq_false h1, decide_eq_true (p := _ ≤ (hold i).walk x.log s) le_top,
    decide_eq_true (p := _ ≤ i.walk x.log s) (not_le.1 h1).le]
  rfl

/-- **The runs are the same until the letter is used up.** -/
theorem hat_eq (hj : v[j]? = some i) : ∀ n, (runOf k v c n).index ≤ j → runOf k (hat v j i) c n = runOf k v c n := by
  have hjl : j < v.length := (List.getElem?_eq_some_iff.1 hj).1
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    rw [Run.succ_eq] at hn ⊢
    rw [Run.succ_eq]
    have h1 : (runOf k v c n).index ≤ j := index_step.1.trans hn
    rw [ih h1]
    set x := runOf k v c n
    by_cases hd : x.state.done = true
    · rw [step_ended (Or.inl hd), step_ended (Or.inl hd)]
    have he : ¬ x.ended v := by rintro (h | h); exacts [hd h, by omega]
    have he' : ¬ x.ended (hat v j i) := by
      rintro (h | h)
      · exact hd h
      · rw [hat_length hjl.le] at h; omega
    obtain ⟨-, a, -, ha⟩ := exists_turn he
    rcases h1.lt_or_eq with h2 | h2
    · have ha' : (hat v j i)[x.index]? = some a := by rw [hat_lt h2 hjl.le]; exact ha
      by_cases hr : x.state.runs k a.θ
      · rw [step_flow he ha hr, step_flow he' ha' hr]
      · rw [step_walk he ha hr, step_walk he' ha' hr]
    · obtain rfl : i = a := by rw [h2, hj] at ha; exact Option.some_injective _ ha
      have ha' : (hat v j i)[x.index]? = some (hold i) := by rw [h2]; exact hat_at hjl.le
      by_cases hr : x.state.runs k i.θ
      · rw [step_flow he ha hr] at hn ⊢
        rw [step_flow he' ha' hr]
        exact flow_hold (le_antisymm (hn.trans h2.ge) index_flow.1)
      · rw [step_walk he ha hr] at hn ⊢
        rw [step_walk he' ha' hr]
        exact walk_hold (le_antisymm (hn.trans h2.ge) index_walk.1)

/-! ### The last stage of the letter -/

theorem line_fin (y : ℝ) : (linePiece 0 y).finish = realPt y := by
  rw [N8_2Fin.finish_line]; show pt (0 + _) = _; rw [zero_add]; rfl

theorem line_beg (y : ℝ) : (linePiece 0 y).start = pt 0 := by
  by_cases h : 0 = y
  · have h1 : linePiece 0 y = Curve.const (realPt 0) := by
      rw [← h]; unfold linePiece; simp only [sub_self, mul_zero, add_zero]; rfl
    rw [h1]; exact N42_1Fin.start_const _
  · exact (N59_1Fin.line_simple h).2

theorem line_pre {y : ℝ} (hy : 0 < s.sign * y) : (linePiece 0 y).Prefix (alongRay s) := by
  rw [← N7_4Fin.ray_rest hy]
  refine N10_9Fin.prefix_join ?_
  rw [N8_2Fin.finish_line, (N7_3Fin.map_facts (N8_1Fin.along_sub s) (N5_2.continuous_translate _).continuousOn).1, N14_1.alongRay_start]

theorem line_mono {y y' : ℝ} (hy' : 0 ≤ s.sign * y') (h : s.sign * y' ≤ s.sign * y) : (linePiece 0 y').Prefix (linePiece 0 y) := by
  rcases hy'.eq_or_lt with e | e
  · have h0 : y' = 0 := (mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne s)
    refine ⟨0, N43_4Fin.mem0, ?_⟩
    rw [N59_1Fin.const_part, h0]
    have h1 : linePiece 0 0 = Curve.const (realPt 0) := by
      unfold linePiece; simp only [sub_self, mul_zero, add_zero]; rfl
    rw [h1]
    congr 1
    exact line_beg y
  obtain ⟨t, ht, e1⟩ := line_pre e
  obtain ⟨t', ht', e2⟩ := line_pre (e.trans_le h)
  have h2 : (alongRay s).run t ∈ (alongRay s).run '' Icc 0 t' := by
    rw [← trace_part _ le_rfl ht'.1 ht'.2, e2, linePiece_trace (e.trans_le h).le, ← run_part_one, e1]
    exact ⟨y', ⟨hy', h⟩, (line_fin y').symm⟩
  obtain ⟨t₁, h3, h4⟩ := h2
  have h5 : t₁ = t := N7_3Fin.alongRay_simple s ⟨h3.1, h3.2.trans ht'.2⟩ ht h4
  rw [← e1, ← e2]
  refine N60_4Fin.cut_prefix ht.1 (h5 ▸ h3.2) (lt_of_le_of_ne ht'.1 fun h6 => ?_) ht'.2
  rw [← h6, N59_1Fin.const_part] at e2
  have h7 := congrArg Curve.finish e2
  rw [line_fin, N42_1Fin.finish_const, show (alongRay s).run 0 = pt 0 from N14_1.alongRay_start s] at h7
  have h8 : (0 : ℝ) = y := N7_3Fin.realPt_inj h7
  rw [← h8, mul_zero] at h
  exact absurd (e.trans_le h) (lt_irrefl _)

/-- **The last stage of the letter is a beginning of the stage without tests.** -/
theorem step_hold (hS : St k b v x) (hg : N42_1Fin.Launch k v x) (hj : v[j]? = some i) (hidx : x.index = j) (hd : x.state.done = false) :
    (x.step k v).state.past.Prefix (x.step k (hat v j i)).state.past := by
  have hjl : j < v.length := (List.getElem?_eq_some_iff.1 hj).1
  have hi : i ∈ v := List.mem_of_getElem? hj
  have he : ¬ x.ended v := by
    rintro (h | h)
    · rw [hd] at h; exact Bool.noConfusion h
    · omega
  have he' : ¬ x.ended (hat v j i) := by
    rintro (h | h)
    · rw [hd] at h; exact Bool.noConfusion h
    · rw [hat_length hjl.le] at h; omega
  have ha : v[x.index]? = some i := hidx ▸ hj
  have ha' : (hat v j i)[x.index]? = some (hold i) := by rw [hidx]; exact hat_at hjl.le
  obtain ⟨hfit, -⟩ := hS.live hd
  have key : ∀ X Y : Curve, Y.trace ⊆ closure half → Y.start = pt 0 → X.Prefix Y →
      (x.state.past.join (X.map x.state.chart)).Prefix (x.state.past.join (Y.map x.state.chart)) := fun X Y h1 h2 h3 =>
    N37_4Fin.join_prefix (by rw [(N7_3Fin.map_facts h1 hfit.geo.cont).1, h2, hfit.geo.tip]) (pre_map h3 (hfit.geo.cont.mono h1))
  by_cases hr : x.state.runs k i.θ
  · rw [step_flow he ha hr, step_flow he' ha' hr]
    have hG := hg _ ha hr
    have hs := hG.ok
    set X := x.state.strand k i.θ with hX
    have e1 : ftime x k (hold i) = X.life := min_eq_right le_top
    have e2 : ftime x k i ≤ X.life := min_le_right _ _
    have hgs : X ∈ N10_6Fin.GSt := ⟨hs.reg.gen, (Good.cont hG).1.1, hs.reg.zero⟩
    have hLp := N10_6Fin.Lpos hgs hs.pos
    rcases lt_or_eq_of_le (le_top : X.life ≤ ⊤) with hl | hl
    · rw [flow_fin (e2.trans_lt hl), flow_fin (i := hold i) (e1 ▸ hl)]
      show (x.state.past.join ((X.segment (ftime x k i).toNNReal).map x.state.chart)).Prefix (x.state.past.join ((X.segment _).map x.state.chart))
      rw [e1]
      refine key _ _ (seg_sub hs.reg (ENNReal.coe_toNNReal hl.ne).le) (seg_start hs.reg) ?_
      exact N4_6PrefixGeom.segment_prefix_mono hs.reg.gen hLp (ENNReal.toNNReal_mono hl.ne e2)
    · rw [flow_top (i := hold i) (e1.trans hl)]
      have h1 := N4_1.trace_path_subset hs.reg.gen
      have h2 := (hs.reg.path_facts hs.pos hl).1
      rcases lt_or_eq_of_le (le_top : ftime x k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        exact key _ _ h1 h2 (N4_6PrefixGeom.segment_prefix_path_alive hs.reg.gen hLp _)
      · rw [flow_top ht]
        exact N43_1Fin.prefix_refl _
  · rw [step_walk he ha hr, step_walk he' ha' hr]
    set s := wside x k i with hs
    have e0 : wside x k (hold i) = s := rfl
    have e1 : wtime x k (hold i) = Outward.lengthToVertex (x.state.turn k i.θ) s := min_eq_right le_top
    have e2 : wtime x k i ≤ wtime x k (hold i) := e1 ▸ min_le_right _ _
    have hw : 0 ≤ s.sign * wend x k i := wend_nonneg
    have hw' : 0 ≤ s.sign * wend x k (hold i) := wend_nonneg (c := x) (k := k) (i := hold i)
    rcases lt_or_eq_of_le (le_top : wtime x k (hold i) ≤ ⊤) with hl | hl
    · rw [walk_fin (e2.trans_lt hl), walk_fin (i := hold i) hl]
      refine key _ _ ?_ (line_beg _) (line_mono hw ?_)
      · rw [linePiece_trace hw']; rintro _ ⟨x, -, rfl⟩; exact N6_4Fin.realPt_mem x
      · unfold wend
        rw [e0, ← hs, ← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul, one_mul]
        exact ENNReal.toReal_mono hl.ne e2
    · rw [walk_top (i := hold i) hl]
      rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        refine key _ _ (N8_1Fin.along_sub _) (N14_1.alongRay_start _) ?_
        rcases hw.eq_or_lt with e | e
        · have h0 : wend x k i = 0 := (mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne s)
          have h1 : (0 : ℝ) < s.sign * s.sign := by rw [N7_3Fin.sign_sq]; exact one_pos
          exact StrongMarkov.prefix_trans (line_mono (s := s) (y := s.sign) (by rw [h0, mul_zero]) (by rw [h0, mul_zero]; exact h1.le)) (line_pre h1)
        · exact line_pre e
      · rw [walk_top ht]
        exact N43_1Fin.prefix_refl _

end IGBlueprint.Lib.N47_3Fin
