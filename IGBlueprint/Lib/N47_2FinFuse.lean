import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N47_2FinFus
import IGBlueprint.Lib.N33_1FinDetCirc

/-!
# Node 47.2: no full fusion for `K ≥ 8`

`circ_legal'`: the circular word of a branching word is legal. `fuseStep`: neither end of the order collapses, since
the total weight `K - 6` is at least `K / 2 - 2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1FinDet

section Legal

variable {w : Word} {K : ℝ} {u : ℂ}

/-- The bounds of a partial sum of a branching word. -/
theorem pSum_bounds' (hK : 4 < K) (hw : w.branching K) {s : Side} {P : ℝ → Prop}
    (h : ∀ p ∈ w.atSide s, ∀ q ∈ w.atSide s, |p.1| ≤ |q.1| → P q.1 → P p.1) :
    -2 < pSum (w.atSide s) P ∧ pSum (w.atSide s) P < K - 4 := by
  rcases pSum_lower h with h | ⟨r, hr, h⟩
  · rw [h]; exact ⟨by norm_num, by linarith⟩
  · rw [h]; exact ⟨hw.1.2 s r hr, hw.2 s r hr⟩

/-- **The circular word is legal.** -/
theorem circ_legal' (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) : (w.circular K u).legal := by
  refine ⟨circ_ordered hw.1.1 hu, fun x _ => ?_⟩
  have hm := loc_mono hu
  have h0 := loc_mem hu
  have ho := hw.1.1
  constructor
  · rw [circ_sum w K u fun y => y ≤ x]
    by_cases hx : 2 * π - loc u 0 ≤ x
    · rw [ite_eq_left hx, pSum_congr (Q := fun _ => True) fun p _ => iff_true_intro (by linarith [(h0 p.1).2]), pSum_true]
      have h1 := pSum_add_not (w.atSide .left) fun y => loc u y + 2 * π - loc u 0 ≤ x
      have h3 : ∀ a b : ℝ, b ≤ a → ¬loc u b + 2 * π - loc u 0 ≤ x → ¬loc u a + 2 * π - loc u 0 ≤ x :=
        fun a b hab h h' => h (by linarith [hm hab])
      have h2 := pSum_bounds' (P := fun y => ¬loc u y + 2 * π - loc u 0 ≤ x) hK hw
        (left_lower (P := fun y => ¬loc u y + 2 * π - loc u 0 ≤ x) ho h3)
      rw [pSum_true] at h1
      unfold Word.balance
      linarith [h2.2]
    · rw [ite_eq_right hx, pSum_none (l := w.atSide .left) fun p _ h => hx (by linarith [(h0 p.1).1]), add_zero, add_zero]
      have h3 : ∀ a b : ℝ, a ≤ b → loc u b - loc u 0 ≤ x → loc u a - loc u 0 ≤ x :=
        fun a b hab h => by linarith [hm hab]
      exact (pSum_bounds' (P := fun y => loc u y - loc u 0 ≤ x) hK hw
        (right_lower (P := fun y => loc u y - loc u 0 ≤ x) ho h3)).1
  · rw [circ_sum w K u fun y => x ≤ y]
    by_cases hx : x ≤ 2 * π - loc u 0
    · rw [ite_eq_left hx, pSum_congr (l := w.atSide .left) (Q := fun _ => True) fun p _ =>
        iff_true_intro (by linarith [(h0 p.1).1]), pSum_true]
      have h1 := pSum_add_not (w.atSide .right) fun y => x ≤ loc u y - loc u 0
      have h3 : ∀ a b : ℝ, a ≤ b → ¬x ≤ loc u b - loc u 0 → ¬x ≤ loc u a - loc u 0 :=
        fun a b hab h h' => h (by linarith [hm hab])
      have h2 := pSum_bounds' (P := fun y => ¬x ≤ loc u y - loc u 0) hK hw
        (right_lower (P := fun y => ¬x ≤ loc u y - loc u 0) ho h3)
      rw [pSum_true] at h1
      unfold Word.balance
      linarith [h2.2]
    · rw [ite_eq_right hx, pSum_none (l := w.atSide .right) fun p _ h => hx (by linarith [(h0 p.1).2]), zero_add, zero_add]
      have h3 : ∀ a b : ℝ, b ≤ a → x ≤ loc u b + 2 * π - loc u 0 → x ≤ loc u a + 2 * π - loc u 0 :=
        fun a b hab h => by linarith [hm hab]
      exact (pSum_bounds' (P := fun y => x ≤ loc u y + 2 * π - loc u 0) hK hw
        (left_lower (P := fun y => x ≤ loc u y + 2 * π - loc u 0) ho h3)).1

theorem circ_len : (w.circular K u).data.length = w.right.length + w.left.length + 3 := by
  simp [Word.circular]; ring

/-- The first and the last label of the circular word. -/
def lab0 (w : Word) (K : ℝ) (u : ℂ) : (w.circular K u).Idx := ⟨0, by rw [circ_len]; omega⟩

def labm (w : Word) (K : ℝ) (u : ℂ) : (w.circular K u).Idx := ⟨w.right.length + w.left.length + 2, by rw [circ_len]; omega⟩

theorem lab0_le (i : (w.circular K u).Idx) : lab0 w K u ≤ i := Nat.zero_le _

theorem le_labm (i : (w.circular K u).Idx) : i ≤ labm w K u := by
  have h := i.2
  have e := circ_len (w := w) (K := K) (u := u)
  show i.val ≤ w.right.length + w.left.length + 2
  omega

theorem gap_lab0 : (w.circular K u).gap (lab0 w K u) = 0 := by
  have h : (w.circular K u).data.get (lab0 w K u) = (2 * (u - (0 : ℝ)).arg, 0, 0) := by
    simp [Word.circular, lab0]
  unfold CircleWord.gap CircleWord.offset CircleWord.v CircleWord.turns
  rw [h]
  simp [Word.circular]

theorem gap_labm : (w.circular K u).gap (labm w K u) = 2 * π := by
  have h : (w.circular K u).data.get (labm w K u) = (2 * (u - (0 : ℝ)).arg + fullTurn, 0, 0) := by
    simp only [List.get_eq_getElem, labm, Word.circular]
    rw [List.getElem_append_right (by simp)]
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    rw [List.getElem_append_right (by simp)]
    simp
  unfold CircleWord.gap CircleWord.offset CircleWord.v CircleWord.turns
  rw [h]
  simp [Word.circular, fullTurn]

end Legal

open N35_2Fin

/-- **No full fusion.** -/
theorem fuseStep : FuseStep := by
  intro K w u hK hw hu
  set a := w.circular K u with ha
  obtain ⟨ε, hε, hcl⟩ := exists_cls (circ_legal' (by linarith) hw hu)
  have hq : (1 : ℝ) ≤ K := by linarith
  have hq0 : 0 < K := by linarith
  have htot : K / 2 - 2 ≤ a.total := by rw [ha, circ_total]; linarith
  have hsq := Real.sq_sqrt hq0.le
  have hy := y₀_pos a.ρ
  have hstart : ∀ (r r' : Radial) (s : ℝ≥0) (i : a.Idx), r'.atCut a 0 = r.atCut a s → r'.gap a i 0 = r.gap a i s :=
    fun r r' s i h => by
      have h1 := cut_gap (r := r') (t := 0) (sib_atCut (sib_refl a) r' 0) i
      have h2 := cut_gap (r := r) (t := s) (sib_atCut (sib_refl a) r s) i
      rw [← h1, ← h2]
      have key : ∀ (c d : CircleWord) (hc : Sib a c) (hd : Sib a d), c = d → c.gap (hc.lab i) = d.gap (hd.lab i) := by
        rintro c d hc hd rfl; rfl
      exact key _ _ _ _ h
  have hgood := ae_good (μ := 0) hq0 hε hcl
  -- the last gap stays positive
  have h1 : ∀ᵐ r ∂radial K 0 a, ∀ t, 0 < r.gap a (labm w K u) t := by
    refine ae_never (f := fun r => r.gap a (labm w K u)) hq0 hε hcl (obs_gap a _) (fun r hr => hr.gap_cont _) (fun _ _ _ => rfl)
      (fun r r' s h => hstart r r' s _ h) (fun r hr t => ?_) hy (fun b hb => ?_) ?_
    · obtain ⟨B, -, -, h, -⟩ := hr.run; exact (h.mem _ t).1
    · exact ae_start (X := fun i r => r.gap a i) (e := -Real.sqrt K) (m := labm w K u) (i₀ := lab0 w K u) (s := b.gap (hb.sib.lab (labm w K u))) hq hε hb htot (by rw [neg_sq]; exact hsq) rfl
        (fun i => obs_gap a i) (fun i r hW hV => ((hV _).add continuous_const).sub hW) (fun r hr => gap_start hr hb.sib _)
        fun r B h hc => sys_top h hc le_labm lab0_le
    · filter_upwards [hgood] with r hr
      show 0 < r.gap a _ 0
      rw [gap_start hr.2 hcl.sib]
      exact lt_of_lt_of_eq (by positivity : 0 < 2 * π) gap_labm.symm
  -- the first gap stays below a full turn
  have h2 : ∀ᵐ r ∂radial K 0 a, ∀ t, 0 < 2 * π - r.gap a (lab0 w K u) t := by
    refine ae_never (f := fun r t => 2 * π - r.gap a (lab0 w K u) t) hq0 hε hcl (fun v t hv => ?_)
      (fun r hr => continuous_const.sub (hr.gap_cont _)) (fun _ _ _ => rfl)
      (fun r r' s h => by show 2 * π - _ = 2 * π - _; rw [hstart r r' s _ h]) (fun r hr t => ?_) hy (fun b hb => ?_) ?_
    · obtain ⟨F, hF, e⟩ := obs_gap a (lab0 w K u) v t hv
      exact ⟨fun h => 2 * π - F h, measurable_const.sub hF, fun r => by simp only [← e]⟩
    · obtain ⟨B, -, -, h, -⟩ := hr.run; linarith [(h.mem (lab0 w K u) t).2]
    · exact ae_start (X := fun i r t => 2 * π - r.gap a i t) (e := Real.sqrt K) (m := lab0 w K u) (i₀ := labm w K u) (s := 2 * π - b.gap (hb.sib.lab (lab0 w K u))) hq hε hb htot hsq rfl
        (fun i u t hu => by
          obtain ⟨F, hF, e⟩ := obs_gap a i u t hu
          exact ⟨fun h => 2 * π - F h, measurable_const.sub hF, fun r => by simp only [← e]⟩)
        (fun i r hW hV => continuous_const.sub (((hV _).add continuous_const).sub hW))
        (fun r hr => by show 2 * π - _ = _; rw [gap_start hr hb.sib])
        fun r B h hc => sys_bot h hc le_labm lab0_le
    · filter_upwards [hgood] with r hr
      show 0 < 2 * π - r.gap a _ 0
      rw [gap_start hr.2 hcl.sib]
      have : a.gap (hcl.sib.lab (lab0 w K u)) = 0 := gap_lab0
      rw [this]; linarith [Real.pi_pos]
  filter_upwards [h1, h2] with r h1 h2 t
  rintro (h | h)
  · exact (h1 t).ne' (h _)
  · have := h (lab0 w K u)
    have h3 := h2 t
    rw [this] at h3
    unfold fullTurn at h3; linarith

end IGBlueprint.Lib.N47_2Fin
