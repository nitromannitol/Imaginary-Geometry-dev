import IGBlueprint.Lib.N78_MugWrd
import IGBlueprint.Lib.N78_MhdWal
import IGBlueprint.Lib.N79_1RulLevHgt
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N7_4AmbientFresh

/-!
# Node 78.1, `HeldSideStep`: the heights of the words on the held path

`chamber_heights`: at a wall point on the held path the word of a chamber, also a terminal one, has no break and the height of the rule. `pocket_heights`: the
same for the word of a pocket.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N78_Mug (Tgt upTo tight_iff)
open IGBlueprint.Lib.N79_1Rul (nearest IsFirst railHeight word_rail word_ready lam_pos)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {w v : Word} {e : Side} {x : ℝ}

theorem marks_breaks (h : x ∈ w.marks) : x ∈ w.breaks := by
  rcases (N7_1H.mem_marks w x).1 h with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, List.mem_append_left _ hm, rfl⟩))
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, List.mem_append_right _ hm, rfl⟩))

theorem abs_ray (hx : x ∈ e.ray) : |x| = e.sign * x := by
  have h : 0 < e.sign * x := hx
  cases e <;> simp only [Side.sign] at h ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem upTo_append (s : Side) (l l' : Marks) (r : ℝ) : upTo s (l ++ l') r = upTo s l r + upTo s l' r := by
  simp [upTo]

/-- A mark of a tight list is a jump of the sum. -/
theorem jump {s : Side} {l : Marks} (h : l.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1)) {m : ℝ × ℝ} (hm : m ∈ l) :
    ∀ᶠ r in 𝓝[<] (s.sign * m.1), upTo s l (s.sign * m.1) = upTo s l r + m.2 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 h
  have h4 := (List.pairwise_cons.1 h2).1
  have h5 : ∀ b ∈ l₁, s.sign * b.1 < s.sign * m.1 := fun b hb => h3 b hb m (List.mem_cons_self ..)
  have h6 : ∀ᶠ r in 𝓝[<] (s.sign * m.1), ∀ b ∈ l₁.toFinset, s.sign * b.1 < r := by
    refine (Finset.eventually_all _).2 fun b hb => ?_
    exact (eventually_gt_nhds (h5 b (List.mem_toFinset.1 hb))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h6, self_mem_nhdsWithin] with r hr hlt
  have hlt : r < s.sign * m.1 := hlt
  rw [upTo_append, upTo_append, N78_Mug.upTo_cons, N78_Mug.upTo_cons, ite_eq_left le_rfl, ite_eq_right (not_le.2 hlt),
    N78_Mug.upTo_zero (l := l₂) (r := r) fun b hb => hlt.trans (h4 b hb)]
  have e1 : upTo s l₁ (s.sign * m.1) = upTo s l₁ r := by
    unfold upTo
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    rw [ite_eq_left (h5 b hb).le, ite_eq_left (hr b (List.mem_toFinset.2 hb)).le]
  have e2 : upTo s l₂ (s.sign * m.1) = 0 := by
    unfold upTo
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact ite_eq_right (not_le.2 (h4 b hb))
  rw [e1, e2]; ring

/-- A tight word has no break where its weights do not jump. -/
theorem tgt_free (h : Tgt w) (hx : x ∈ e.ray) (hc : ∀ᶠ r in 𝓝[<] |x|, w.cum e r = w.cum e |x|) : x ∉ w.breaks := fun hb => by
  have hx' : 0 < e.sign * x := hx
  have x0 : x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx'; exact lt_irrefl _ hx'
  have h1 := (Finset.mem_insert.1 hb).resolve_left x0
  obtain ⟨m, hm, e1⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
  have hm' : m ∈ w.atSide e := by
    rcases List.mem_append.1 hm with h2 | h2
    · cases e
      · exact h2
      · have := ((h .left).2 m h2).2; rw [e1] at this; simp only [Side.sign] at this hx'; linarith
    · cases e
      · have := ((h .right).2 m h2).2; rw [e1] at this; simp only [Side.sign] at this hx'; linarith
      · exact h2
  have h3 := jump (h e).1 hm'
  rw [e1, ← abs_ray hx] at h3
  have : (𝓝[<] |x|).NeBot := inferInstance
  obtain ⟨r, h4, h5⟩ := (h3.and hc).exists
  rw [N7_3Fin.cum_eq h.ordered, N7_3Fin.cum_eq h.ordered] at h5
  have h6 : upTo e (w.atSide e) r = upTo e (w.atSide e) |x| := h5
  have := ((h e).2 m hm').1
  exact this (by linarith)

/-- Off the breaks the weights are locally constant. -/
theorem cum_near (hw : w.ordered) (hx : x ∈ e.ray) (hb : x ∉ w.breaks) : ∀ᶠ r in 𝓝 |x|, w.cum e r = w.cum e |x| := by
  have hx' : 0 < e.sign * x := hx
  have h1 : ∀ q ∈ (w.atSide e).toFinset, ∀ᶠ r in 𝓝 |x|, (|q.1| ≤ r ↔ |q.1| ≤ |x|) := fun q hq => by
    have hq := List.mem_toFinset.1 hq
    have h2 := N7_3Fin.signs hw e q hq
    have hne : |q.1| ≠ |x| := fun e1 => by
      have h3 : q.1 = x := by
        rcases abs_eq_abs.1 e1 with h | h
        · exact h
        · rw [h] at h2; linarith
      refine hb (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨q, ?_, h3⟩)))
      cases e; exacts [List.mem_append_left _ hq, List.mem_append_right _ hq]
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [eventually_gt_nhds h] with r hr using ⟨fun _ => h.le, fun _ => hr.le⟩
    · filter_upwards [eventually_lt_nhds h] with r hr using ⟨fun h' => absurd h' (not_le.2 hr), fun h' => absurd h' (not_le.2 h)⟩
  filter_upwards [(Finset.eventually_all _).2 h1] with r hr
  rw [N7_4.cum_eq_list, N7_4.cum_eq_list]
  exact congrArg List.sum (List.map_congr_left fun q hq => if_congr (hr q (List.mem_toFinset.2 hq)) rfl rfl)

theorem adjacent_breaks (l r : ℝ) (hx : x ≠ 0) : x ∉ (Word.adjacent l r).breaks := by
  simp [Word.breaks, Word.adjacent, hx]

/-- The word of the rule has no break on the held path. -/
theorem word_free (h0 : IsFirst I second D → ∀ e, 0 ≤ nearest I A D e) (hx : x ∈ e.ray) (h : IsFirst I second D → nearest I A D e < |x|) :
    x ∉ (AnnularCut.word p second I A D).breaks := by
  have hx' : 0 < e.sign * x := hx
  have x0 : x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx'; exact lt_irrefl _ hx'
  unfold AnnularCut.word
  cases second
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs with h2
    · have h3 := h ⟨rfl, h2⟩
      have h4 := h0 ⟨rfl, h2⟩ e.opp
      rw [abs_ray hx] at h3
      unfold nearest at h3 h4
      simp only [Word.breaks, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, not_or]
      cases e <;> simp only [Side.sign, Side.opp] at h3 h4 hx'
      · exact ⟨x0, fun e1 => by rw [e1] at h3; exact lt_irrefl _ h3, fun e1 => by rw [e1] at hx'; linarith⟩
      · exact ⟨x0, fun e1 => by rw [e1] at hx'; linarith, fun e1 => by rw [e1] at h3; exact lt_irrefl _ h3⟩
    · exact adjacent_breaks _ _ x0
  · simp only [ite_true]
    exact adjacent_breaks _ _ x0

/-- **The heights of a chamber on the held path.** -/
theorem chamber_heights (hp : p.good) (hv : ChamberWord p I A second D v) (h0 : IsFirst I second D → ∀ e, 0 ≤ nearest I A D e) (hx : x ∈ e.ray)
    (h : IsFirst I second D → nearest I A D e < |x|) (hE : ∀ᶠ y in 𝓝 x, D.chart (realPt y) ∉ I.oneEdge) :
    v.ordered ∧ x ∉ v.breaks ∧ v.heights p.q x = railHeight p second e := by
  have o₀ : (AnnularCut.word p second I A D).ordered := (word_ready hp h0).1
  have b₀ := word_free (p := p) h0 hx h
  have r₀ := word_rail (A := A) hp h0 hx h
  rcases hv with ⟨-, rfl⟩ | ⟨-, ht, htt⟩
  · exact ⟨o₀, b₀, r₀⟩
  obtain ⟨hr, hc, -⟩ := ht
  have hT := tight_iff.1 ⟨hr.1, htt⟩
  have hne := cum_near o₀ hx b₀
  have ex : e.sign * |x| = x := by rw [abs_ray hx]; exact N78_Mug.sg_back e x
  have x0 : 0 < |x| := by rw [abs_ray hx]; exact hx
  have hc' : ∀ᶠ r in 𝓝 |x|, v.cum e r = (AnnularCut.word p second I A D).cum e r := by
    have h1 : Tendsto (fun r : ℝ => e.sign * r) (𝓝 |x|) (𝓝 x) := by
      have h2 : Continuous fun r : ℝ => e.sign * r := by fun_prop
      have h3 : Tendsto (fun r : ℝ => e.sign * r) (𝓝 |x|) (𝓝 (e.sign * |x|)) := h2.tendsto |x|
      rwa [ex] at h3
    filter_upwards [h1.eventually hE, eventually_gt_nhds x0] with r h2 h3 using hc e r h3.le h2
  have hb : x ∉ v.breaks := tgt_free hT hx (by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hc', hne] with r h1 h2
    rw [h1, h2, hc'.self_of_nhds])
  refine ⟨hr.1, hb, ?_⟩
  rw [← r₀, N42_1Fin.heights_cum hr.1 hx (fun h => hb (marks_breaks h)), N42_1Fin.heights_cum o₀ hx (fun h => b₀ (marks_breaks h)), hc'.self_of_nhds]

theorem adjacent_heights (q l r : ℝ) (hx : x ∈ e.ray) : (Word.adjacent l r).heights q x = e.select (-lam q * (1 + l)) (lam q * (1 + r)) := by
  rw [Word.adjacent, N79_1Rul.one_heights]
  cases e
  · have h1 : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
    simp [h1, Side.select]
  · have h1 : 0 < x := by have : 0 < Side.right.sign * x := hx; simp only [Side.sign] at this; linarith
    simp [h1.le, not_lt.2 h1.le, Side.select]

theorem adjacent_ordered (l r : ℝ) : (Word.adjacent l r).ordered :=
  (N78_Mug.ordered_iff _).2 fun s => by cases s <;> simp [Word.adjacent, Word.atSide, Side.select]

/-- **The heights of a pocket on the held path.** -/
theorem pocket_heights (q : ℝ) (right : Bool) (hx : x ∈ (if right then Side.left else Side.right).ray) :
    (pocketWord p right).ordered ∧ x ∉ (pocketWord p right).breaks ∧ (pocketWord p right).heights q x = if right then lam q else -lam q := by
  cases right
  · have hx : x ∈ Side.right.ray := hx
    have x0 : x ≠ 0 := fun h0 => by rw [h0] at hx; exact absurd hx (by show ¬ 0 < Side.right.sign * 0; simp)
    refine ⟨adjacent_ordered _ _, adjacent_breaks _ _ x0, ?_⟩
    show (Word.adjacent p.left (-2)).heights q x = -lam q
    rw [adjacent_heights q _ _ hx]; show lam q * (1 + -2) = _; ring
  · have hx : x ∈ Side.left.ray := hx
    have x0 : x ≠ 0 := fun h0 => by rw [h0] at hx; exact absurd hx (by show ¬ 0 < Side.left.sign * 0; simp)
    refine ⟨adjacent_ordered _ _, adjacent_breaks _ _ x0, ?_⟩
    show (Word.adjacent (-2) p.right).heights q x = lam q
    rw [adjacent_heights q _ _ hx]; show -lam q * (1 + -2) = _; ring

/-- The mean of a word off the breaks. -/
theorem mean_lim (q : ℝ) (h : x ∉ v.breaks) : Tendsto (v.mean q) (𝓝[H] (x : ℂ)) (𝓝 (v.heights q x)) :=
  (N7_1F.mean_spec q v).2.2 x fun h' => h (marks_breaks h')

end IGBlueprint.Lib.N78_Myf
