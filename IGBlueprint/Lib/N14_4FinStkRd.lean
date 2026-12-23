import IGBlueprint.Lib.N14_4FinStkFib
import IGBlueprint.Lib.N14_1FinTopEx
import IGBlueprint.Lib.N40_1FinSeq

/-!
# Node 14.4, step 5: node 5.3 for two lines of the stack, read in the fibre of one of them

`fs k h i` is the field of the line `i`. `Reads s z m c`: under the conditional law of the field given that the line `z` is `c`, the line `m`
on the side `s` of `c` is a redraw in the pockets of `c`, and in each pocket it is the path of the field there.
`reads_right`, `reads_left`: this holds for almost every `c`. `line_facts`: the line `z` is good, and misses the walls it must miss.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

variable {k : ℝ} {w : Word} {n : ℕ}

/-- The field of the line `i`. -/
def fs (k : ℝ) (h : HField) (i : ℕ) : HField := shift h (-2 * (i : ℝ) * lam k)

theorem fs_meas (k : ℝ) (i : ℕ) : Measurable fun h => fs k h i := N14_1.measurable_shift_c _

theorem fs_shift (k : ℝ) (h : HField) (i j : ℕ) : fs k h j = shift (fs k h i) (-(2 * ((j : ℝ) - i) * lam k)) := by
  unfold fs; rw [N40_1Fin.shift_shift]; congr 1; ring

/-- The line `m` in the fibre of the line `z = c`, on the side `s`. -/
def Reads (k : ℝ) (w : Word) {n : ℕ} (s : Side) (z m : Fin n) (b : ℝ) (c : Curve) : Prop :=
  HolderLaw k (w.stack m) s b c ((fib k w n z c).map fun h => stk k w n h m) ∧
  ∀ p : Pocket, p.ofChord c → p.side = s → ∃ v, p.readsWord (w.stack m) v b ∧
    PathOf k v (fib k w n z c) (fun h => p.inPocket k (fs k h m)) (fun h => p.branch (stk k w n h m)) ∧
    Recovers (fib k w n z c) (fun h => p.inPocket k (fs k h m)) (fun h => p.branch (stk k w n h m))

theorem stack_legal (hw : w.legal) (i : Fin n) : (w.stack i).legal :=
  N14_1.legal_more' hw (by positivity) (by positivity)

theorem fib_reads (hk : 0 < k) (hw : w.ordered) {s : Side} {z m : Fin n} {b : ℝ}
    (h : Conditional (fld k w n) (fun h => stk k w n h z) (fun h => (stk k w n h m, fs k h m)) (ReadsSecond k s (w.stack m) b)) :
    ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), Reads k w s z m b c := by
  obtain ⟨K, hK, hR⟩ := h
  have hm : Measurable fun h => (stk k w n h m, fs k h m) := (stk_meas hk hw n m).prodMk (fs_meas k m)
  filter_upwards [fib_map (stk_meas hk hw n z) hm hK, hR] with c h1 h2
  change (fib k w n z c).map _ = K c at h1
  rw [← h1] at h2
  obtain ⟨a, b', -⟩ := h2
  rw [Measure.map_map measurable_fst hm] at a
  refine ⟨a, fun p hp hs => ?_⟩
  obtain ⟨v, r1, r2, r3, f, hf, r4⟩ := b' p hp hs
  refine ⟨v, r1, ⟨r2.1.comp_measurable hm, ?_⟩, r3.comp_measurable hm, f, hf, ae_of_ae_map hm.aemeasurable r4⟩
  rw [← r2.2, AEMeasurable.map_map_of_aemeasurable r2.1 hm.aemeasurable]; rfl

theorem reads_both (hk : ordinary k) (h4 : k < 4) (hw : w.legal) {i j : Fin n} (hij : i < j) :
    Conditional (fld k w n) (fun h => stk k w n h i) (fun h => (stk k w n h j, fs k h j))
        (ReadsSecond k .right (w.stack j) (2 * ((j : ℝ) - i) - 2)) ∧
      Conditional (fld k w n) (fun h => stk k w n h j) (fun h => (stk k w n h i, fs k h i))
        (ReadsSecond k .left (w.stack i) (2 * ((j : ℝ) - i) - 2)) := by
  have hl := N14_1.lam_pos' hk.1
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hd : 0 < 2 * ((j : ℝ) - i) * lam k := by
    have : 0 < (j : ℝ) - i := by linarith
    positivity
  have e : 2 * ((j : ℝ) - i) * lam k / lam k - 2 = 2 * ((j : ℝ) - i) - 2 := by field_simp
  have hdiff : DiffBy k (2 * ((j : ℝ) - i) * lam k) (w.stack i) (w.stack j) := fun x _ => by
    have h1 : ((n - 1 - i.val : ℕ) : ℝ) = n - 1 - i := by have := i.2; push_cast [show i.val ≤ n - 1 by omega, show 1 ≤ n by omega]; ring
    have h2 : ((n - 1 - j.val : ℕ) : ℝ) = n - 1 - j := by have := j.2; push_cast [show j.val ≤ n - 1 by omega, show 1 ≤ n by omega]; ring
    unfold Word.stack
    rw [N14_1.heights_more, N14_1.heights_more, h1, h2]
    split_ifs <;> ring
  have h := N5_3Fin.n5_3 (fld k w n) (isProb k w n) k _ hk hd (w.stack i) (w.stack j) (stack_legal hw i) (stack_legal hw j) hdiff
    (fun h => absurd h h4.ne) (fun h => fs k h i) (fun h => stk k w n h i) (fun h => stk k w n h j) (N14_4.pathOf_stack hk.1 hw.1 i)
    (by have := N14_4.pathOf_stack hk.1 hw.1 j
        simp only [← fs_shift k _ i j]; exact this)
  rw [e] at h
  simp only [← fs_shift k _ i j] at h
  exact h

theorem reads_right (hk : ordinary k) (h4 : k < 4) (hw : w.legal) {i j : Fin n} (hij : i < j) :
    ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h i), Reads k w .right i j (2 * ((j : ℝ) - i) - 2) c :=
  fib_reads hk.1 hw.1 (reads_both hk h4 hw hij).1

theorem reads_left (hk : ordinary k) (h4 : k < 4) (hw : w.legal) {i j : Fin n} (hij : i < j) :
    ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h j), Reads k w .left j i (2 * ((j : ℝ) - i) - 2) c :=
  fib_reads hk.1 hw.1 (reads_both hk h4 hw hij).2

/-- The law of one line. -/
theorem line_law (hk : 0 < k) (hw : w.ordered) (i : Fin n) : (fld k w n).map (fun h => stk k w n h i) = chordal k (w.stack i) := by
  have h : PathOf k (w.stack i) (fld k w n) (fun h => fs k h i) (fun h => stk k w n h i) := N14_4.pathOf_stack hk hw i
  have ho : (w.stack i).ordered := N14_1.ordered_more' hw _ _
  rw [← N15_6.paired_fst hk ho, ← h.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
  rfl

theorem line_facts (hk : ordinary k) (hw : w.legal) (i : Fin n) : ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h i),
    N4_5I.Good c ∧ (0 < i.val → Disjoint c.realTrace Side.left.ray) ∧ (i.val + 1 < n → Disjoint c.realTrace Side.right.ray) := by
  rw [line_law hk.1 hw.1]
  have hl := stack_legal hw i
  have a1 : ∀ᵐ c ∂chordal k (w.stack i), 0 < i.val → Disjoint c.realTrace Side.left.ray := by
    by_cases hi : 0 < i.val
    · refine (N14_1.ae_avoid_full hk hl .left fun r hr => ?_).mono fun c hc _ => hc
      have h1 : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
      have h2 := hw.2 .left r hr
      show 0 ≤ (w.more _ _).cum .left r
      rw [N14_1.cum_more' _ _ _ _ hr]
      show 0 ≤ 2 * (i.val : ℝ) + w.cum .left r
      linarith
    · exact ae_of_all _ fun c h => absurd h hi
  have a2 : ∀ᵐ c ∂chordal k (w.stack i), i.val + 1 < n → Disjoint c.realTrace Side.right.ray := by
    by_cases hi : i.val + 1 < n
    · refine (N14_1.ae_avoid_full hk hl .right fun r hr => ?_).mono fun c hc _ => hc
      have h1 : (1 : ℝ) ≤ (n - 1 - i.val : ℕ) := by exact_mod_cast (show 1 ≤ n - 1 - i.val by omega)
      have h2 := hw.2 .right r hr
      show 0 ≤ (w.more _ _).cum .right r
      rw [N14_1.cum_more' _ _ _ _ hr]
      show 0 ≤ 2 * ((n - 1 - i.val : ℕ) : ℝ) + w.cum .right r
      linarith
    · exact ae_of_all _ fun c h => absurd h hi
  filter_upwards [N4_5I.C3a k _ hk (N5_2.ready_of_legal hl) hl, a1, a2] with c h1 h2 h3
  exact ⟨h1, h2, h3⟩

end IGBlueprint.Lib.N14_4FinStk
