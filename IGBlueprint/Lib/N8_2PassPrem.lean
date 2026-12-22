import IGBlueprint.Lib.N8_2Prem
import IGBlueprint.Lib.N7_3OnePass

/-!
# Node 8.2: the continuity of the pass laws behind 8.1, as an explicit statement

8.2 uses 8.1 in two forms: the word clause (`N8_2Prem.N81Words k`, which is `(n8_1 k hk).1`) and
the continuity of the law of one pass in its starting word. The second is an intermediate result of
the proof of 8.1 and is not part of the frozen statement. `PassCont k` states it with the merged
coded step `N7_3Geometry.stepCode` of node 7.3. It is a hypothesis of 8.2 until 8.1 is proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2PassPrem
open IGBlueprint IGBlueprint.Lib

/-- The arc traced after `N` coded steps of a pass on side `s` started at the word `w` with the
field `h`, in the coordinate of the start. -/
def codedArc (k : ℝ) (s : Side) (w : Word) (N : ℕ) (h : HField) : Curve :=
  ((N7_3Geometry.stepCode k s)^[N] ((N7_3Geometry.idCode, w, false, Curve.const (pt 0)), h)).1.2.2.2

/-- The position of the `i`-th mark on side `s` (S08's `position`). -/
def pos (w : Word) (s : Side) (i : ℕ) : ℝ := ((w.atSide s).getD i (0,0)).1

/-- Words of one pass that move without splitting: the same increments, the same marks at zero,
convergent positions, and marks that coincide away from zero in the limit coincide throughout.
Unlike S08's `Moving`, the words need not be ready, so inactive words are included. -/
def PassMoving (w : Word) (v : ℕ → Word) : Prop :=
  (∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd) ∧
  (∀ n s i, pos w s i = 0 ↔ pos (v n) s i = 0) ∧
  (∀ s i, Tendsto (fun n => pos (v n) s i) atTop (𝓝 (pos w s i))) ∧
  ∀ s i j, pos w s i ≠ 0 → pos w s i = pos w s j → ∀ n, pos (v n) s i = pos (v n) s j

/-- **Continuity of the pass law in the starting word** (proof of 8.1, step 3). `N` exceeds the
number of separated sites, so the pass is finished after `N` steps almost surely. -/
def PassCont (k : ℝ) : Prop :=
  ∀ (s : Side) (w : Word) (v : ℕ → Word), N7_3Base.PassWordOK k s w →
    (∀ n, N7_3Base.PassWordOK k s (v n)) → PassMoving w v →
    ∀ N, N7_3Base.sepSiteCount s w < N →
      WeakFor Curve.fd atTop (fun n => ((v n).field k).map (codedArc k s (v n) N))
        ((w.field k).map (codedArc k s w N))

theorem measurable_codedArc (k : ℝ) (s : Side) (w : Word) (N : ℕ) : Measurable (codedArc k s w N) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp
    (((N7_3Geometry.measurable_stepCode k s).iterate N).comp
      (measurable_const.prodMk measurable_id)))))

end IGBlueprint.Lib.N8_2PassPrem
