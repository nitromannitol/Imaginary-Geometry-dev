import IGBlueprint.Lib.N53_2FinDefs
import IGBlueprint.Lib.N53_2FinSid
import IGBlueprint.Lib.N53_2FinImp

/-!
# Node 53.2: the feet of a cut

`Cell.flank_at`, `Cell.foot_at`: the flanks and the feet on every sheet, in the logarithmic plane. `Cell.feet`: the clause `feet`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc pk unpack_pk)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk dk_vertex arc_deck)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig sig_lt)

variable {c : ThinCut} {U : Window} {T : Set ℂ} {l h : ℝ}

/-- The wall on the side `s`. -/
def wl (c : ThinCut) (s : Side) : Passage := s.select (wallLines c.p c.d).1 (wallLines c.p c.d).2

/-- The time of the foot on the side `s`. -/
def tm (l h : ℝ) (s : Side) : ℝ := s.select l h

theorem shore_eq (c : ThinCut) (j : ℤ) (s : Side) : c.shore j s = (wl c s).packedLine.map (packedDeck j) := rfl

namespace Cell

variable (C : Cell c U T l h)
include C

theorem line (s : Side) : ProperLine (wl c s).pos := by cases s; exacts [C.raw.hA, C.raw.hP]

theorem mem (s : Side) (u : ℝ) : (wl c s).pos u ∈ T ↔ tm l h s ≤ u := by cases s; exacts [C.raw.memA u, C.raw.memP u]

theorem fb (s : Side) : Fl c.l c.cut (c.newEdge s) = (wl c s).pos (tm l h s) := by cases s; exacts [C.flank.left, C.flank.right]

theorem flank_at (j : ℤ) {z : ℂ} (hz : 0 ≤ z.im) : c.flank j (pt z) = pt (pk (deck j (Fl c.l c.cut z))) := by
  show packedDeck j (c.C (c.cut.hydroChart (pt z))) = _
  rw [C.log z hz, pd_dk j (.inr (.inr ⟨_, rfl⟩)), dk_pk]

theorem flank_real (j : ℤ) (t : ℝ) : c.flank j (realPt t) = pt (pk (deck j (Fl c.l c.cut t))) := C.flank_at j (z := (t : ℂ)) (by simp)

theorem foot_at (j : ℤ) (s : Side) : c.foot j s = packedDeck j (pt (pk ((wl c s).pos (tm l h s)))) := by
  show packedDeck j (c.C (realPt (c.oldEdge s))) = _
  have h1 : c.cut.hydroChart (pt ((c.newEdge s : ℝ) : ℂ)) = realPt (c.oldEdge s) := by
    rw [C.cut.chart _ (by simp)]; exact congrArg pt (C.cut.edge s)
  rw [← h1, C.log _ (by simp), C.fb s]

theorem foot_flank (j : ℤ) (s : Side) : c.flank j (realPt (c.newEdge s)) = c.foot j s := by
  rw [C.flank_real, C.foot_at, pd_dk j (.inr (.inr ⟨_, rfl⟩)), dk_pk, C.fb s]

theorem side (j : ℤ) (s : Side) :
    c.foot j s = pt (lineArc (sh (wl c s) j).pos (Real.sigmoid (tm l h s))) ∧ c.foot j s ∈ (c.shore j s).openTrace ∧
    (c.shore j s).trace ∩ packedDeck j '' c.raw.trace = (c.tail j s).trace := by
  obtain ⟨h1, h2, h3⟩ := side_feet (C.line s) (C.mem s) C.trc C.one C.neg C.sub j
  unfold ThinCut.tail
  rw [C.foot_at j s]
  exact ⟨h1, h2, h3⟩

/-- **The feet.** -/
theorem feet : feet c := by
  refine ⟨C.cut.drv, fun s => ?_, fun j => ⟨?_, fun s => ⟨(C.side j s).2.1, C.foot_flank j s, (C.side j s).2.2⟩⟩⟩
  · have hp := C.cut.pos s
    have h1 : s.sign * (s.sign * c.cut.halfCut.extent s 1) = c.cut.halfCut.extent s 1 := ss s _
    have h2 : ∀ x : ℝ, 0 < s.sign * x → |x| = s.sign * x := fun x hx => by
      cases s
      · have hx' : 0 < (-1 : ℝ) * x := hx
        show |x| = (-1 : ℝ) * x
        rw [abs_of_neg (by linarith)]; ring
      · have hx' : 0 < (1 : ℝ) * x := hx
        show |x| = (1 : ℝ) * x
        rw [abs_of_pos (by linarith)]; ring
    have h3 : c.oldEdge s ∈ s.ray := by
      show 0 < s.sign * (s.sign * c.cut.halfCut.extent s 1); rw [h1]; exact hp
    refine ⟨h3, fun x hx => ?_⟩
    rw [h2 x hx, h2 _ h3, show s.sign * c.oldEdge s = _ from h1]
    exact C.cut.ray s x hx
  · show packedDeck j (c.C (c.cut.hydroChart (realPt (driver c)))) = _
    rw [C.cut.tip]

end Cell

end IGBlueprint.Lib.N53_2Fin
