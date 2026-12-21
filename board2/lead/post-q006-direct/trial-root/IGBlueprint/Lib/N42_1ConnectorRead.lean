import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1ForwardGeometry
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N5_2Y

/-! An automatic real advance preserves unvisited original heights. Its
newly traversed open interval acquires the rear reading `-2 - v` and is
protected at every permitted later angle. -/

set_option autoImplicit false
noncomputable section

open Set InteractingSLE
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1ConnectorRead

/-- An unmarked point on either ordered side has its literal cumulative
boundary height. -/
theorem heights_side {w : Word} (hw : w.ordered) (k : ℝ) {s : Side} {x : ℝ}
    (hs : x ∈ s.ray) (hx : x ∉ w.marks) :
    w.heights k x = s.sign * lam k * (1+w.cum s |x|) := by
  rw [N14_1.heights_of_unmarked_cum hw k hx]
  cases s with
  | left =>
    have h : x < 0 := by simpa [Side.ray,Side.sign] using hs
    rw [if_pos h]
    simp [Side.sign]
  | right =>
    have h : 0 < x := by simpa [Side.ray,Side.sign] using hs
    rw [if_neg (not_lt.2 h.le)]
    simp [Side.sign]

/-- On an ordered ray, its labelled sites are exactly the physical marks
on that ray. -/
theorem mem_sites_of_mem_marks {w : Word} (hw : w.ordered) {s : Side} {x : ℝ}
    (hs : x ∈ s.ray) (hx : x ∈ w.marks) : x ∈ w.sites s := by
  unfold Word.marks forceJumpSet at hx
  rcases hx with hx|⟨i,rfl⟩|⟨j,rfl⟩
  · simp [hx,Side.ray] at hs
  · cases s with
    | left => exact ⟨w.ρL i,by change w.left.get i ∈ w.left; exact List.get_mem _ _⟩
    | right =>
      have h := hw.2.1 i
      simp only [Side.ray,Side.sign,mem_setOf_eq,one_mul] at hs
      exact (not_lt_of_ge h hs).elim
  · cases s with
    | left =>
      have h := hw.2.2.2 j
      simp only [Side.ray,Side.sign,mem_setOf_eq,neg_mul,one_mul] at hs
      linarith
    | right => exact ⟨w.ρR j,by change w.right.get j ∈ w.right; exact List.get_mem _ _⟩

/-- A strict subinterval of the first forward vertex has no physical mark. -/
theorem unmarked_before_vertex {w : Word} (hw : w.ordered) {s : Side} {x : ℝ}
    (hs : x ∈ s.ray) (h : ENNReal.ofReal |x| < sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray))) :
    x ∉ w.marks := by
  intro hm
  have hx : ENNReal.ofReal |x| ∈ Set.image (fun y : ℝ => ENNReal.ofReal |y|) (w.sites s ∩ s.ray) :=
    ⟨x,⟨mem_sites_of_mem_marks hw hs hm,hs⟩,rfl⟩
  exact (not_lt_of_ge (sInf_le hx)) h

/-- Translating the root reads the literal same boundary function away
from its translated vertices. -/
theorem atNewRoot_heights {k : ℝ} (hk : 0 < k) (w : Word) (x y : ℝ)
    (hx : x ≠ 0) (hm : x+y ∉ w.marks) : (w.atNewRoot k y).heights k x = w.heights k (x+y) := by
  let b := N7_1H.stepsOf k w
  have hb : b.valid := N7_1H.stepsOf_valid k w
  have he : w.atNewRoot k y = b.word k y 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf
    rw [N42_1Connector.breaks_eq_marksF]
  have hn : x+y ∉ b.changes := by
    change x+y ∉ (N7_1H.marksF w : Set ℝ)
    rwa [N7_1H.coe_marksF]
  rw [he,N42_1WordField.word_heights,
    Exist.forceBoundaryData_flowLine_seed hk hb y 0 hx hn,zero_mul,add_zero]
  rfl

/-- Traversing an initial interval with forward reading `v` gives exactly
`-2-v` on its rear side. The endpoint may be the next marked vertex. -/
theorem rear_cum_of_advance {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (s : Side) {d x : ℝ} (hd : 0 < d) (hx : x ∈ s.opp.ray) (hxd : |x| < d)
    (hvertex : ENNReal.ofReal d ≤ sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)))
    (hmark : x ∉ (w.atNewRoot k (s.sign*d)).marks) :
    (w.atNewRoot k (s.sign*d)).cum s.opp |x| = -2-w.cum s 0 := by
  let y := s.sign*d
  let v := w.atNewRoot k y
  have hxy : x+y ∈ s.ray := by
    cases s <;> simp only [Side.opp,Side.ray,Side.sign,mem_setOf_eq,neg_mul,one_mul] at hx ⊢ <;>
      dsimp [y,Side.sign] <;> linarith [le_abs_self x,neg_abs_le x]
  have hdist : |x+y| < d := by
    cases s with
    | left =>
      have hx0 : 0 < x := by simpa [Side.opp,Side.ray,Side.sign] using hx
      have hneg : x+y < 0 := by simpa [Side.ray,Side.sign] using hxy
      rw [abs_of_neg hneg]
      dsimp [y,Side.sign]
      linarith
    | right =>
      have hx0 : x < 0 := by simpa [Side.opp,Side.ray,Side.sign] using hx
      have hpos : 0 < x+y := by simpa [Side.ray,Side.sign] using hxy
      rw [abs_of_pos hpos]
      dsimp [y,Side.sign]
      linarith
  have hlt : ENNReal.ofReal |x+y| < sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) :=
    (ENNReal.ofReal_lt_ofReal_iff hd).2 hdist |>.trans_le hvertex
  have hOld := unmarked_before_vertex hw hxy hlt
  have hCum := N42_1ForwardGeometry.cum_constant_before_vertex hw s (abs_nonneg _) hlt
  have hNew : v.ordered := by
    unfold v Word.atNewRoot
    exact N5_2.word_ordered _ _ _ _
  have hx0 : x ≠ 0 := fun h => by simp [h,Side.ray] at hx
  have e := atNewRoot_heights hk w x y hx0 hOld
  rw [heights_side hNew k hx hmark,heights_side hw k hxy hOld,hCum] at e
  have hl : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have he : lam k * (v.cum s.opp |x|+w.cum s 0+2) = 0 := by
    cases s <;> simp only [Side.opp,Side.sign] at e ⊢
    · linear_combination e
    · linear_combination -e
  have hn := (mul_eq_zero.1 he).resolve_left hl
  change v.cum s.opp |x| = _
  linarith

end IGBlueprint.Lib.N42_1ConnectorRead

#print axioms IGBlueprint.Lib.N42_1ConnectorRead.heights_side
#print axioms IGBlueprint.Lib.N42_1ConnectorRead.mem_sites_of_mem_marks
#print axioms IGBlueprint.Lib.N42_1ConnectorRead.unmarked_before_vertex
#print axioms IGBlueprint.Lib.N42_1ConnectorRead.atNewRoot_heights
#print axioms IGBlueprint.Lib.N42_1ConnectorRead.rear_cum_of_advance
