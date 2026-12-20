import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N6_3Match

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N15_4

open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- The test seed has precisely the two adjacent cumulative weights obtained
from its constant base height, even when the ambient word has remote jumps. -/
theorem local_seed_cumulatives {k x b a d : ℝ} (hk : 0 < k) {D : Steps} (hD : D.valid)
    (hx : x ∈ Ioo a d) (hh : ∀ y ∈ Ioo a d, D.value y = b - lam k) :
    (D.word k x 0).cum .left 0 = -b / lam k ∧
      (D.word k x 0).cum .right 0 = b / lam k - 2 := by
  have hL := Sec4.leftLim_eq_of_forall hx.1 (fun y hy => hh y ⟨hy.1,hy.2.trans hx.2⟩)
  have hR := Sec4.rightLim_eq_of_forall hx.2 (fun y hy => hh y ⟨hx.1.trans hy.1,hy.2⟩)
  rw [N5_2.left_cum_height hk hD x 0 le_rfl,N5_2.right_cum_height hk hD x 0 le_rfl]
  simp only [sub_zero,add_zero,zero_mul,hL,hR,Sec4.cumWeightLeft,Sec4.cumWeightRight]
  change -(b-lam k)/lam k-1 = -b/lam k ∧ (b-lam k)/lam k-1 = b/lam k-2
  have hLam : lam k ≠ 0 := (Sec4.sleLambda_pos hk).ne'
  constructor <;> field_simp <;> ring

/-- Constant height near the new opening makes both launch weights ready. -/
theorem local_seed_ready {k x b a d : ℝ} (hk : 0 < k) {D : Steps} (hD : D.valid)
    (hb : b ∈ Ioo 0 (2 * lam k)) (hx : x ∈ Ioo a d)
    (hh : ∀ y ∈ Ioo a d, D.value y = b - lam k) : (D.word k x 0).ready := by
  have hLam : 0 < lam k := Sec4.sleLambda_pos hk
  obtain ⟨hL,hR⟩ := local_seed_cumulatives hk hD hx hh
  apply N61_1.ready_of (N5_2.word_ordered D k x 0)
  intro s
  cases s with
  | left => rw [hL]; rw [lt_div_iff₀ hLam]; linarith [hb.2]
  | right => rw [hR]; linarith [(div_pos hb.1 hLam)]

/-- The genuine marks and boundary readings agree on every common flat contained
in the constant-height launch interval. -/
theorem local_matches {k x b a d : ℝ} (hk : 0 < k) {D : Steps} (hD : D.valid)
    (hh : ∀ y ∈ Ioo a d, D.value y = b - lam k) {N : Nest}
    (hflat : ∀ t ∈ Ioo N.outer.l N.outer.r, x + t ∈ Ioo a d) :
    (⟨D.word k x 0,id,fun _=>0⟩ : Launch).matchesOn N k
      ⟨Word.adjacent (-b / lam k) (b / lam k - 2),id,fun _=>0⟩ := by
  intro t ht
  have hx := hflat t ht
  have hL := Sec4.leftLim_eq_of_forall hx.1 (fun y hy => hh y ⟨hy.1,hy.2.trans hx.2⟩)
  have hR := Sec4.rightLim_eq_of_forall hx.2 (fun y hy => hh y ⟨hx.1.trans hy.1,hy.2⟩)
  have hm : t ∈ (D.word k x 0).marks ↔ t=0 := by
    rw [N5_2.marks_flowWord,N5_2.mem_jumpSet_iff_lims_ne hD,add_comm t x,hL,hR]
    simp
  refine ⟨?_,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,?_⟩
  · change t ∈ (D.word k x 0).marks ↔ t ∈ (Word.adjacent _ _).marks
    rw [hm,N6_3Nest.adj_marks,mem_singleton_iff]
  · change t ∉ (D.word k x 0).marks → (D.word k x 0).heights k t = _
    intro hn
    have ht0 : t≠0 := fun h=>hn (hm.mpr h)
    have hLam : lam k ≠ 0 := (Sec4.sleLambda_pos hk).ne'
    rw [N6_3Nest.adj_heights]
    change (D.word k x 0).heights k t = if t < 0 then _ else _
    rcases lt_or_gt_of_ne ht0 with htneg|htpos
    · rw [N5_2.word_height_left_limit hk hD x 0 htneg hn,hL,if_pos htneg]
      simp only [zero_mul,add_zero]
      change b-lam k = -(lam k) * (1 + -b / lam k)
      field_simp [hLam] <;> ring
    · rw [N5_2.word_height_right_limit hk hD x 0 htpos,hR,if_neg (not_lt.mpr htpos.le)]
      simp only [zero_mul,add_zero]
      change b-lam k = lam k * (1 + (b / lam k - 2))
      field_simp [hLam] <;> ring

end IGBlueprint.Lib.N15_4
