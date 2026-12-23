import IGBlueprint.Lib.N79_1RulLevWrd
import IGBlueprint.Lib.N79_1RulLevHgt
import IGBlueprint.Lib.N79_1RulLevTrn

/-!
# Node 79.1, `LevelStep`: one disk

`core`: in one disk, for a turn which fits, the limits on the walls and the growth determine the mean as the mean of a word of the rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- The place on the outer edge. -/
def place (D : Chamber) (x : ℝ) : ℝ := (value (D.chart (realPt x))).im

/-- The turn of the outer edge. -/
def edgeTurn (x : ℝ) : ℝ := if 0 < x then π/2 else -(3*π/2)

/-- The height of the field on the walls. -/
def wallValue (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (x : ℝ) : ℝ :=
  if D.chart (realPt x) ∈ I.oneEdge then I.rightHeight p (place D x) + lift p second - chi p.q * edgeTurn x
  else (AnnularCut.word p second I A D).heights p.q x

theorem edgeTurn_ray {e : Side} {x : ℝ} (hx : x ∈ e.ray) : edgeTurn x = e.select (-(3*π/2)) (π/2) := by
  have h : 0 < e.sign * x := hx
  unfold edgeTurn
  cases e
  · simp only [Side.sign] at h; rw [ite_eq_right (by linarith)]; rfl
  · simp only [Side.sign] at h; rw [ite_eq_left (by linarith)]; rfl

theorem ray_or {x : ℝ} (hx : x ≠ 0) : ∃ e : Side, x ∈ e.ray := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith⟩
  · exact ⟨.right, by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith⟩

theorem ray_near {e : Side} {x : ℝ} (hx : x ∈ e.ray) : ∀ᶠ t in 𝓝 x, t ∈ e.ray :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx

theorem edge_place {x : ℝ} (h : D.chart (realPt x) ∈ I.oneEdge) :
    D.chart (realPt x) = pt ((I.modulus : ℂ) + place D x * Complex.I) := by
  obtain ⟨z, hz, h1⟩ := h
  unfold place
  rw [← h1]
  exact congrArg pt (Complex.ext (by simpa using hz) (by show z.im = _; simp [value, pt]))

section

variable (hD : D.marked)
include hD

theorem wall_cont : Continuous fun x : ℝ => D.chart (realPt x) :=
  continuousOn_univ.1 ((chart_cont hD).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    fun x _ => N9_8.realPt_mem_closure_half x)

theorem wall_mem (x : ℝ) : D.chart (realPt x) ∈ closure D.U := chart_image hD ⟨_, N9_8.realPt_mem_closure_half x, rfl⟩

/-- Off the outer edge is an open condition along the wall. -/
theorem off_near (hp : pole ∉ closure D.U) {x : ℝ} (h : D.chart (realPt x) ∉ I.oneEdge) :
    ∀ᶠ t in 𝓝 x, D.chart (realPt t) ∉ I.oneEdge := by
  have h1 : D.chart (realPt x) ∉ edge' I := fun h2 => h2.elim (fun h3 => hp (h3 ▸ wall_mem hD x)) h
  filter_upwards [((isClosed_edge' I).isOpen_compl.preimage (wall_cont hD)).mem_nhds h1] with t ht h2
  exact ht (mem_insert_of_mem _ h2)

theorem place_cont (hp : pole ∉ closure D.U) (x : ℝ) : ContinuousAt (place D) x := by
  have h1 : D.chart (realPt x) ≠ OnePoint.infty := fun h => hp ((show D.chart (realPt x) = pole from h) ▸ wall_mem hD x)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have h2 : ContinuousAt value (D.chart (realPt x)) := by
    rw [← hz]
    exact OnePoint.continuousAt_coe.2 (by show ContinuousAt id z; exact continuousAt_id)
  exact Complex.continuous_im.continuousAt.comp (h2.comp (f := fun x : ℝ => D.chart (realPt x)) (wall_cont hD).continuousAt)

/-- Only finitely many places of the wall are at changes of the outer datum. -/
theorem places_finite (hp : pole ∉ closure D.U) : {x : ℝ | D.chart (realPt x) ∈ I.oneEdge ∧
    place D x - fullTurn * (⌊place D x / fullTurn⌋ : ℤ) ∈ I.rightBank.changes}.Finite := by
  have hT := turn_pos
  have hc : IsCompact (pt ⁻¹' closure D.U) := by
    refine ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_preimage_iff fun x hx => ?_).2 isClosed_closure.isCompact
    refine OnePoint.ne_infty_iff_exists.1 fun h => hp ?_
    rw [← show x = pole from h]; exact hx
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (R / fullTurn + 1)
  have hinj : InjOn (place D) {x : ℝ | D.chart (realPt x) ∈ I.oneEdge ∧
      place D x - fullTurn * (⌊place D x / fullTurn⌋ : ℤ) ∈ I.rightBank.changes} := fun x hx y hy h => by
    have h1 := (edge_place hx.1).trans ((by rw [h] : _ = _).trans (edge_place hy.1).symm)
    have h2 := chart_inj hD (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y) h1
    exact Complex.ofReal_injective (OnePoint.coe_injective h2)
  refine Finite.of_finite_image ?_ hinj
  refine (((I.rightBank.changes ×ˢ Finset.Icc (-(N : ℤ)) N).image fun q : ℝ × ℤ => q.1 + fullTurn * q.2).finite_toSet).subset ?_
  rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(_, ⌊place D x / fullTurn⌋), Finset.mem_product.2 ⟨h2, ?_⟩, by ring⟩
  have h3 : (I.modulus : ℂ) + place D x * Complex.I ∈ pt ⁻¹' closure D.U := by
    rw [mem_preimage, ← edge_place h1]; exact wall_mem hD x
  have h4 : |place D x| ≤ R := by
    have h5 := (Complex.abs_im_le_norm _).trans (hR _ h3)
    simpa using h5
  have h6 : |place D x / fullTurn| ≤ R / fullTurn := by
    rw [abs_div, abs_of_pos hT]; exact div_le_div_of_nonneg_right h4 hT.le
  obtain ⟨h7, h8⟩ := abs_le.1 h6
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]; push_cast; linarith
  · have h9 : (⌊place D x / fullTurn⌋ : ℝ) ≤ N := (Int.floor_le _).trans (by linarith)
    exact_mod_cast h9

end

end IGBlueprint.Lib.N79_1Rul
