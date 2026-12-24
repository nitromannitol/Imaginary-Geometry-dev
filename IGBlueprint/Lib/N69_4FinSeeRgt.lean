import IGBlueprint.Lib.N69_4FinSeeLoc
import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N69_3FinRoZ

/-!
# Node 69.4, `SeedStep`: the lower extreme program begins along the line

`first_side`: if the weight at `0` is at most `-2` for the extreme angle of a side, then the walk with this angle begins along the real line.
`flat_right`: this is so for the right side near a seam.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (run_pre)

variable {k ρ : ℝ} {b : Steps} {h : HField} {s : Side}

theorem first_side (hk : flowing k) (hb : b.valid) (hP : N42_1Fin.Path k b [foreverTurn s.θ s] h) (hV : BoundaryPlan.valid [foreverTurn s.θ s])
    (hc : (turnW k (b.word k 0 0) s.θ).cum s 0 ≤ -2) :
    ∃ ε > 0, ∀ y : ℝ, 0 ≤ s.sign * y → s.sign * y ≤ ε → realPt y ∈ (Outward.result k b [foreverTurn s.θ s] h).state.past.trace := by
  set V : BoundaryPlan := [foreverTurn s.θ s] with hVd
  set c := Outward.initial k b h with hcd
  have hfit : Fit k b V c.state.chart c.state.past c.state.w c.state.last := ((hP.st 0).live rfl).1
  have hne : ¬ c.ended V := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · exact absurd (show (1:ℕ) ≤ 0 from h) (by omega)
  have hidx : V[c.index]? = some (foreverTurn s.θ s) := rfl
  have hcum : (c.state.turn k (foreverTurn s.θ s).θ).cum s 0 ≤ -2 := by rw [ini_turn']; exact hc
  have hr : ¬ c.state.runs k (foreverTurn s.θ s).θ := fun hr => absurd ((ready_iff.1 hr.2).2 s) (not_lt.2 hcum)
  have hside : wside c k (foreverTurn s.θ s) = s := ite_eq_left hcum
  have hs1 : Outward.atStage k b V h 1 = c.step k V := atStage_succ 0
  have hsub : (c.step k V).state.past.trace ⊆ (Outward.result k b V h).state.past.trace := by
    rw [← hs1, result_eq hk hV.2.2 hP]
    exact N49_3Fin.trace_prefix (run_pre hk hP (by unfold bound; omega))
  have hi : foreverTurn s.θ s ∈ V := List.mem_singleton_self _
  have hcum' : (c.state.turn k (foreverTurn s.θ s).θ).cum (wside c k (foreverTurn s.θ s)) 0 ≤ -2 := by rw [hside]; exact hcum
  have hch : ∀ p : Sph, c.state.chart p = p := fun p => by
    show translate ((0 : ℝ) : ℂ) p = p
    rw [N42_1Fin.translate_zero]; rfl
  rcases lt_or_eq_of_le (le_top : wtime c k (foreverTurn s.θ s) ≤ ⊤) with ht | ht
  · have hwt : wtime c k (foreverTurn s.θ s) = Outward.lengthToVertex (c.state.turn k (foreverTurn s.θ s).θ)
        (wside c k (foreverTurn s.θ s)) := min_eq_right le_top
    have hs := wend_site ht (by
      show ¬ (⊤ : ℝ≥0∞) ≤ _
      rw [not_le]; exact hwt ▸ ht)
    have hpos := hs.2
    rw [hside] at hpos
    refine ⟨s.sign * wend c k (foreverTurn s.θ s), hpos, fun y h1 h2 => hsub ?_⟩
    rw [step_walk hne hidx hr, walk_fin ht, (walk_fit hk hV.2.2 hfit hi hcum' wend_nonneg fun x hx hx' => wend_free hx hx').2]
    refine Or.inr ⟨realPt y, ?_, hch _⟩
    rw [linePiece_trace wend_nonneg, hside]
    exact ⟨y, ⟨h1, h2⟩, rfl⟩
  · have hfree : ∀ z ∈ (c.state.turn k (foreverTurn s.θ s).θ).sites (wside c k (foreverTurn s.θ s)),
        z ∉ (wside c k (foreverTurn s.θ s)).ray := fun z hz hz' => absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)
    refine ⟨1, one_pos, fun y h1 _ => hsub ?_⟩
    rw [step_walk hne hidx hr, walk_top ht, (walk_ray hk hfit hi hcum' hfree).2.2]
    refine Or.inr ⟨realPt y, ?_, hch _⟩
    rw [N7_3Fin.alongRay_trace, hside]
    exact Or.inr ⟨y, h1, rfl⟩

theorem flat_right (hk : flowing k) (hb : b.valid) (hρ : 0 < ρ) (hf : Flat k b ρ) : (turnW k (b.word k 0 0) (Side.right).θ).cum .right 0 ≤ -2 := by
  have hl := lam_pos hk.1
  rw [N65_4Fin.turnW_cum k _ _ _ le_rfl]
  have h3 := N5_2Fin.cum_right_lim hk.1 hb 0 0 (le_refl (0:ℝ))
  have h4 : N5_2Fin.limR b.value (0 + 0) = cR k := by
    rw [add_zero]
    refine N5_2Fin.limR_eq ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ)] with z h5 h6
    have h5' : 0 < z := h5
    rw [hf z (abs_lt.2 h6) h5'.ne', ite_eq_right (not_lt.2 h5'.le)]
  rw [h4, zero_mul, add_zero] at h3
  have h5 : (b.word k 0 0).cum .right 0 = cR k / lam k - 1 := by field_simp; linarith
  rw [h5]
  show cR k / lam k - 1 + 1 * ((-1 * π / 2) * chi k / lam k) ≤ -2
  refine le_of_eq ?_
  unfold cR; field_simp; ring

end IGBlueprint.Lib.N69_4Fin
