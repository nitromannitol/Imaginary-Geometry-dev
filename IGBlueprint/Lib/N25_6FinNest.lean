import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N37_3Cross
import IGBlueprint.Lib.N4_1ChainJordan

/-!
# Node 25.6: the doubled caps of a nest

`fold` sends a point to its reflection in the closed upper half-plane and `dbl A` is the closed cap
doubled by reflection. A nested closed cap lies in the interior of the double of the next one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_1Chain (clos)

/-- The reflection into the closed upper half-plane. -/
def fold (w : ℂ) : ℂ := ⟨w.re, |w.im|⟩

theorem continuous_fold : Continuous fold := by
  have : fold = fun w : ℂ => ((w.re : ℝ) : ℂ) + ((|w.im| : ℝ) : ℂ) * Complex.I := by
    funext w; apply Complex.ext <;> simp [fold]
  rw [this]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp Complex.continuous_im.abs).mul continuous_const)

theorem fold_of_nonneg {w : ℂ} (h : 0 ≤ w.im) : fold w = w :=
  Complex.ext rfl (abs_of_nonneg h)

theorem fold_of_nonpos {w : ℂ} (h : w.im ≤ 0) : fold w = conj w :=
  Complex.ext (by simp [fold]) (by simp [fold, abs_of_nonpos h])

theorem fold_conj (w : ℂ) : fold (conj w) = fold w := Complex.ext (by simp [fold]) (by simp [fold])

theorem norm_fold (w : ℂ) : ‖fold w‖ = ‖w‖ := by
  rcases le_total 0 w.im with h | h
  · rw [fold_of_nonneg h]
  · rw [fold_of_nonpos h, Complex.norm_conj]

theorem fold_im (w : ℂ) : 0 ≤ (fold w).im := abs_nonneg _

/-- The double of a closed cap. -/
def dbl (A : Cap) : Set ℂ := fold ⁻¹' clos A

variable {A B : Cap} {N : Nest}

theorem clos_im (hA : A.valid) {w : ℂ} (hw : w ∈ clos A) : 0 ≤ w.im := by
  have h1 : pt w ∈ closure half := closure_mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, N37_3.inside_le_hWin hA hz, rfl⟩) hw
  exact N1_1.mem_closure_half h1

theorem mem_dbl {w : ℂ} (hw : 0 ≤ w.im) : w ∈ dbl A ↔ w ∈ clos A := by
  show fold w ∈ clos A ↔ w ∈ clos A
  rw [fold_of_nonneg hw]

theorem clos_sub_dbl (hA : A.valid) : clos A ⊆ dbl A := fun w hw => (mem_dbl (clos_im hA hw)).2 hw

theorem conj_mem_dbl {w : ℂ} (hw : w ∈ dbl A) : conj w ∈ dbl A := by
  show fold (conj w) ∈ clos A
  rw [fold_conj]; exact hw

theorem isCompact_dbl (hA : A.valid) : IsCompact (dbl A) := by
  have hc := N4_1Chain.isCompact_clos hA
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (hc.isClosed.preimage continuous_fold)
    fun w hw => ?_
  have := hR hw
  rwa [mem_closedBall, dist_zero_right, norm_fold, ← dist_zero_right] at this

theorem zero_mem_clos (hA : A.valid) : (0 : ℂ) ∈ clos A := by
  have := N37_3.realPt_mem_closure hA (x := 0) ⟨hA.1.le, hA.2.1.le⟩
  show pt 0 ∈ closure (onSphere A.inside)
  simpa [realPt] using this

theorem edge_sub_clos (hA : A.valid) : pt ⁻¹' A.edge.trace ⊆ clos A := fun w hw => by
  show pt w ∈ closure (onSphere A.inside)
  apply frontier_subset_closure
  rw [N37_3.frontier_of_valid hA]
  exact Or.inl hw

theorem zero_not_edge (hA : A.valid) : (0 : ℂ) ∉ pt ⁻¹' A.edge.trace := fun h => by
  have h1 : realPt 0 ∈ A.edge.trace := by simpa [realPt] using h
  rcases N4_1Chain.real_edge hA h1 with h2 | h2
  · have := hA.1; rw [← h2] at this; exact lt_irrefl _ this
  · have := hA.2.1; rw [← h2] at this; exact lt_irrefl _ this

theorem clos_eq_closure (A : Cap) : clos A = closure (points A.inside) :=
  (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image _).symm

/-- Near a point of the closed cap off the edge, the reflected points lie in the closed cap. -/
theorem fold_nhds (hA : A.valid) {w : ℂ} (hw : w ∈ clos A) (hE : pt w ∉ A.edge.trace) :
    ∀ᶠ v in 𝓝 w, fold v ∈ clos A := by
  by_cases hi : pt w ∈ onSphere A.inside
  · have hw' := N4_1Chain.mem_onSphere.1 hi
    filter_upwards [A.inside.2.mem_nhds hw'] with v hv
    have hv0 : 0 < v.im := N37_3.inside_le_hWin hA hv
    rw [fold_of_nonneg hv0.le]
    exact subset_closure ⟨v, hv, rfl⟩
  · have hfr : pt w ∈ frontier (onSphere A.inside) := by
      rw [(N37_3.isOpen_onSphere _).frontier_eq]
      exact ⟨hw, hi⟩
    rw [N37_3.frontier_of_valid hA] at hfr
    rcases hfr with h | ⟨x, hx, hxw⟩
    · exact absurd h hE
    have hwx : w = (x : ℂ) := (OnePoint.coe_injective hxw).symm
    rw [← hxw] at hE
    obtain ⟨ε, hε, hb⟩ := N37_3.nhd_closure_inside hA hx hE
    rw [hwx]
    filter_upwards [ball_mem_nhds (x : ℂ) hε] with v hv
    refine hb _ ?_ (fold_im v)
    rcases le_total 0 v.im with h | h
    · rwa [fold_of_nonneg h]
    · rw [fold_of_nonpos h, mem_ball, ← Complex.conj_ofReal, Complex.dist_conj_conj]
      exact hv

theorem mem_interior_dbl (hA : A.valid) {w : ℂ} (hw : fold w ∈ clos A)
    (hE : pt (fold w) ∉ A.edge.trace) : w ∈ interior (dbl A) := by
  have h := continuous_fold.continuousAt.eventually (fold_nhds hA hw hE)
  refine mem_interior_iff_mem_nhds.2 (h.mono fun v hv => ?_)
  show fold v ∈ clos A
  rwa [fold_of_nonneg (fold_im v)] at hv

theorem clos_mono (hAB : A.within B) : clos A ⊆ clos B := fun _ hw => closure_mono hAB.2.2.1 hw

theorem dbl_sub_interior (hB : B.valid) (hAB : A.within B) : dbl A ⊆ interior (dbl B) :=
  fun w hw => mem_interior_dbl hB (clos_mono hAB hw) (Set.disjoint_left.1 hAB.2.2.2 hw)

theorem inside_sub_interior (hA : A.valid) : points A.inside ⊆ interior (dbl A) := fun w hw => by
  have h0 : 0 < w.im := N37_3.inside_le_hWin hA hw
  refine interior_maximal (fun v hv => ?_) A.inside.2 hw
  have h1 : 0 < v.im := N37_3.inside_le_hWin hA hv
  exact (mem_dbl h1.le).2 (subset_closure ⟨v, hv, rfl⟩)

/-- The far part of the outside of a cap. -/
theorem exists_far_point (hA : A.valid) : ∃ ζ : ℂ, (0 < ζ.im ∧ ζ ∉ clos A) ∧ ∀ w ∈ dbl A, ‖w‖ < ‖ζ‖ := by
  obtain ⟨R, hR⟩ := (isCompact_dbl hA).isBounded.subset_closedBall 0
  set L : ℝ := max R 0 + 1 with hL
  have hL0 : 0 < L := by have := le_max_right R 0; linarith
  have hn : ‖(L : ℂ) * Complex.I‖ = L := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
  have hlt : ∀ w ∈ dbl A, ‖w‖ < L := fun w hw => by
    have := hR hw
    rw [mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R 0]
  refine ⟨(L : ℂ) * Complex.I, ⟨by simpa using hL0, fun h => ?_⟩, fun w hw => by rw [hn]; exact hlt w hw⟩
  have := hlt _ (clos_sub_dbl hA h)
  rw [hn] at this
  exact lt_irrefl _ this

theorem isPreconnected_out (hA : A.valid) : IsPreconnected {w : ℂ | 0 < w.im ∧ w ∉ clos A} :=
  N37_3Cr.isPreconnected_compl_cap hA

theorem isPreconnected_clos (hA : A.valid) : IsPreconnected (clos A) := by
  rw [clos_eq_closure]
  refine IsPreconnected.closure ?_
  obtain ⟨z₀, -, h⟩ := hA.2.2.2.2.2.1
  have h1 : IsPreconnected (onSphere A.inside) := by rw [h]; exact isPreconnected_connectedComponentIn
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1

end IGBlueprint.Lib.N25_6Fin
