import IGBlueprint.Lib.N57_2FinScn
import IGBlueprint.Lib.N47_2FinSliPer
import IGBlueprint.Lib.N47_2FinLawWor

/-!
# Node 57.2: the cells of the plain path have no original boundary interval

`genuine_empty`: for the plain word the clauses of `inherits` contradict one another on an original interval: the value there would give the
inner word the total `0` or `K - 6`, and both are larger than the critical total. `genuine_tr`: then this holds for the image cell. `inh_tr`: so
`inherits` goes over to the image cell, for each word.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {K : ℝ}

theorem front_half {p : Sph} (h : p ∈ frontier half) (hp : p ≠ pole) : ∃ y : ℝ, p = realPt y := by
  have h1 : p ∉ half := by
    rw [frontier, N1_2.isRegion_half.1.interior_eq] at h; exact h.2
  rw [← pt_value hp] at h h1 ⊢
  have h2 := im_cl h.1
  have h3 : (value p).im = 0 := le_antisymm (not_lt.1 fun h3 => h1 ⟨_, h3, rfl⟩) h2
  exact ⟨(value p).re, congrArg pt (Complex.ext rfl (by simpa using h3))⟩

theorem genuine_empty (hK : narrow K) {d : RoundCell} {u : ℂ} (h : d.inherits K .bare u)
    (hc : ∀ p, {x : ℝ | d.chart u (realPt x) = p}.Countable) : d.genuine u = ∅ := by
  have hK0 : 0 < K := by linarith [hK.1]
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨hv, hl, hcr, -, hin, -, -⟩ := h
  have ho : IsOpen (d.genuine u) := isOpen_interior
  -- the exceptional points
  have hB : ({x : ℝ | d.chart u (realPt x) = pole} ∪ (⋃ y ∈ ((Word.bare.outerSteps K).changes : Set ℝ), {x : ℝ | d.chart u (realPt x) = realPt y}) ∪
      (d.b.changes : Set ℝ) ∪ {0} ∪ (fun x : ℝ => -x⁻¹) ⁻¹' ((N19_1Cor.retS K d.b).changes : Set ℝ)).Countable := by
    refine ((((hc _).union (Countable.biUnion (Finset.countable_toSet _) fun y _ => hc _)).union (Finset.countable_toSet _)).union (countable_singleton _)).union ?_
    exact ((Finset.finite_toSet _).preimage (fun a _ b _ h => inv_injective (neg_injective h))).countable
  obtain ⟨x, hxj, hx⟩ : ∃ x ∈ d.genuine u, x ∉ ({x : ℝ | d.chart u (realPt x) = pole} ∪ (⋃ y ∈ ((Word.bare.outerSteps K).changes : Set ℝ), {x : ℝ | d.chart u (realPt x) = realPt y}) ∪
      (d.b.changes : Set ℝ) ∪ {0} ∪ (fun x : ℝ => -x⁻¹) ⁻¹' ((N19_1Cor.retS K d.b).changes : Set ℝ)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho x₀ hx₀
    have h1 : (ball x₀ ε).Countable := hB.mono fun x hx => hcon x (hb hx)
    have h2 := h1.measure_zero MeasureTheory.volume
    rw [Real.volume_ball] at h2
    have := ENNReal.ofReal_eq_zero.1 h2
    linarith
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩ := hx
  have hx0 : x ≠ 0 := x4
  obtain ⟨y, hy⟩ := front_half (interior_subset (s := {x : ℝ | d.chart u (realPt x) ∈ frontier half}) hxj) x1
  have hyc : y ∉ (Word.bare.outerSteps K).changes := fun h => x2 (mem_iUnion₂.2 ⟨y, h, hy⟩)
  have hy0 : y ≠ 0 := fun h => hyc (h ▸ Finset.mem_insert_self _ _)
  have e1 := (hin x hxj y hy).2 x3
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  have hlam : 0 < lam K := N17_1Fin.lam_pos hK0
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, show 0 < (-1:ℝ) * x by linarith⟩
    · exact ⟨.right, show 0 < (1:ℝ) * x by linarith⟩
  obtain ⟨t, ht⟩ : ∃ s : Side, y ∈ s.ray := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · exact ⟨.left, show 0 < (-1:ℝ) * y by linarith⟩
    · exact ⟨.right, show 0 < (1:ℝ) * y by linarith⟩
  have e2 := N47_2FinLaw.inner_cum hK0 hv hs x5
  have e3 := N47_2Fin.outer_value (K := K) (N36_2Fin.bare_branching hK.1).1.1 ht hyc
  have e4 : Word.bare.cum t.opp |y|⁻¹ = 0 := by
    cases t <;> exact Finset.sum_empty
  have e5 := hcr s.opp |x|⁻¹ (by positivity)
  rw [e2, e1] at e5
  rw [e4, h2] at e3
  have e6 : t.sign * (Word.bare.outerSteps K).value y = -(crit K + 1) * lam K := by rw [e3]; ring
  unfold crit at e5 e6
  have hdiv : ∀ c : ℝ, c * lam K / lam K = c := fun c => by field_simp
  have hK1 := hK.1
  have hK2 := hK.2
  cases s <;> cases t <;> simp only [Side.sign] at e5 e6
  · have : -1 * (Word.bare.outerSteps K).value y = -(K/2 - 4 + 1) * lam K := e6
    rw [this, hdiv] at e5; linarith
  · have : -1 * (Word.bare.outerSteps K).value y = (K/2 - 4 + 1) * lam K := by linarith
    rw [this, hdiv] at e5; linarith
  · have : 1 * (Word.bare.outerSteps K).value y = (K/2 - 4 + 1) * lam K := by linarith
    rw [this, hdiv] at e5; linarith
  · have : 1 * (Word.bare.outerSteps K).value y = -(K/2 - 4 + 1) * lam K := e6
    rw [this, hdiv] at e5; linarith

/-- **Without an original interval the data do not depend on the word.** -/
theorem inh_tr {d d' : RoundCell} {u u' : ℂ} {w w' : Word} (h : d'.inherits K w' u') (hb : d.b = d'.b) (h1 : d'.genuine u' = ∅) (h2 : d.genuine u = ∅) :
    d.inherits K w u := by
  obtain ⟨a1, a2, a3, -, -, a6, a7⟩ := h
  rw [h1] at a6 a7
  unfold RoundCell.inherits
  simp only
  rw [h2, hb]
  exact ⟨a1, a2, a3, by simp, fun x hx => absurd hx (notMem_empty x), a6, a7⟩

/-- An interval of the image cell comes from an interval of the cell. -/
theorem genuine_tr {d d' : RoundCell} {u u' : ℂ} {a : ℝ} (ha : 0 < a) (h1 : d'.genuine u' = ∅)
    (h : ∀ x : ℝ, d.chart u (realPt x) ∈ frontier half → d'.chart u' (realPt (a * x)) ∈ frontier half) : d.genuine u = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ a ha.ne'
  have h2 : e x ∈ d'.genuine u' := by
    suffices h3 : e '' d.genuine u ⊆ {x : ℝ | d'.chart u' (realPt x) ∈ frontier half} by
      exact interior_maximal h3 (e.isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h y (interior_subset (s := {x : ℝ | d.chart u (realPt x) ∈ frontier half}) hy)
  rw [h1] at h2; exact h2

end IGBlueprint.Lib.N57_2Fin
