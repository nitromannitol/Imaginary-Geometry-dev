import IGBlueprint.CoverKernelsData
import IGBlueprint.Lib.N47_2FinLawInh
import IGBlueprint.Lib.N33_1FinBd

/-!
# Node 66.1, the cells: the data on the sides

`Flat d K w u`: the sides of the cell `d` run along the real line on finitely many intervals only, and there the outward data of the word are in the range of the
data of a cell. `Flat.inherits`: then the cell has data with all clauses of `RoundCell.inherits` (the proof of `N64_2Fin.Stq.cell_inherits` in general form).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (inner_cum outer_valid)

variable {d : RoundCell} {K : ℝ} {w : Word} {u : ℂ}

/-- The real coordinate of the chart. -/
def yOf (d : RoundCell) (u : ℂ) (x : ℝ) : ℝ := (value (d.chart u (realPt x))).re

/-- **The pieces of the sides on the real line.** -/
structure Flat (d : RoundCell) (K : ℝ) (w : Word) (u : ℂ) : Prop where
  fin : (frontier (d.genuine u)).Finite
  cont : ∀ x ∈ d.genuine u, x ≠ 0 → ContinuousAt (yOf d u) x
  bd : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∈ d.genuine u → yOf d u x ∉ (w.outerSteps K).changes →
    -(lam K * (crit K + 3)) < s.sign * (w.outerSteps K).value (yOf d u x) ∧ s.sign * (w.outerSteps K).value (yOf d u x) ≤ -lam K
  pre : {x ∈ d.genuine u | yOf d u x ∈ (w.outerSteps K).changes}.Finite

theorem yOf_eq {x y : ℝ} (h : d.chart u (realPt x) = realPt y) : yOf d u x = y := by
  unfold yOf; rw [h]; exact Complex.ofReal_re y

/-- **The data of the cell.** -/
theorem Flat.inherits (h : Flat d K w u) (hK : 4 < K) : ∃ b : Steps, (⟨d.f, d.turn, b⟩ : RoundCell).inherits K w u := by
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  set j := d.genuine u with hj
  have hjo : IsOpen j := isOpen_interior
  have hfin : ({0} ∪ frontier j ∪ {x ∈ j | yOf d u x ∈ (w.outerSteps K).changes}).Finite := ((finite_singleton _).union h.fin).union h.pre
  set b : Steps := ⟨fun x => if x ∈ j then (w.outerSteps K).value (yOf d u x) else if x < 0 then lam K else -lam K, hfin.toFinset⟩ with hb
  have hoff : ∀ x ∉ b.changes, x ≠ 0 ∧ x ∉ frontier j ∧ (x ∈ j → yOf d u x ∉ (w.outerSteps K).changes) := fun x hx => by
    have h1 := fun h => hx (hfin.mem_toFinset.2 h)
    exact ⟨fun e => h1 (Or.inl (Or.inl e)), fun e => h1 (Or.inl (Or.inr e)), fun e e' => h1 (Or.inr ⟨e, e'⟩)⟩
  have hin : ∀ x ∈ j, b.value x = (w.outerSteps K).value (yOf d u x) := fun x hx => ite_eq_left hx
  have hout : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ j → b.value x = -s.sign * lam K := fun s x hs hx => by
    show (if x ∈ j then _ else _) = _
    rw [ite_eq_right hx]
    cases s
    · have h1 : 0 < (-1 : ℝ) * x := hs
      rw [ite_eq_left (by linarith)]; show lam K = - -1 * lam K; ring
    · have h1 : 0 < (1 : ℝ) * x := hs
      rw [ite_eq_right (by linarith)]; show -lam K = -1 * lam K; ring
  have hside : ∀ x : ℝ, x ≠ 0 → ∃ s : Side, x ∈ s.ray := fun x hx => N9_3Fin.sign_pos_or hx
  have hbv : b.valid := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := hoff x hx
    by_cases hxj : x ∈ j
    · have h3 := (h.cont x hxj h0).eventually (outer_valid K w _ (h2 hxj))
      filter_upwards [hjo.mem_nhds hxj, h3] with z hz h4
      rw [hin z hz, hin x hxj]; exact h4
    · have h3 : x ∉ closure j := fun h4 => h1 ⟨h4, by rwa [hjo.interior_eq]⟩
      obtain ⟨s, hs⟩ := hside x h0
      have h4 : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3, h4.mem_nhds hs] with z hz h5
      rw [hout s z h5 fun h6 => hz (subset_closure h6), hout s x hs hxj]
  have hcr : 0 < crit K + 2 := by unfold crit; linarith
  have hbd : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ b.changes →
      -(lam K * (crit K + 3)) < s.sign * b.value x ∧ s.sign * b.value x ≤ -lam K := fun s x hx hn => by
    obtain ⟨h0, h1, h2⟩ := hoff x hn
    by_cases hxj : x ∈ j
    · rw [hin x hxj]; exact h.bd s x hx hxj (h2 hxj)
    · rw [hout s x hx hxj]
      have h3 : s.sign * (-s.sign * lam K) = -lam K := by cases s <;> simp [Side.sign]
      rw [h3]; exact ⟨by nlinarith, le_rfl⟩
  have hfill : (b.innerWord K).filling K := by
    rw [N47_2Fin.Wal.inner_eq]
    refine N19_1Cor.fill_of_bounds hK0 hbv b.changes.finite_toSet (fun ξ hξ hn => ?_) fun ξ hξ hn => ?_
    · have h1 := hbd .left ξ (by show 0 < (-1 : ℝ) * ξ; linarith) hn
      have h2 : Side.left.sign = -1 := rfl
      rw [h2] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · have h1 := hbd .right ξ (by show 0 < (1 : ℝ) * ξ; linarith) hn
      have h2 : Side.right.sign = 1 := rfl
      rw [h2, one_mul] at h1
      exact h1
  have hcum : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ b.changes → b.value x = -s.sign * lam K → (b.innerWord K).cum s.opp |x⁻¹| = crit K :=
    fun s x hx hn hv => by
      have h1 := inner_cum (K := K) hK0 hbv hx (fun h2 => by
        rcases Finset.mem_insert.1 h2 with h3 | h3
        · exact neg_ne_zero.2 (inv_ne_zero (hoff x hn).1) h3
        · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h3
          exact hn (inv_injective (neg_injective e) ▸ hy))
      rw [abs_inv, h1, hv]
      have h2 : s.sign * (-s.sign * lam K) / lam K = -1 := by
        have h3 : s.sign * (-s.sign * lam K) = -lam K := by cases s <;> simp [Side.sign]
        rw [h3, neg_div, div_self hl.ne']
      rw [h2]; ring
  have hg : (⟨d.f, d.turn, b⟩ : RoundCell).genuine u = j := rfl
  refine ⟨b, hbv, hfill.1, hfill.2, fun x hx => ?_, fun x hx y hy => ⟨fun hyc => ?_, fun hn => ?_⟩, fun s x hx hn hxj => ?_, fun hj0 => ?_⟩
  · exact hfin.mem_toFinset.2 (Or.inl (Or.inr hx))
  · exact hfin.mem_toFinset.2 (Or.inr ⟨hx, by rw [yOf_eq (d := d) hy]; exact hyc⟩)
  · show b.value x = _
    rw [hin x hx, yOf_eq (d := d) hy]
  · exact ⟨hout s x hx hxj, hcum s x hx hn (hout s x hx hxj)⟩
  · have hj0 : j = ∅ := hj0
    have ho := N47_2Fin.Wal.inner_ordered (K := K) b
    have ha := N3_2.ordered_adj (crit K) (crit K)
    show chordal K (b.innerWord K) = chordal K (.adjacent (crit K) (crit K))
    rw [← N15_6.paired_fst hK0 ho, ← N15_6.paired_fst hK0 ha]
    congr 1
    have hinv : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
    refine N33_1FinBd.paired_eq_of_heights hK0 ho ha (S := {0} ∪ (b.innerWord K).marks ∪ (Word.adjacent (crit K) (crit K)).marks ∪
      (fun y : ℝ => -y⁻¹) ⁻¹' (b.changes : Set ℝ)) ((((finite_singleton _).union (N42_1Fin.marks_finite _)).union (N42_1Fin.marks_finite _)).union
        ((Finset.finite_toSet _).preimage hinv.injOn)) fun y hy => ?_
    simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hy
    obtain ⟨⟨⟨y0, y1⟩, y2⟩, y3⟩ := hy
    obtain ⟨s, hs⟩ := hside _ (hoff _ y3).1
    have hy' : y ∈ s.opp.ray := by
      have h1 : 0 < s.sign * -y⁻¹ := hs
      show 0 < s.opp.sign * y
      have h2 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
      have h3 : s.opp.sign * y = s.sign * -y⁻¹ * y ^ 2 := by rw [h2]; field_simp
      rw [h3]; positivity
    have h4 : (b.innerWord K).cum s.opp |y| = crit K := by
      have := hcum s _ hs y3 (hout s _ hs (by rw [hj0]; exact notMem_empty _))
      rwa [inv_neg, inv_inv, abs_neg] at this
    rw [N42_1Fin.heights_cum ho hy' y1, N42_1Fin.heights_cum ha hy' y2, h4, N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
    cases s <;> rfl

end IGBlueprint.Lib.N66_1Fin
