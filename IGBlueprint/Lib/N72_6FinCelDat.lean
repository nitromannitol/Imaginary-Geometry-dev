import IGBlueprint.Lib.N66_1FinCelFlt
import IGBlueprint.S42OccupiedData

/-!
# Node 72.6, the cells: boundary data from the values on the traced intervals

`data_of`: from an open set `j` with finite boundary, off zero, and values `V` on it in the range of a cell which are constant near all but finitely many points, there are
data with all clauses of a cell: `V` on `j` and the value of a gap elsewhere. If `j` is empty the word is the critical pair. (`N66_1Fin.Flat.inherits` in general form.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (inner_cum)

/-- **The data of a cell.** -/
theorem data_of {K : ℝ} (hK : 4 < K) {j S : Set ℝ} (hjo : IsOpen j) (V : ℝ → ℝ) (hf : (frontier j).Finite) (hS : S.Finite)
    (hloc : ∀ x ∈ j, x ≠ 0 → x ∉ S → ∀ᶠ z in 𝓝 x, V z = V x)
    (hV : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∈ j → x ∉ S → -(lam K * (crit K + 3)) < s.sign * V x ∧ s.sign * V x ≤ -lam K) :
    ∃ b : Steps, b.valid ∧ (b.innerWord K).legal ∧ (∀ s r, 0 ≤ r → (b.innerWord K).cum s r ≤ crit K) ∧ frontier j ⊆ (b.changes : Set ℝ) ∧
      (∀ x ∈ j, x ∈ S → x ∈ b.changes) ∧ (∀ x ∈ j, b.value x = V x) ∧
      (∀ s : Side, ∀ x ∈ s.ray, x ∉ b.changes → x ∉ j → b.value x = -s.sign * lam K ∧ (b.innerWord K).cum s.opp |x⁻¹| = crit K) ∧
      (j = ∅ → (∀ s r, 0 ≤ r → (b.innerWord K).cum s r = crit K) ∧ paired K (b.innerWord K) = paired K (criticalPair K)) := by
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  have hfin : ({0} ∪ frontier j ∪ (j ∩ S)).Finite := ((finite_singleton _).union hf).union (hS.subset inter_subset_right)
  set b : Steps := ⟨fun x => if x ∈ j then V x else if x < 0 then lam K else -lam K, hfin.toFinset⟩ with hb
  have hoff : ∀ x ∉ b.changes, x ≠ 0 ∧ x ∉ frontier j ∧ (x ∈ j → x ∉ S) := fun x hx => by
    have h1 := fun h => hx (hfin.mem_toFinset.2 h)
    exact ⟨fun e => h1 (Or.inl (Or.inl e)), fun e => h1 (Or.inl (Or.inr e)), fun e e' => h1 (Or.inr ⟨e, e'⟩)⟩
  have hin : ∀ x ∈ j, b.value x = V x := fun x hx => ite_eq_left hx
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
    · filter_upwards [hjo.mem_nhds hxj, hloc x hxj h0 (h2 hxj)] with z hz h4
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
    · rw [hin x hxj]; exact hV s x hx hxj (h2 hxj)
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
  refine ⟨b, hbv, hfill.1, hfill.2, fun x hx => hfin.mem_toFinset.2 (Or.inl (Or.inr hx)), fun x hx hS => hfin.mem_toFinset.2 (Or.inr ⟨hx, hS⟩), hin,
    fun s x hx hn hxj => ⟨hout s x hx hxj, hcum s x hx hn (hout s x hx hxj)⟩, fun hj0 => ?_⟩
  have hall : ∀ s r, 0 ≤ r → (b.innerWord K).cum s r = crit K := fun s r hr => by
    have hg : Function.Injective fun r : ℝ => s.opp.sign * r⁻¹ := fun a c h => by
      cases s <;> simpa [Side.sign, Side.opp] using h
    obtain ⟨r', ⟨h1, h2⟩, h3⟩ := ((N42_1Fin.cum_right (b.innerWord K) s r).and
      (N42_1Fin.avoid_finite (b.changes.finite_toSet.preimage hg.injOn) r) |>.and self_mem_nhdsWithin).exists
    have h3 : 0 < r' := lt_of_le_of_lt hr h3
    have h4 : s.opp.sign * r'⁻¹ ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * r'⁻¹)
      rw [N66_1Fin.sgn_sq]; exact inv_pos.2 h3
    have h5 := hcum s.opp _ h4 h2 (hout _ _ h4 (by rw [hj0]; exact notMem_empty _))
    have h6 : |(s.opp.sign * r'⁻¹)⁻¹| = r' := by cases s <;> simp [Side.sign, Side.opp, abs_of_pos h3]
    rw [h6, show s.opp.opp = s by cases s <;> rfl, h1] at h5
    exact h5
  refine ⟨hall, ?_⟩
  have ho := N47_2Fin.Wal.inner_ordered (K := K) b
  have ha := N3_2.ordered_adj (crit K) (crit K)
  refine N33_1FinBd.paired_eq_of_heights hK0 ho ha (S := {0} ∪ (b.innerWord K).marks ∪ (Word.adjacent (crit K) (crit K)).marks)
    (((finite_singleton _).union (N42_1Fin.marks_finite _)).union (N42_1Fin.marks_finite _)) fun y hy => ?_
  simp only [mem_union, not_or, mem_singleton_iff] at hy
  obtain ⟨⟨y0, y1⟩, y2⟩ := hy
  obtain ⟨s, hs⟩ := hside _ y0
  unfold criticalPair
  rw [N42_1Fin.heights_cum ho hs y1, N42_1Fin.heights_cum ha hs y2, hall s _ (abs_nonneg _), N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
  cases s <;> rfl

end IGBlueprint.Lib.N72_6Fin.Cel
