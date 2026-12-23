import IGBlueprint.Lib.N5_3FinWord
import IGBlueprint.Lib.FlowLineLaw

/-!
# The word of a right pocket as arrays of marks

For a pocket `p` on the right of a chord, a legal word `w` and a weight `ρ > -2`: the word read in the chart
of `p` from `w` on the base, with the weight `ρ` at `0⁻`, written with arrays of marks whose first right mark
is at `0`, and its boundary heights.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.FlowLineLaw
open InteractingSLE (forceBoundaryData)

/-- The positions and the weights of a list of marks, after a mark of weight `0` at `0`. -/
def markPos (l : Marks) : Fin (l.length + 1) → ℝ := Fin.cons 0 fun i => (l.get i).1
def markWt (l : Marks) : Fin (l.length + 1) → ℝ := Fin.cons 0 fun i => (l.get i).2

theorem sum_marks (l : Marks) (P : ℝ → Prop) [DecidablePred P] :
    ∑ i, (if P (markPos l i) then markWt l i else 0) = ∑ i : Fin l.length, if P (l.get i).1 then (l.get i).2 else 0 := by
  rw [Fin.sum_univ_succ]
  simp only [markPos, markWt, Fin.cons_zero, Fin.cons_succ, ite_self, zero_add]

theorem markPos_mono {l : Marks} (hs : l.Pairwise fun a b => a.1 < b.1) (h0 : ∀ i, 0 ≤ (l.get i).1) :
    Monotone (markPos l) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact le_rfl
    · simp only [markPos, Fin.cons_zero, Fin.cons_succ]; exact h0 j
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd hij (not_le.2 (Fin.succ_pos i))
    · simp only [markPos, Fin.cons_succ]
      rcases (Fin.succ_le_succ_iff.1 hij).eq_or_lt with h | h
      · rw [h]
      · exact ((List.pairwise_iff_get.1 hs) i j h).le

/-- Partial sums of the weights are cumulatives. -/
theorem partial_marks {l : Marks} (hs : l.Pairwise fun a b => a.1 < b.1) (m : Fin (l.length + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), markWt l i = 0 ∨
      ∃ j : Fin l.length, ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), markWt l i =
        ∑ i : Fin l.length, if (l.get i).1 ≤ (l.get j).1 then (l.get i).2 else 0 := by
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨j, rfl⟩
  · refine Or.inl (Finset.sum_eq_zero fun i hi => ?_)
    rw [le_antisymm (Finset.mem_filter.1 hi).2 (Fin.zero_le i)]; rfl
  · refine Or.inr ⟨j, ?_⟩
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [markWt, Fin.cons_zero, ite_self, zero_add, Fin.cons_succ, Fin.succ_le_succ_iff]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : i ≤ j ↔ (l.get i).1 ≤ (l.get j).1 := by
      constructor
      · intro h
        rcases h.eq_or_lt with h1 | h1
        · rw [h1]
        · exact ((List.pairwise_iff_get.1 hs) i j h1).le
      · intro h
        by_contra h1
        exact absurd h (not_le.2 ((List.pairwise_iff_get.1 hs) j i (not_le.1 h1)))
    simp only [h]

theorem cum_wordOf_left {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (r : ℝ) :
    (wordOf xL xR ρL ρR).cum .left r = ∑ i, if |xL i| ≤ r then ρL i else 0 := by
  rw [cum_list]
  show ((List.ofFn fun i => (xL i, ρL i)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem cum_wordOf_right {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (r : ℝ) :
    (wordOf xL xR ρL ρR).cum .right r = ∑ i, if |xR i| ≤ r then ρR i else 0 := by
  rw [cum_list]
  show ((List.ofFn fun i => (xR i, ρR i)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]; rfl

variable {c : Curve} {p : Pocket}

/-- **The word of the pocket as arrays.** -/
theorem exists_arrays (hp : p.ofChord c) (hs : p.side = .right) {w : Word} (hw : w.legal) {ρ : ℝ} (hρ : -2 < ρ) :
    ∃ (n : ℕ) (yR pR : Fin (n + 1) → ℝ), yR 0 = 0 ∧ Monotone yR ∧
      (∀ m, -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), pR i) ∧
      (wordOf (fun _ : Fin 1 => 0) yR (fun _ => ρ) pR).legal ∧
      p.readsWord w (wordOf (fun _ : Fin 1 => 0) yR (fun _ => ρ) pR) ρ ∧
      ∀ κ x, 0 < x → x ∉ p.changes w →
        forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x = w.heights κ (p.atReal x) := by
  obtain ⟨v₀, hv₀, hr₀⟩ := pocket_word hp hw hρ
  obtain ⟨v, hv, -, hvr, hvc⟩ := exists_strict v₀
  have hv0 : ∀ i, 0 ≤ (v.right.get i).1 := hv.2.2.2
  have hcr : ∀ r, (wordOf (fun _ : Fin 1 => 0) (markPos v.right) (fun _ => ρ) (markWt v.right)).cum .right r =
      v₀.cum .right r := fun r => by
    rw [cum_wordOf_right, ← hvc]
    exact sum_marks v.right fun x => |x| ≤ r
  have hcl : ∀ r, 0 ≤ r → (wordOf (fun _ : Fin 1 => 0) (markPos v.right) (fun _ => ρ) (markWt v.right)).cum .left r =
      ρ := fun r hr => by
    rw [cum_wordOf_left]; simp [hr]
  have hmono := markPos_mono hvr hv0
  have hord : (wordOf (fun _ : Fin 1 => 0) (markPos v.right) (fun _ => ρ) (markWt v.right)).ordered := by
    refine ordered_wordOf ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, hmono, fun i => ?_⟩
    have := hmono (Fin.zero_le i); exact this
  have hray : ∀ x : ℝ, 0 < x → x ∈ p.side.ray := fun x hx => by rw [hs]; show (0:ℝ) < 1 * x; linarith
  have hread : ∀ x : ℝ, 0 < x → v₀.cum .right |x| = w.cum .right |p.atReal x| := fun x hx => by
    have := hr₀.2.2 x (hray x hx)
    rw [hs, Pocket.read, hs] at this; exact this
  refine ⟨v.right.length, markPos v.right, markWt v.right, rfl, hmono, fun m => ?_, ⟨hord, fun s r hr => ?_⟩,
    ⟨hord, fun r hr => ?_, fun x hx => ?_⟩, fun κ x hx hx' => ?_⟩
  · rcases partial_marks hvr m with h | ⟨j, h⟩
    · rw [h]; norm_num
    · rw [h]
      have h1 : (∑ i : Fin v.right.length, if (v.right.get i).1 ≤ (v.right.get j).1 then (v.right.get i).2 else 0) =
          v.cum .right (v.right.get j).1 :=
        Finset.sum_congr rfl fun i _ => by
          show _ = if |(v.right.get i).1| ≤ _ then _ else _
          rw [abs_of_nonneg (hv0 i)]; rfl
      rw [h1, hvc]
      exact hv₀.2 _ _ (hv0 j)
  · cases s
    · rw [hcl r hr]; exact hρ
    · rw [hcr]; exact hv₀.2 _ _ hr
  · rw [hs]; exact hcl r hr
  · rw [hs, hcr]
    have := hr₀.2.2 x hx
    rwa [hs] at this
  · have hm : p.atReal x ∉ w.marks := fun h => hx' (Or.inr ⟨hray x hx, h⟩)
    have h2 : p.atReal x ∈ Side.right.ray := by have := (coord_base hp (hray x hx)).2.2; rwa [hs] at this
    rw [heights_ray hw.1 κ h2 hm, ← hread x hx, ← hcr, cum_wordOf_right, forceBoundaryData,
      ite_eq_right (not_lt.2 hx.le), Finset.sum_filter]
    have h3 : ∀ i, |markPos v.right i| ≤ |x| ↔ markPos v.right i ≤ x := fun i => by
      rw [abs_of_pos hx, abs_of_nonneg (show 0 ≤ markPos v.right i from hmono (Fin.zero_le i))]
    simp only [h3]
    show _ = 1 * InteractingSLE.sleLambda κ * _
    rw [one_mul]; rfl

end IGBlueprint.Lib.ExtYu
