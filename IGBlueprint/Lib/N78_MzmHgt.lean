import IGBlueprint.Lib.N78_BdsAsm
import IGBlueprint.Lib.N78_MylGod
import IGBlueprint.Lib.N79_1PosTubEdg

/-!
# Node 78.1, `cx_mass`, `ReadPart`: the heights at the angles of the outer edge

`angles_finite`: at all but finitely many angles of one turn the datum just above the angle is the height of a run. `height_shift`: whole turns.
`height_right`: so `rightHeight` at `y` is the height of a run at the angle of `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzm
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Bds

variable {p : PairParameters} {e : Exp} {m : Curve × Curve}

/-- At `x` the datum just above `x` is a height, and the edge is not the pole. -/
def Fair (p : PairParameters) (e : Exp) (m : Curve × Curve) (x : ℝ) : Prop :=
  Datum.HeightAt p e m x (Datum.heightFrom p e m x) ∧ Datum.edge e m x ≠ pole

theorem fair_reads (ho : Off m) (hL : Logs e m) (hO : Once m) {a b : ℝ} (h : Reads e m (Ioo a b)) : ∀ x ∈ Ioo a b, Fair p e m x := by
  intro x hx
  obtain ⟨v, hv⟩ := height_of_reads (p := p) ho hL isOpen_Ioo isPreconnected_Ioo h
  obtain ⟨w, hw⟩ := from_const (p := p) ho hL hO h
  have hex : ∃ w, ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), Datum.HeightAt p e m y w :=
    ⟨v, b - x, sub_pos.2 hx.2, fun y hy => hv y ⟨hx.1.trans hy.1, by linarith [hy.2]⟩⟩
  obtain ⟨ε, hε, hs⟩ : ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), Datum.HeightAt p e m y (Datum.heightFrom p e m x) := Classical.epsilon_spec hex
  have h0 : 0 < min ε (b - x) := lt_min hε (sub_pos.2 hx.2)
  have l1 : min ε (b - x) ≤ ε := min_le_left _ _
  have l2 : min ε (b - x) ≤ b - x := min_le_right _ _
  have hy : x + min ε (b - x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith⟩
  have e1 : Datum.heightFrom p e m x = v := height_unique ho hL hO isOpen_Ioo h hy (hs _ ⟨by linarith, by linarith⟩) (hv _ hy)
  obtain ⟨j, τ, -, -, hr⟩ := h
  exact ⟨e1 ▸ hv x hx, (hr x hx).2 ▸ ho.pole j _ (hr x hx).1⟩

/-- **Finitely many bad angles** in one turn. -/
theorem angles_finite (ho : Off m) (hL : Logs e m) (hO : Once m) (h : ∀ x, SideReads e m x) :
    {x ∈ Icc (0 : ℝ) fullTurn | ¬ Fair p e m x}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc (sep_subset _ _)
  obtain ⟨ε, hε, h1, h2⟩ := h x
  rw [accPt_iff_nhds] at hx
  obtain ⟨y, ⟨hy, hyb⟩, hne⟩ := hx (Ioo (x - ε) (x + ε)) (Ioo_mem_nhds (by linarith) (by linarith))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hyb.2 (fair_reads ho hL hO h1 y ⟨hy.1, hlt⟩)
  · exact hyb.2 (fair_reads ho hL hO h2 y ⟨hlt, hy.2⟩)

/-- **Whole turns.** -/
theorem height_shift (hf : Piece.Fit e m) {x v : ℝ} (hx : Datum.edge e m x ≠ pole) (h : Datum.HeightAt p e m x v) (n : ℤ) :
    Datum.HeightAt p e m (x + fullTurn * n) (v - n * p.r) := by
  obtain ⟨j, k, ε, hε, τ, h1, h2⟩ := h
  have ho : IsOpen {y | Datum.edge e m y ≠ pole} := isOpen_ne_fun (Piece.continuous_edge e m hf) continuous_const
  obtain ⟨ε', hε', hs⟩ := Metric.isOpen_iff.1 ho x hx
  rw [Real.ball_eq_Ioo] at hs
  have l1 : min ε ε' ≤ ε := min_le_left _ _
  have l2 : min ε ε' ≤ ε' := min_le_right _ _
  have hin : ∀ y ∈ Ioo (x + fullTurn * n - min ε ε') (x + fullTurn * n + min ε ε'), y - fullTurn * n ∈ Ioo (x - ε) (x + ε) ∧
      y - fullTurn * n ∈ Ioo (x - ε') (x + ε') := fun y hy =>
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  refine ⟨j, k + n, min ε ε', lt_min hε hε', fun y => τ (y - fullTurn * n), fun y hy => ?_, ?_⟩
  · obtain ⟨a, b⟩ := hin y hy
    refine ⟨(h1 _ a).1, ?_⟩
    have h3 := Piece.edgeLog_turns e m hf (y - fullTurn * n) (hs b) n
    rw [sub_add_cancel, (h1 _ a).2] at h3
    rw [h3]; push_cast; ring
  · refine h2.imp (fun h => ⟨fun y hy z hz hyz => h.1 (hin y hy).1 (hin z hz).1 (by linarith), ?_⟩)
      (fun h => ⟨fun y hy z hz hyz => h.1 (hin y hy).1 (hin z hz).1 (by linarith), ?_⟩)
    · rw [h.2]; push_cast; ring
    · rw [h.2]; push_cast; ring

/-- **`rightHeight` is the height of a run** at the angle of `y`. -/
theorem height_right {I : AnnularCut} (hI : I.marked) (hout : I.outer = trueObs p e m) (hf : Piece.Fit e m) (hs : Stepped p e m) {y : ℝ}
    (h1 : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes)
    (h2 : I.edgeAngle (y - fullTurn * (⌊y / fullTurn⌋ : ℤ)) ∈ Icc 0 fullTurn → Fair p e m (I.edgeAngle (y - fullTurn * (⌊y / fullTurn⌋ : ℤ)))) :
    Datum.HeightAt p e m (I.edgeAngle y) (I.rightHeight p y) := by
  have hT := N79_1Pos.turn_pos
  have hmo := N79_1Pos.edge_turns hI
  unfold AnnularCut.rightHeight
  set n : ℤ := ⌊y / fullTurn⌋ with hn
  set z := y - fullTurn * n with hz
  have a1 : (n : ℝ) * fullTurn ≤ y := (le_div_iff₀ hT).1 (Int.floor_le _)
  have a2 : y < (n + 1 : ℝ) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
  have z0 : z ≠ 0 := fun h => h1 (by rw [h]; exact Finset.mem_insert_self _ _)
  have hzI : z ∈ Ioo 0 fullTurn := ⟨lt_of_le_of_ne (by rw [hz]; linarith) z0.symm, by rw [hz]; linarith⟩
  have hsm := AnnularCut.edgeAngle_mono I hI
  have e0 := N79_1Pos.edge_zero hI
  have eT : I.edgeAngle fullTurn = fullTurn := by
    have := hmo 0 (-1)
    rw [e0] at this
    simpa using this
  have hA : I.edgeAngle z ∈ Ioo 0 fullTurn := ⟨by have := hsm hzI.1; rwa [e0] at this, by have := hsm hzI.2; rwa [eT] at this⟩
  obtain ⟨g1, g2⟩ := h2 (Ioo_subset_Icc_self hA)
  have e1 : I.rightBank.value z = Datum.heightFrom p e m (I.edgeAngle z) := by
    rw [← Piece.value_eq p e m hs _ hA, ← hout]
    exact ite_eq_left hzI
  have e2 : I.edgeAngle y = I.edgeAngle z + fullTurn * n := by rw [hz, hmo]; ring
  show Datum.HeightAt p e m (I.edgeAngle y) (I.rightBank.value z - n * p.r)
  rw [e1, e2]
  exact height_shift hf g2 g1 n

end IGBlueprint.Lib.N78_Mzm
