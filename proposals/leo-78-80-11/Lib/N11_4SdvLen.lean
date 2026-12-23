import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N9_3FinMarks
import IGBlueprint.Lib.S2_N11_4StageBound
import IGBlueprint.Lib.S2_N11_4StageChart

/-! # Node 11.4, the end of a side: the words of the domains are bounded

`runs_len`: a stroke keeps the number of marks and lowers the number of marks ahead, a connector adds at most three; so a cursor of a pass has at most
`4 n + 2` marks, for a wall with `n` steps. `tidy_bdd`: the word of its domain is bounded by the wall alone. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdv
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N9_3Fin (size size_pushed size_step size_begin)

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor} {a : Stage}

/-- One whole stroke. -/
theorem act_len (hk : ordinary k) (hS : St k s u h c) (hr : c.w.ready) (hF : Fit s c.w a) (hlt : a.life < ⊤) :
    size (nextC k c a).w = size c.w ∧ (ahead (nextC k c a).w s).card < (ahead c.w s).card := by
  obtain ⟨x, hX, hw, ho⟩ := hF.stop_at hlt
  have ho' := ho hS.ord
  have hthr := (st_next hS hF hlt).hgt.thr hk ho' (hF.dies hlt).thr
  show size (a.reword c.w a.life.toNNReal) = _ ∧ (ahead (a.reword c.w a.life.toNNReal) s).card < _
  change (a.reword c.w a.life.toNNReal).cum s 0 ≤ -2 at hthr
  rw [hw] at hthr ho' ⊢
  exact ⟨size_pushed _ _ _, hX.ahead_lt hS.ord hr hthr ho'⟩

/-- One connector. -/
theorem conn_len (hk : ordinary k) (hS : St k s u h c) (hr : ¬c.w.ready) (hE : c.w.sites s ∩ s.ray ≠ ∅) :
    size (c.connect k s).w ≤ size c.w + 3 ∧ (ahead (c.connect k s).w s).card < (ahead c.w s).card := by
  have h1 : ¬isLast k s c := by unfold isLast; rw [ite_eq_right hr]; exact hE
  have h2 := (st_step hk hS (fun h => absurd h hr) h1).2
  have h3 := size_step hS.run (fun h => absurd h hr) h1
  have e : c.step k s = c.connect k s := by
    unfold Cursor.step
    rw [hS.run]; simp only [Bool.false_eq_true, ite_false, hr]
  rw [e] at h2 h3
  exact ⟨h3, h2⟩

/-- **The number of marks of a cursor.** -/
theorem runs_len (hk : ordinary k) (hu : u.valid) (H : N11_4Sdg.Runs k s u c) : size c.w ≤ 4 * u.steps.length + 2 := by
  have key : size c.w + 3 * (ahead c.w s).card ≤ 4 * u.steps.length + 2 := by
    induction H with
    | zero h =>
      have h1 : size (Cursor.beginPass k s u h).w = u.steps.length + 2 := size_begin k s hu
      have h2 : (ahead (Cursor.beginPass k s u h).w s).card ≤ u.steps.length := N11_4Strokes.ahead_card k s hu
      omega
    | act c a hc hr _ hF hl _ _ ih =>
      obtain ⟨h, hS⟩ := runs_st hk hu hc
      have := act_len hk hS hr hF hl
      omega
    | conn c hc hr hE ih =>
      obtain ⟨h, hS⟩ := runs_st hk hu hc
      have := conn_len hk hS hr hE
      omega
  omega

/-- **The word of the domain of a cursor is bounded by the wall.** -/
theorem tidy_bdd (hk : ordinary k) (hu : u.valid) {n : ℕ} {B : ℝ} (hb : u.bounded n B) (H : N11_4Sdg.Runs k s u c) (φ : SphereMap) :
    (N11_4.tidyData φ c).bounded (4 * n + 2) (|avoid k| + B + 2) := by
  obtain ⟨h, hS⟩ := runs_st hk hu H
  have h1 := runs_len hk hu H
  have h2 := hb.1
  refine fun t => ⟨(N11_4.tidy_length c.w t).trans ?_, fun r hr => ?_⟩
  · have h3 : (c.w.atSide t).length ≤ size c.w := by
      unfold size
      cases t
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    omega
  · show |(N11_4.tidy c.w).cum t r| ≤ _
    rw [N11_4.tidy_cum hS.ord]
    exact N11_4.st_cum hk hS ((abs_nonneg _).trans (hb.2 0 le_rfl)) hb.2 t hr

end IGBlueprint.Lib.N11_4Sdv
