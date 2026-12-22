import IGBlueprint.Lib.N40_3FinRetDefs
import IGBlueprint.Lib.N42_1FinFit
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N24_1Fin
import IGBlueprint.Lib.N40_2RepWord

/-!
# Node 40.3: an opening before and after a change of the angle

A change of the angle adds the weights `δ`, `-δ` at the two sides of the tip. The opening with the same target, radius and
test point has the same chart, its chordal word gets the same two weights at `0` (`word_turn`), it has the same calibration
(`calib_turn`), and its local field is shifted by the constant `δ λ` with the field (`localField_turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_1Fin

variable {a : CircleWord} {z : ℂ} {R x δ q b C : ℝ}

/-- The parts of a word are read from its list. -/
theorem idx_list {α β : Type*} (l : List α) (P : α → Prop) [DecidablePred P] [DecidablePred fun i : Fin l.length => P (l.get i)]
    (f : α → β) :
    ((List.ofFn fun i : Fin l.length => i).filter fun i => decide (P (l.get i))).map (fun i => f (l.get i)) =
      (l.filter fun y => decide (P y)).map f := by
  have h : (List.ofFn fun i : Fin l.length => i).map l.get = l := by
    rw [List.map_ofFn]; exact List.ofFn_get l
  conv_rhs => rw [← h]
  rw [List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun i _ => ?_
  simp [Function.comp]

/-- **The chordal word after a change of the angle.** -/
theorem word_turn (hk : flowing q) (hz : 0 < z.im) :
    (⟨a.turn δ, z, R, x⟩ : Opening).word = N42_1Fin.turnW q (⟨a, z, R, x⟩ : Opening).word (δ * lam q / chi q) := by
  set o : Opening := ⟨a, z, R, x⟩ with ho
  set o' : Opening := ⟨a.turn δ, z, R, x⟩ with ho'
  have hl : lam q ≠ 0 := (N42_1Fin.lam_pos hk.1).ne'
  have hχ : chi q ≠ 0 := (N27_5Fin.chi_pos hk).ne'
  have hp := (pivot_spec o hz).1
  have hpi : o'.pivot = o.pivot := rfl
  have hδ : δ * lam q / chi q * chi q / lam q = δ := by field_simp
  have key (c : CircleWord) (hw : c.w = a.w) : (⟨c, z, R, x⟩ : Opening).word =
      ⟨((c.data.filter fun y => decide (o.pivot < y.1 + 2*π*(y.2.2 : ℝ) - a.w)).map fun y => ((o.inv (cis y.1)).re, y.2.1)).reverse,
        (c.data.filter fun y => decide (y.1 + 2*π*(y.2.2 : ℝ) - a.w < o.pivot)).map fun y => ((o.inv (cis y.1)).re, y.2.1)⟩ := by
    have e1 : (⟨c, z, R, x⟩ : Opening).pivot = o.pivot := by
      unfold Opening.pivot Opening.poleImage; simp only [hw, ho]
    have e2 : ∀ v, (⟨c, z, R, x⟩ : Opening).inv v = o.inv v := fun v => by
      unfold Opening.inv Opening.poleImage; simp only [hw, ho]
    unfold Opening.word
    simp only [e1]
    have h1 := idx_list c.data (fun y : ℝ × ℝ × ℤ => o.pivot < y.1 + 2*π*(y.2.2 : ℝ) - a.w)
      (fun y => ((o.inv (cis y.1)).re, y.2.1))
    have h2 := idx_list c.data (fun y : ℝ × ℝ × ℤ => y.1 + 2*π*(y.2.2 : ℝ) - a.w < o.pivot)
      (fun y => ((o.inv (cis y.1)).re, y.2.1))
    rw [← h1, ← h2, ← List.map_reverse, ← List.filter_reverse]
    simp only [Opening.location, e2, CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, CircleWord.ρ, hw]
  rw [key (a.turn δ) rfl, key a rfl]
  have h0 : (o.inv (cis a.w)).re = 0 := by
    have : o.inv (cis a.w) = 0 := by
      have h := inv_f (o := o) hz (w := 0) (by simp)
      rwa [f_zero hz] at h
    rw [this]; rfl
  have h1 : (o.inv (cis (a.w + fullTurn))).re = 0 := by
    have : cis (a.w + fullTurn) = cis a.w := by
      have := IGBlueprint.Lib.N28_1Fin.cis_add_turn a.w 1
      rw [← this]; congr 1; unfold fullTurn; push_cast; ring
    rw [this, h0]
  have p1 : ¬ o.pivot < 0 := not_lt.2 hp.1.le
  have p2 : ¬ 2 * π < o.pivot := not_lt.2 hp.2.le
  have e3 : a.w + fullTurn + 2 * π * ((0 : ℤ) : ℝ) - a.w = 2 * π := by unfold fullTurn; push_cast; ring
  have e4 : a.w + 2 * π * ((0 : ℤ) : ℝ) - a.w = 0 := by push_cast; ring
  unfold N42_1Fin.turnW
  rw [hδ]
  simp only [CircleWord.turn, List.filter_append, List.filter_cons, List.filter_nil, e3, e4, p1, p2, hp.1, hp.2,
    decide_true, decide_false, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, h0, h1,
    List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    Bool.false_eq_true]

/-- The heights are moved by a constant. -/
theorem heights_turn (hk : flowing q) (hz : 0 < z.im) {y : ℝ} (hy : y ≠ 0) :
    (⟨a.turn δ, z, R, x⟩ : Opening).word.heights q y = (⟨a, z, R, x⟩ : Opening).word.heights q y + δ * lam q := by
  rw [word_turn hk hz, N42_1Fin.turnW_heights hk.1 _ _ hy, div_mul_cancel₀ _ (N27_5Fin.chi_pos hk).ne']

theorem valid_turn (hk : flowing q) (hv : (⟨a, z, R, x⟩ : Opening).valid) (hl : (a.turn δ).legal) :
    (⟨a.turn δ, z, R, x⟩ : Opening).valid := by
  have g := geo_of_valid hv
  have hz : 0 < z.im := g.z_pos
  have hw := cis_ne_pole (o := ⟨a, z, R, x⟩) hz
  have key : ∀ y ∈ (a.turn δ).data, cis y.1 ≠ (⟨a, z, R, x⟩ : Opening).poleImage := by
    intro y hy
    simp only [CircleWord.turn, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | h | rfl
    · exact hw
    · obtain ⟨j, rfl⟩ := List.get_of_mem h
      exact g.marks j
    · have : cis (a.w + fullTurn) = cis a.w := by
        have := IGBlueprint.Lib.N28_1Fin.cis_add_turn a.w 1
        rw [← this]; congr 1; unfold fullTurn; push_cast; ring
      show cis (a.w + fullTurn) ≠ _
      rw [this]; exact hw
  refine ⟨hl, hv.2.1, hv.2.2.1, fun i => key _ (List.get_mem _ i), hv.2.2.2.2.1, ?_⟩
  · rw [word_turn hk hz, N42_1Fin.turnW_marks]; exact hv.2.2.2.2.2

theorem strength_turn : (a.turn δ).strength q = a.strength q := by
  have h : (a.turn δ).total = a.total := by
    have := IGBlueprint.Lib.N40_2Rep.sum_turn a δ fun r _ => r
    unfold CircleWord.total; rw [this]; ring
  unfold CircleWord.strength; rw [h]

theorem corr_turn : (⟨a.turn δ, z, R, x⟩ : Opening).correction q b = (⟨a, z, R, x⟩ : Opening).correction q b := by
  funext w
  unfold Opening.correction
  rw [show (⟨a.turn δ, z, R, x⟩ : Opening).a.strength q = (⟨a, z, R, x⟩ : Opening).a.strength q from strength_turn]
  rfl

/-- **The calibration is the same.** -/
theorem calib_turn (hk : flowing q) (hv : (⟨a, z, R, x⟩ : Opening).valid) :
    (⟨a.turn δ, z, R, x⟩ : Opening).calibration q b C = (⟨a, z, R, x⟩ : Opening).calibration q b C := by
  have g := geo_of_valid hv
  have hx : x ≠ 0 := by
    have h1 := hv.2.2.2.2.1.1
    have h2 : 0 < 3 * R / 2 := by have : 0 < R := g.R_pos; linarith
    exact abs_pos.1 (h2.trans h1)
  unfold Opening.calibration
  rw [corr_turn]
  show (a.turn δ).harmonic q C _ + _ - (⟨a.turn δ, z, R, x⟩ : Opening).word.heights q x = _
  rw [IGBlueprint.Lib.N40_2Rep.harmonic_turnW, heights_turn hk g.z_pos hx]
  have : π * δ / Real.sqrt q = δ * lam q := by unfold lam InteractingSLE.sleLambda; ring
  rw [this]
  show a.harmonic q C _ + δ * lam q + _ - _ = a.harmonic q C _ + _ - _
  have e : (⟨a.turn δ, z, R, x⟩ : Opening).f = (⟨a, z, R, x⟩ : Opening).f := rfl
  rw [e]; ring

/-- **The local field is moved with the field.** -/
theorem localField_turn (hk : flowing q) (hv : (⟨a, z, R, x⟩ : Opening).valid) (h : DiskField) :
    (⟨a.turn δ, z, R, x⟩ : Opening).localField q b C (shift h (δ * lam q)) =
      shift ((⟨a, z, R, x⟩ : Opening).localField q b C h) (δ * lam q) := by
  set o : Opening := ⟨a, z, R, x⟩
  have g : Geo o := geo_of_valid hv
  have hf := fbij g.z_pos
  have hVH := hCap_le (2 * R)
  have hc : ContinuousOn (fun w => o.correction q b w - o.calibration q b C) (points (hCap (2 * R))) := by
    refine ((continuousOn_cH g q b C).mono fun w hw => (mem_hCap.1 hw).1).congr fun w hw => ?_
    have h2 := mem_hCap.1 hw
    have hR : 0 < R := g.R_pos
    exact (cH_eq hv q b C (by show ‖w‖ < 3 * R; linarith [h2.2]) h2.1).symm
  have h1 := N21_2Fin.pullAdd_shift (V := hCap (2 * R)) (U := dWin) (f := o.f) (hf.1.mono hVH) (hf.2.injOn.mono hVH)
    (hf.2.mapsTo.mono_left hVH) hc (δ * lam q) 0 (g' := fun w => o.correction q b w - o.calibration q b C)
    (fun w _ => (sub_zero _).symm) h
  rw [sub_zero] at h1
  unfold Opening.localField
  rw [corr_turn, calib_turn hk hv]
  exact h1

end IGBlueprint.Lib.N40_3Fin
