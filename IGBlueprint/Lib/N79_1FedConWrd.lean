import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N42_1FinWalkP
import IGBlueprint.Lib.N27_3ShoreTests

/-!
# `ContactStep` of node 79.1: a word as steps

`steps_word`: the path of a legal word is the line from 0 of the steps with the heights of the word. `flat_lims`, `ready_flat`: near a point
where the data are constant the one-sided values are this constant, and a word is ready when the word at another such point is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (limL limR)

theorem flat_lims {b : Steps} (hb : b.valid) {x v ρ : ℝ} (hρ : 0 < ρ) (h : ∀ t : ℝ, |t - x| < ρ → t ∉ b.changes → b.value t = v) :
    limL b.value x = v ∧ limR b.value x = v := by
  have hN : ∀ᶠ z in 𝓝 x, |z - x| < ρ := Metric.ball_mem_nhds x hρ
  constructor
  · obtain ⟨z, h1, h2⟩ := ((N5_2Fin.eventually_limL hb x).and (nhdsWithin_le_nhds hN)).exists
    rw [← h1.2]; exact h z h2 h1.1
  · obtain ⟨z, h1, h2⟩ := ((N5_2Fin.eventually_limR hb x).and (nhdsWithin_le_nhds hN)).exists
    rw [← h1.2]; exact h z h2 h1.1

theorem ready_flat {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {x x' θ : ℝ}
    (hL : limL b.value x = limL b'.value x') (hR : limR b.value x = limR b'.value x') (hr : (b.word k x θ).ready) : (b'.word k x' θ).ready := by
  rw [N42_1Fin.ready_iff] at hr ⊢
  refine ⟨N5_2.word_ordered b' k x' θ, fun s => ?_⟩
  have hl : lam k ≠ 0 := by
    show InteractingSLE.sleLambda k ≠ 0
    unfold InteractingSLE.sleLambda
    exact div_ne_zero Real.pi_ne_zero (Real.sqrt_ne_zero'.2 hk)
  have e : (b'.word k x' θ).cum s 0 = (b.word k x θ).cum s 0 := by
    cases s with
    | left =>
      have h1 := N5_2Fin.cum_left_lim hk hb x θ le_rfl
      have h2 := N5_2Fin.cum_left_lim hk hb' x' θ le_rfl
      rw [neg_zero, zero_add] at h1 h2
      rw [← hL, ← h1] at h2
      have := mul_left_cancel₀ (neg_ne_zero.2 hl) h2
      linarith
    | right =>
      have h1 := N5_2Fin.cum_right_lim hk hb x θ le_rfl
      have h2 := N5_2Fin.cum_right_lim hk hb' x' θ le_rfl
      rw [zero_add] at h1 h2
      rw [← hR, ← h1] at h2
      have := mul_left_cancel₀ hl h2
      linarith
  rw [e]; exact hr.2 s

/-- The steps of a word. -/
def stepsOf (q : ℝ) (w : Word) : Steps := ⟨w.heights q, w.breaks⟩

theorem stepsOf_valid (q : ℝ) (w : Word) : (stepsOf q w).valid := N42_1Fin.breaks_valid q w

theorem steps_word {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) : ((stepsOf q w).word q 0 0).ready ∧
    (paired q w).map Prod.snd = (stepsOf q w).law ∧ ∀ᵐ k ∂paired q w, k.1 = (stepsOf q w).line q 0 0 k.2 := by
  set b := stepsOf q w with hb
  have hv : b.valid := stepsOf_valid q w
  have ho := N5_2.word_ordered b q 0 0
  have hS : (w.breaks : Set ℝ).Finite := w.breaks.finite_toSet
  have hh : ∀ y ∉ (w.breaks : Set ℝ), w.heights q y = (b.word q 0 0).heights q y := fun y hy => by
    have h1 := N5_2Fin.lim_eq_of_notMem hv (y := y) hy
    have hm : y ∉ (b.word q 0 0).marks := by
      rw [N5_2Fin.word_marks hv, add_zero, not_or, not_not]
      exact ⟨fun h => hy (by rw [h]; exact N42_1Fin.breaks_iff.2 (mem_insert _ _)), h1.1.trans h1.2.symm⟩
    rw [N5_2Fin.word_heights hq.1 hv _ _ hm, add_zero, h1.2, zero_mul, add_zero]; rfl
  have hc := N8_4Fin.cum_of_heights hq.1 hw.1 ho hS hh
  have hr : (b.word q 0 0).ready := N5_2.ready_of_legal ⟨ho, fun s r hr => (hc s r hr) ▸ hw.2 s r hr⟩
  have hp := N33_1FinBd.paired_eq_of_heights hq.1 hw.1 ho hS hh
  have hsh : ∀ g : HField, N79Transfer.shift q 0 0 g = g := fun g => by
    unfold N79Transfer.shift
    have h1 := N79_1PosSta.pull_same 0 g
    rw [zero_mul]
    have e : (fun z : ℂ => z + ((0:ℝ):ℂ)) = fun z => z := funext fun z => by simp
    rw [e, N37_3.pullAdd_id (V := hWin) le_rfl _ (fun _ => rfl) g]
    ext φ
    rw [N4_7.restrictField_apply (V := hWin) le_rfl]
    congr 1
    ext z
    exact N4_7.asTest_apply (V := hWin) le_rfl φ z
  obtain ⟨hl, he⟩ := N79Transfer.field_law hq.1 hv 0 0 hr
  have hlaw : (b.word q 0 0).field q = b.law := by
    rw [← hl.2, show N79Transfer.shift q 0 0 = id from funext hsh, Measure.map_id]
  refine ⟨hr, by rw [hp, N37_3.paired_snd hq.1 ho, hlaw], ?_⟩
  rw [hp]
  filter_upwards [(N15_6.fieldGraph_graphPath hq.1 ho).2] with k hk
  rw [he, hsh, hk]
  have e : translate ((0:ℝ):ℂ) = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + ((0:ℝ):ℂ)) = pt z; simp
  rw [e, N1_1.map_id]

end IGBlueprint.Lib.N79_1FedCon
