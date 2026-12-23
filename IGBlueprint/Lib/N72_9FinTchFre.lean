import IGBlueprint.Lib.N47_2FinSpa
import IGBlueprint.Lib.N61_3FinMk
import IGBlueprint.Lib.N48_5FinExt

/-!
# Node 72.9, `TouchStep`: the free points of the circle are the image of the arc between the extreme forces

`free_mem`: a free point of the circle lies on a flow line, and this line stays strictly between the force at the opening and its turn.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinTch
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N49_3Fin (Free Flow)
open IGBlueprint.Lib.N48_5Fin.Ext

variable {W P Q : Angle}

/-- The force as a flow. -/
theorem force_flow (hW : Continuous W) (h : ForceEq W P) (t : ℝ≥0) : Flow (fun r => W r.toNNReal) (fun r => W r.toNNReal + P r.toNNReal) t := by
  have e : (fun s => W s + P s - W s) = P := by funext s; ring
  refine N49_3Fin.flow_of_mark (P := fun s => W s + P s) hW (hW.add h.cont) (fun t => ?_) (fun t => ?_) t
  · rw [e]; exact h.coll t
  · rw [e]; exact h.eqn t

theorem line_inv (hA : AllGen W) {t : ℝ≥0} {α : ℝ} {θ : ℝ → ℝ} (h : Line W t α θ) : radialInv W t (cis (θ t)) = cis α := by
  have h1 : N47_2Fin.IsChar W 0 t θ := fun u hu => ⟨h.flow u hu, h.gap u hu⟩
  rw [h1.inv_eq hA.cont (hA.gen0 t), h.zero]

/-- **A free point is seen from the arc between the forces.** -/
theorem free_mem (hA : AllGen W) (hP : ForceEq W P) (hQ : ForceEq W Q) (hP0 : P 0 = 0) (hQ0 : Q 0 = 2 * π) {t : ℝ≥0} {α : ℝ} (h : Free W t α)
    (hα : α ∈ Ioo (W 0) (W 0 + 2 * π)) : ∃ x ∈ Ioo (W t + P t) (W t + Q t), radialInv W t (cis x) = cis α := by
  have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
  have ht : (0 : ℝ) ≤ t := t.2
  obtain ⟨δ, hδ, hn⟩ := N61_3Fin.near_free_at hA h
  have line : ∀ β ∈ Ioo (W 0) (W 0 + 2 * π), |β - α| < δ → ∃ θ, Line W t β θ := fun β hβ hd =>
    line_of_free hA ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ (hn β hd)
  obtain ⟨θ, hθ⟩ := line α hα (by simpa using hδ)
  have fl : ∀ {β : ℝ} {η : ℝ → ℝ}, Line W t β η → Flow (fun r => W r.toNNReal) η t := fun h => h.toFlow hA.cont ht
  -- two lines do not meet
  have sep : ∀ {a b : ℝ} {η η' : ℝ → ℝ}, a ∈ Ioo (W 0) (W 0 + 2 * π) → b ∈ Ioo (W 0) (W 0 + 2 * π) → a < b → Line W t a η → Line W t b η' → η t < η' t :=
    fun {a b η η'} ha hb hab h1 h2 => by
      refine lt_of_le_of_ne (flow_le (fl h1) (fl h2) (by rw [h1.zero, h2.zero]; exact hab.le) ⟨ht, le_rfl⟩) fun e => ?_
      have e1 := line_inv hA h1
      rw [e, line_inv hA h2] at e1
      exact hab.ne (N28_1Fin.cis_injOn (α := a) (β := b) (by linarith [ha.1, hb.2]) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ e1.symm)
  refine ⟨θ t, ⟨?_, ?_⟩, line_inv hA hθ⟩
  · set β := max (α - δ / 2) ((W 0 + α) / 2) with hβ
    have b1 : β < α := max_lt (by linarith) (by linarith [hα.1])
    have b2 : W 0 < β := lt_max_of_lt_right (by linarith [hα.1])
    have b3 : α - δ / 2 ≤ β := le_max_left _ _
    have b4 : β ∈ Ioo (W 0) (W 0 + 2 * π) := ⟨b2, b1.trans hα.2⟩
    obtain ⟨η, hη⟩ := line β b4 (by rw [abs_lt]; constructor <;> linarith)
    have h1 := flow_le (force_flow hA.cont hP t) (fl hη) (by simp only [Real.toNNReal_zero, hP0, hη.zero]; linarith) (r := t) ⟨ht, le_rfl⟩
    simp only [Real.toNNReal_coe] at h1
    exact h1.trans_lt (sep b4 hα b1 hη hθ)
  · set β := min (α + δ / 2) ((W 0 + 2 * π + α) / 2) with hβ
    have b1 : α < β := lt_min (by linarith) (by linarith [hα.2])
    have b2 : β < W 0 + 2 * π := min_lt_of_right_lt (by linarith [hα.2])
    have b3 : β ≤ α + δ / 2 := min_le_left _ _
    have b4 : β ∈ Ioo (W 0) (W 0 + 2 * π) := ⟨hα.1.trans b1, b2⟩
    obtain ⟨η, hη⟩ := line β b4 (by rw [abs_lt]; constructor <;> linarith)
    have h1 := flow_le (fl hη) (force_flow hA.cont hQ t) (by simp only [Real.toNNReal_zero, hQ0, hη.zero]; linarith) (r := t) ⟨ht, le_rfl⟩
    simp only [Real.toNNReal_coe] at h1
    exact (sep hα b4 b1 hθ hη).trans_le h1

end IGBlueprint.Lib.N72_9FinTch
