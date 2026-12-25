import MoTWeld.BeadReadings
import MoTWeld.InwardFold
import MoTWeld.TranslatedArea
import MoT.S16C3B
import MoT.GEN

/-!
# A real translation of the strip: the lengths of the shores

`Good γ h` collects what is used of a bead `h`. The lengths of the shores of its strip form, for any dilation of the bead and any translation of the
strip, are its bank lengths (`read_dil`), and the centered strip field does not see a dilation (`center_dil`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Labelled

/-! ## Inward terms -/

theorem inwardTerm_trans (τ : ℝ) (g : Fld quantumStrip) (y ε : ℝ) (n j : ℕ) :
    inwardTerm (tr τ g) y ε n j = inwardTerm g (y + τ) ε n j := by
  by_cases hε : ε ∈ Ioo (0 : ℝ) 1
  · obtain ⟨φ, h1, h2⟩ := StripSum.term_test (y := y) hε n j
    obtain ⟨φ', h1', h2'⟩ := StripSum.term_test (y := y + τ) hε n j
    obtain ⟨ψ, h3, h4⟩ := tr_apply τ g φ
    rw [h2, h2', h4]
    congr 2
    ext z
    rw [h3, h1, h1']
    have e1 : StripSum.cut j (z - τ) = StripSum.cut j z := by simp [StripSum.cut]
    have e2 : Lib.N76_1CircleRead.circleKernel (StripSum.wd n) ((y : ℂ), ε) (z - τ) = Lib.N76_1CircleRead.circleKernel (StripSum.wd n) (((y + τ : ℝ) : ℂ), ε) z := by
      rw [Complex.ofReal_add]
      exact kernel_trans τ (y : ℂ) ε z
    rw [e1, e2]
  · unfold inwardTerm
    rw [ite_eq_right hε, ite_eq_right hε]

theorem inwardAverage_trans (τ : ℝ) (g : Fld quantumStrip) (y ε : ℝ) : inwardAverage (tr τ g) y ε = inwardAverage g (y + τ) ε := by
  have h : inwardInner (tr τ g) y ε = inwardInner g (y + τ) ε := by
    funext n
    unfold inwardInner
    rw [show inwardTerm (tr τ g) y ε n = inwardTerm g (y + τ) ε n from funext (inwardTerm_trans τ g y ε n)]
  unfold inwardAverage
  rw [h]

/-- `y ↦ y - τ` on the line. -/
def backR (τ : ℝ) : ℝ ≃ₜ ℝ := Homeomorph.subRight τ

theorem lengthApprox_trans (γ τ : ℝ) (g : Fld quantumStrip) (ε : ℝ) :
    stripLengthApprox γ (tr τ g) ε = (stripLengthApprox γ g ε).map (backR τ) := by
  unfold stripLengthApprox
  by_cases hε : ε ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left hε, ite_eq_left hε]
    have hm : Measurable (backR τ) := (backR τ).continuous.measurable
    have hp : MeasurePreserving (backR τ) (volume : Measure ℝ) volume := measurePreserving_sub_right volume τ
    ext S hS
    rw [Measure.map_apply hm hS]
    unfold weight
    rw [withDensity_apply _ hS, withDensity_apply _ (hm hS), ← hp.setLIntegral_comp_preimage_emb (backR τ).measurableEmbedding _ S]
    refine lintegral_congr fun y => ?_
    beta_reduce
    rw [inwardAverage_trans, show backR τ y + τ = y from sub_add_cancel y τ]
  · rw [ite_eq_right hε, ite_eq_right hε, Measure.map_zero]

theorem lengthLimit_trans {γ : ℝ} (τ : ℝ) {g : Fld quantumStrip} (hne : stripLengthLimit γ g ≠ 0) :
    stripLengthLimit γ (tr τ g) = (stripLengthLimit γ g).map (backR τ) := by
  have h := dyadicMeasure_homeo (backR τ) isOpen_univ preimage_univ hne
  unfold stripLengthLimit at h ⊢
  rw [← h]
  congr 1
  funext ε
  exact lengthApprox_trans γ τ g ε

/-- A translation of the bead moves the left shore in the other direction. -/
theorem shore_trans (τ : ℝ) (k : Fld quantumStrip) (s : Side) : stripShore (tr τ k) s = tr (s.sign * τ) (stripShore k s) := by
  cases s
  · rw [stripShore_left 1, stripShore_left 1, tr_eq 1, tr_eq 1, chg_comp 1 (Disk.conf_trans τ) conf_turn,
      chg_comp 1 conf_turn (Disk.conf_trans _)]
    congr 1
    funext z
    simp only [Function.comp_apply, Side.sign]; push_cast; ring
  · rw [stripShore_right, stripShore_right]; simp [Side.sign]

/-! ## Good beads -/

/-- The strip form of a field on `(ℍ; 0, ∞)`. -/
def st (γ : ℝ) (h : HField) : Fld quantumStrip := chg γ quantumStrip Complex.exp h

/-- What is used of a bead. -/
structure Good (γ : ℝ) (h : HField) : Prop where
  len : LengthReadings γ h
  strip : StripReadings γ (st γ h)
  shore : ∀ s, (stripLengthLimit γ (stripShore (st γ h) s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ h s
  fin : ∀ s, bankTotal γ h s < ⊤

theorem st_dil (γ : ℝ) {a : ℝ} (ha : 0 < a) (h : HField) : st γ (chg γ hWin (mulChart a) h) = tr (Real.log a) (st γ h) := by
  unfold st
  rw [chg_comp γ (conf_mul_half ha) conf_exp, tr_eq γ, chg_comp γ conf_exp (Disk.conf_trans _)]
  congr 1
  funext z
  simp only [Function.comp_apply, mulChart]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha, mul_comm]

/-- Total lengths do not see a dilation. -/
theorem total_dil {γ : ℝ} {h : HField} (H : LengthReadings γ h) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankTotal γ (chg γ hWin (mulChart a) h) s = bankTotal γ h s := by
  rw [bankTotal, S16C3B.bankLen_dil H ha s, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ]; rfl

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- **The reading of a shore**, for any dilation `a` of a good bead and any translation `τ` of its strip. -/
theorem read_dil {γ : ℝ} {h : HField} (H : Good γ h) {a : ℝ} (ha : 0 < a) (τ : ℝ) (s : Side) :
    (stripLengthLimit γ (stripShore (tr τ (st γ (chg γ hWin (mulChart a) h))) s)).map (fun y => Real.exp (τ + s.sign * y)) =
      bankLen γ (chg γ hWin (mulChart a) h) s := by
  have hne : stripLengthLimit γ (stripShore (st γ h) s) ≠ 0 := fun h0 => by
    have := (H.strip.2.2.2.2 s).2.2.2.1
    rw [h0] at this
    exact lt_irrefl _ this
  have m1 : Measurable fun y : ℝ => Real.exp (τ + s.sign * y) := by fun_prop
  have m2 : Measurable fun y : ℝ => Real.exp (s.sign * y) := by fun_prop
  rw [st_dil γ ha, tr_tr, shore_trans, lengthLimit_trans _ hne, S16C3B.bankLen_dil H.len ha s, ← H.shore s,
    Measure.map_map m1 (backR _).continuous.measurable, Measure.map_map (measurable_const_mul _) m2]
  congr 1
  funext y
  show Real.exp (τ + s.sign * (y - s.sign * (Real.log a + τ))) = a⁻¹ * Real.exp (s.sign * y)
  rw [show τ + s.sign * (y - s.sign * (Real.log a + τ)) = -Real.log a + s.sign * y by linear_combination (-(Real.log a) - τ) * sign_sq s,
    Real.exp_add, Real.exp_neg, Real.exp_log ha]

/-- **The centered strip field does not see a dilation.** -/
theorem center_dil {γ : ℝ} {h : HField} (H : Good γ h) {a : ℝ} (ha : 0 < a) :
    centerDiskAtMedian γ (st γ (chg γ hWin (mulChart a) h)) = centerDiskAtMedian γ (st γ h) := by
  rw [st_dil γ ha]
  exact center_trans _ H.strip.2.2.2.1

theorem centered_dil {γ : ℝ} {h : HField} (H : Good γ h) {a : ℝ} (ha : 0 < a) :
    centeredStrip γ (centerDiskAtMedian γ (st γ (chg γ hWin (mulChart a) h))) := by
  rw [center_dil H ha]
  exact centered_center H.strip.2.1 H.strip.2.2.2.1

/-- **Almost every bead of the wedge is good.** -/
theorem ae_good {γ W : ℝ} (h : Rng γ W) :
    ∀ᵐ r ∂thinRaw γ W, ∀ i l f, r i = some (l, f) → Good γ f := by
  have hW : ¬ γ ^ 2 / 2 ≤ W := not_le.2 h.2.2
  have e : rawWedge γ W = thinRaw γ W := by unfold rawWedge; rw [ite_eq_right hW]
  have h1 := MoT.GEN.ae_wedge_area_length h.1 h.2.1
  rw [e] at h1
  have h2 : ∀ᵐ r ∂thinRaw γ W, ∀ i l f, r i = some (l, f) →
      StripReadings γ (st γ f) ∧ ∀ s, (stripLengthLimit γ (stripShore (st γ f) s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ f s := by
    rw [← e]
    exact MoT.GEN.ae_wedge h.1 (fun h' => absurd h' hW) fun c hc => (Readings.beadReadings γ h.1 c hc).mono fun f hf => ⟨hf.1, hf.2.1⟩
  filter_upwards [h1, h2, MoT.GEN.ae_thin h.1 h.2.1 h.2.2] with r a b c i l f hi
  refine ⟨(a i l f hi).2.1, (b i l f hi).1, (b i l f hi).2, fun s => ?_⟩
  have := ((c.1 i (by rw [hi]; rfl)).2.2 s).2
  rwa [S16C3B.fieldAt_eq hi] at this

end MoT.Weld.Labelled
