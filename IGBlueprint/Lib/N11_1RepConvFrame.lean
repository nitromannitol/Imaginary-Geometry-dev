import IGBlueprint.Lib.N11_1RepConvLift
import IGBlueprint.Lib.N11_1RepConvCut
import IGBlueprint.Lib.N7_3FinExt
import IGBlueprint.Lib.N16_1FinBank
import IGBlueprint.Lib.N42_1FinFine

/-! # Node 11.1, `Conv`, part (1): the limit maps of a component -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap swallowTime)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {w : Word} {a : Stage} {T : ℝ≥0∞}

/-- The trace of a stage continues to a trace of the frozen driving function for all times. -/
theorem global_trace (h : Fine w a) : ∃ η : ℝ → ℂ, IsLoewnerTrace a.toDrive.realDriver η ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → η t = a.η t) ∧ (a.life = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) := by
  rcases eq_or_ne a.life ⊤ with hl | hl
  · refine ⟨fun s => a.η s.toNNReal, isLoewnerTrace_of_isGeneratingTrace (hl ▸ h.traced.generated.1), fun t _ => by
      simp only [Real.toNNReal_coe], fun _ => ?_⟩
    exact (N2_8Transfer.tendsto_norm_of_pole (h.traced.generated.2.2.2 hl)).comp tendsto_real_toNNReal_atTop
  · obtain ⟨S, hS⟩ := (⟨_, ENNReal.coe_toNNReal hl⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = a.life)
    obtain ⟨η, h1, h2⟩ := N7_3Fin.exists_ext w h.traced.frozen.1 h.traced.zero h.traced.generated hS.symm
      (fun t ht => by
        have h4 := h.traced.frozen.2.2.2 t (hS ▸ ENNReal.coe_le_coe.2 ht)
        rw [← hS, ENNReal.toNNReal_coe] at h4
        exact h4.1)
    refine ⟨fun s => η s.toNNReal, N16_1Fin.good_trace h2.good, fun t ht => ?_, fun h3 => absurd h3 hl⟩
    simp only [Real.toNNReal_coe]
    exact h1 t (by rw [← hS] at ht; exact ENNReal.coe_le_coe.1 ht)

theorem frames : Frames := by
  intro w a T hw ha hT hTl z hz
  obtain ⟨η, h1, h2, h3⟩ := global_trace ha
  have hW : Continuous a.toDrive.realDriver := ha.traced.frozen.1.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero]; exact ha.traced.zero
  have hoff : off (cutE a T) = offT η T := by
    ext y
    rw [mem_off ha hTl]
    refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
    rw [h2 t (ht.trans hTl)]
  rw [hoff] at hz
  set τ := min T (swallowTime a.toDrive.realDriver z) with hτ
  have hnot : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := fun s hs =>
    ⟨hz.1, fun h => by
      have := h.2
      rw [ENNReal.ofReal_coe_nnreal] at this
      exact absurd (hs.trans_le (min_le_right _ _)) (not_lt.2 this)⟩
  have hsw : 0 < swallowTime a.toDrive.realDriver z := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h4 : z ∈ fwdHull a.toDrive.realDriver 0 := ⟨hz.1, by rw [e]; exact zero_le⟩
    rwa [QuantumZipper.RS.fwdHull_zero_eq_empty hW] at h4
  have hrun : Run a.toDrive.realDriver η τ z := by
    refine ⟨hW, h0, h1, lt_min hT hsw, hnot, ?_⟩
    rcases eq_or_ne τ ⊤ with h4 | h4
    · exact Or.inl ⟨h4, h3 (top_unique ((h4.symm.le.trans (min_le_left _ _)).trans hTl))⟩
    · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h4⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
      exact Or.inr ⟨t, ht.symm, hz.2 t (ht.trans_le (min_le_left _ _))⟩
  have hends : Ends a.toDrive.realDriver τ T z := by
    refine ⟨min_le_left _ _, ?_⟩
    rcases min_choice T (swallowTime a.toDrive.realDriver z) with h4 | h4
    · exact Or.inl h4
    · rcases eq_or_ne τ ⊤ with h5 | h5
      · exact Or.inl (h5.trans (top_unique (h5.symm.le.trans (min_le_left _ _))).symm)
      · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h5⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
        refine Or.inr ⟨t, ht.symm, hz.1, ?_⟩
        rw [ENNReal.ofReal_coe_nnreal, ht, hτ, h4]
  have hop : IsOpen (offT η T) := hoff ▸ isOpen_off _
  obtain ⟨Y, v, c, hc, hY1, hY2, hY3⟩ := hrun.lim_map hends hz hop
  have hal : ∀ y ∈ connectedComponentIn (offT η T) z, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ →
      y ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := fun y hy s hs => comp_not_swallowed hrun hends.le hz hy hs
  obtain ⟨l, hl1, hl2, hl3⟩ := hrun.lim_arg hop.connectedComponentIn hal hc hY1 hY2.injOn hY3
  refine ⟨τ, Y, l, v, c, ?_⟩
  rw [hoff]
  refine ⟨⟨hrun.pos, hends.le, fun s hs => Set.disjoint_left.2 fun y hy h => (hal y hy s hs).2 h, ?_⟩,
    ⟨hY1, hY2, ⟨hl1, hl2⟩, (tail_lt τ).mono hc, hY3, hl3⟩, ?_⟩
  · rcases hends.last with h4 | ⟨t, h4, -⟩
    · exact Or.inl h4
    · refine (eq_or_ne τ T).imp id fun h5 => ⟨t, h4, fun y hy => ?_⟩
      exact ((hrun.comp hends hz hy).2.last.resolve_left h5).elim fun t' ht' => by
        have : t' = t := ENNReal.coe_injective (ht'.1.symm.trans h4)
        exact this ▸ ht'.2
  · have hlife : ∀ᶠ s : ℝ≥0 in tail τ, (s : ℝ≥0∞) < a.life := (tail_lt τ).mono fun s hs => hs.trans_le (hends.le.trans hTl)
    refine ⟨hrun.tip, fun i => ?_, fun j => ?_⟩
    · obtain ⟨φ, hφ⟩ := hrun.left (-w.xL i)
      refine ⟨φ, hφ.congr' ?_⟩
      filter_upwards [hlife] with s hs
      have h4 := N42_1Fin.left_img ha.traced.frozen.1 ha.traced.transports hs i
      have h5 : -a.toDrive.realDriver s ≤ rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s :=
        (Sec5.Aux61Cpt.le_rightImg_zero hW.neg s.coe_nonneg).trans (rightImg_mono_index hW.neg s.coe_nonneg (neg_nonneg.2 (hw.1.2.1 i)))
      have h6 : a.toDrive.realDriver s = a.W s := by simp [Drive.realDriver]
      rw [min_eq_right (by rw [h4, ← h6]; linarith), h4, ← h6]
      rfl
    · obtain ⟨φ, hφ⟩ := hrun.right (w.xR j)
      refine ⟨φ, hφ.congr' ?_⟩
      filter_upwards [hlife] with s hs
      have h4 := N42_1Fin.right_img ha.traced.frozen.1 ha.traced.zero ha.traced.transports hs j
      have h5 : a.toDrive.realDriver s ≤ rightImg a.toDrive.realDriver (w.xR j) s :=
        (Sec5.Aux61Cpt.le_rightImg_zero hW s.coe_nonneg).trans (rightImg_mono_index hW s.coe_nonneg (hw.1.2.2.2 j))
      have h6 : a.toDrive.realDriver s = a.W s := by simp [Drive.realDriver]
      rw [max_eq_right (by rw [h4, ← h6]; linarith), h4, ← h6]
      rfl

end IGBlueprint.Lib.N11_1Rep
