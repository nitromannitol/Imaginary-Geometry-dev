import IGBlueprint.Lib.N79_1FolCar
import IGBlueprint.Lib.N79_1FomTxt

/-!
# Node 79.1: `FlowStep`

`Line w x T`: a line of the boundary flow of the driver `w` on `[0, T]`; it may touch the driver. `line_le`: two lines keep their order. `exists_between`: between
two lines there is one from each start between theirs (`exists_clamped`). `flowStep`: the statement. Only the two neighbours `V₀`, `V₂` are used: when the moved
force point is swallowed it goes on with the one of them which it meets. The mark `w`, its force point and the disc about it do not matter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fol

open IGBlueprint IGBlueprint.Lib.GapPath
open IGBlueprint.Lib.N79_1Fom (Flow FlowStep)

variable {w p q : ℝ → ℝ} {T x : ℝ}

/-- A line of the boundary flow which starts at `x`. -/
structure Line (w p : ℝ → ℝ) (x T : ℝ) : Prop where
  cont : Continuous p
  int : IntervalIntegrable (fun r => Real.cot ((p r - w r) / 2)) volume 0 T
  eq : ∀ t ∈ Icc 0 T, p t = x + ∫ r in (0:ℝ)..t, Real.cot ((p r - w r) / 2)
  off : ∀ᵐ r ∂volume, r ∈ Icc 0 T → p r - w r ∈ Ioo 0 (2 * π)

/-- Comparison of two integral equations. -/
theorem compare {f g F G : ℝ → ℝ} {a b : ℝ} (hT : 0 ≤ T) (hF : IntervalIntegrable F volume 0 T) (hG : IntervalIntegrable G volume 0 T)
    (hf : ∀ t ∈ Icc 0 T, f t = a + ∫ r in (0:ℝ)..t, F r) (hg : ∀ t ∈ Icc 0 T, g t = b + ∫ r in (0:ℝ)..t, G r) (hab : a ≤ b)
    (h : ∀ᵐ r ∂volume, r ∈ Icc 0 T → g r < f r → F r ≤ G r) : ∀ t ∈ Icc 0 T, f t ≤ g t := by
  have h00 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hc : ∀ {u U : ℝ → ℝ} {c : ℝ}, IntervalIntegrable U volume 0 T → (∀ t ∈ Icc 0 T, u t = c + ∫ r in (0:ℝ)..t, U r) → ContinuousOn u (Icc 0 T) := by
    intro u U c hU hu
    have h1 := intervalIntegral.continuousOn_primitive_interval' hU left_mem_uIcc
    rw [uIcc_of_le hT] at h1
    exact (continuousOn_const.add h1).congr hu
  have f0 : f 0 = a := by rw [hf 0 h00]; simp
  have g0 : g 0 = b := by rw [hg 0 h00]; simp
  refine InteractingSLE.Bessel.le_of_sub_eq_integral (hc hF hf) (hc hG hg) hF hG (by rw [f0, g0]; exact hab) (fun t ht => ?_) h
  have hs : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_sub (hF.mono_set hs) (hG.mono_set hs), hf t ht, hg t ht, f0, g0]
  ring

/-- Two lines keep their order. -/
theorem line_le {a b : ℝ} (hT : 0 ≤ T) (hp : Line w p a T) (hq : Line w q b T) (hab : a ≤ b) : ∀ t ∈ Icc 0 T, p t ≤ q t := by
  refine compare hT hp.int hq.int hp.eq hq.eq hab ?_
  filter_upwards [hp.off, hq.off] with r h1 h2 hr hlt
  exact antitoneOn_cot_half' (h2 hr) (h1 hr) (by linarith)

/-- **Between two lines** there is a line from each start between theirs. -/
theorem exists_between {a b : ℝ} (hT : 0 ≤ T) (hw : Continuous w) (hp : Line w p a T) (hq : Line w q b T) (hx : x ∈ Icc a b) :
    ∃ y : ℝ → ℝ, IntervalIntegrable (fun r => Real.cot ((y r - w r) / 2)) volume 0 T ∧
      (∀ t ∈ Icc 0 T, y t = x + ∫ r in (0:ℝ)..t, Real.cot ((y r - w r) / 2)) ∧ ∀ t ∈ Icc 0 T, y t ∈ Icc (p t) (q t) := by
  have hpq := line_le hT hp hq (hx.1.trans hx.2)
  obtain ⟨y, hi, he⟩ := exists_clamped hw hp.cont hq.cont hT x hpq hp.int hq.int hp.off hq.off
  have h1 : ∀ t ∈ Icc 0 T, p t ≤ y t := compare hT hp.int hi hp.eq he hx.1 (Eventually.of_forall fun r hr hlt => by
    unfold barF cl
    rw [max_eq_left ((min_le_left _ _).trans hlt.le)])
  have h2 : ∀ t ∈ Icc 0 T, y t ≤ q t := compare hT hi hq.int he hq.eq hx.2 (Eventually.of_forall fun r hr hlt => by
    unfold barF cl
    rw [min_eq_right hlt.le, max_eq_right (hpq r hr)])
  have h3 : ∀ r ∈ Icc 0 T, barF w p q r (y r) = Real.cot ((y r - w r) / 2) := fun r hr => by
    unfold barF; rw [cl_eq ⟨h1 r hr, h2 r hr⟩]
  have h4 : EqOn (fun r => barF w p q r (y r)) (fun r => Real.cot ((y r - w r) / 2)) (uIoc 0 T) := fun r hr => by
    rw [uIoc_of_le hT] at hr
    exact h3 r (Ioc_subset_Icc_self hr)
  refine ⟨y, hi.congr h4, fun t ht => ?_, fun t ht => ⟨h1 t ht, h2 t ht⟩⟩
  · rw [he t ht]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    exact h3 r ⟨hr.1, hr.2.trans ht.2⟩

/-- A force point is a line. -/
theorem line_of_flow {W V : Angle} {T : ℝ≥0} (hW : Continuous W) (h : Flow W V x T) :
    Line (fun r => W r.toNNReal) (fun r => V r.toNNReal) x T := by
  have hn : noCollisionTime (fun s => V s - W s) T := (h.2 T le_rfl).2.1
  have hc : Continuous fun s => V s - W s := h.1.sub hW
  have hi := GapContraction.intervalIntegrable_cot (X := fun s => V s - W s) hc hn
  refine ⟨h.1.comp continuous_real_toNNReal, hi, fun t ht => ?_, ?_⟩
  · have h1 := (h.2 t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)).2.2
    unfold cotInt at h1
    rwa [Real.coe_toNNReal _ ht.1] at h1
  · exact (ae_restrict_iff' measurableSet_Icc).1 hn.1

/-- **`FlowStep`.** -/
theorem flowStep : FlowStep := by
  intro W V V₀ V₂ w w' ε T hW _ hw' _ _ _ _ h0 h2
  have l0 := line_of_flow hW h0
  have l2 := line_of_flow hW h2
  have hT : (0:ℝ) ≤ T := T.coe_nonneg
  obtain ⟨y, hi, he, hb⟩ := exists_between (x := w') hT (hW.comp continuous_real_toNNReal) l0 l2 ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
  have hyc : ContinuousOn y (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT] at h1
    exact (continuousOn_const.add h1).congr he
  set V' : Angle := fun t => y (min (t:ℝ) T) with hV'
  have hVc : Continuous V' := hyc.comp_continuous (by fun_prop) fun t => ⟨le_min t.2 hT, min_le_right _ _⟩
  have hVy : ∀ r ∈ Icc (0:ℝ) T, V' r.toNNReal = y r := fun r hr => by
    simp only [hV']; rw [Real.coe_toNNReal _ hr.1, min_eq_left hr.2]
  have hbd : ∀ t ≤ T, V₀ t ≤ V' t ∧ V' t ≤ V₂ t := fun t ht => by
    have h1 := hb t ⟨t.2, ht⟩
    rw [← hVy t ⟨t.2, ht⟩, Real.toNNReal_coe] at h1
    exact h1
  refine ⟨V', ⟨hVc, fun t ht => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩, hbd⟩
  all_goals have ht0 : (0:ℝ) ≤ (t:ℝ) := t.coe_nonneg
  · linarith [(h0.2 t ht).1.1, (hbd t ht).1]
  · linarith [(h2.2 t ht).1.2, (hbd t ht).2]
  · obtain ⟨a1, b1, -⟩ := (h0.2 t ht).2.1
    obtain ⟨a2, -, c2⟩ := (h2.2 t ht).2.1
    have hgc : Continuous fun u : ℝ => V' u.toNNReal - W u.toNNReal := (hVc.sub hW).comp continuous_real_toNNReal
    have hle : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), (V₀ u.toNNReal - W u.toNNReal ∈ Ioo 0 (2*π) ∧ V₂ u.toNNReal - W u.toNNReal ∈ Ioo 0 (2*π)) ∧
        V₀ u.toNNReal ≤ V' u.toNNReal ∧ V' u.toNNReal ≤ V₂ u.toNNReal := by
      filter_upwards [a1, a2, ae_restrict_mem measurableSet_Icc] with u h3 h4 hu
      exact ⟨⟨h3, h4⟩, hbd _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)⟩
    have hsub : uIoc 0 (t:ℝ) ⊆ Icc 0 (t:ℝ) := by rw [uIoc_of_le ht0]; exact Ioc_subset_Icc_self
    refine ⟨?_, b1.mono_fun (hgc.measurable.inv.aestronglyMeasurable) ?_, c2.mono_fun ((continuous_const.sub hgc).measurable.inv.aestronglyMeasurable) ?_⟩
    · filter_upwards [hle] with u h5
      exact ⟨by linarith [h5.1.1.1, h5.2.1], by linarith [h5.1.2.2, h5.2.2]⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle] with u h5
      have h6 := h5.1.1.1
      have h7 := h5.2.1
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (inv_nonneg.2 h6.le)]
      exact inv_anti₀ h6 (by linarith)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle] with u h5
      have h6 := h5.1.2.2
      have h7 := h5.2.2
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_anti₀ (by linarith) (by linarith)
  · have h1 := he t ⟨t.2, ht⟩
    rw [← hVy t ⟨t.2, ht⟩, Real.toNNReal_coe] at h1
    rw [h1]
    unfold cotInt
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht0] at hr
    show _ = Real.cot ((V' r.toNNReal - W r.toNNReal) / 2)
    rw [hVy r ⟨hr.1, hr.2.trans ht⟩]
    rfl

end IGBlueprint.Lib.N79_1Fol
