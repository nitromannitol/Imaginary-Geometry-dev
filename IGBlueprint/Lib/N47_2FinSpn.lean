import IGBlueprint.Lib.N28_1FinOrder
import IGBlueprint.Lib.N20_2Flow

/-!
# Node 47.2: characteristics backward in time

`back_le`: the distance of two gaps which follow the cotangent flow of one driver does not decrease backward in time.
`exists_char`: a point strictly between two forces at time `t` has a characteristic on all of `[0, t]`; backward in time
its distances to both forces do not decrease.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin GapPath WinDet

theorem back_le {P Q : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hPc : ContinuousOn P (Icc s t)) (hQc : ContinuousOn Q (Icc s t))
    (hPi : IntervalIntegrable (fun u => Real.cot (P u / 2)) volume s t)
    (hQi : IntervalIntegrable (fun u => Real.cot (Q u / 2)) volume s t)
    (hPm : ∀ᵐ u ∂volume.restrict (Icc s t), P u ∈ Ioo 0 (2 * π))
    (hQm : ∀ᵐ u ∂volume.restrict (Icc s t), Q u ∈ Ioo 0 (2 * π))
    (hd : ∀ a ∈ Icc s t, (Q t - P t) - (Q a - P a) = ∫ u in a..t, (Real.cot (Q u / 2) - Real.cot (P u / 2)))
    (h : P t < Q t) : Q t - P t ≤ Q s - P s := by
  have hmono : ∀ a ∈ Icc s t, (∀ u ∈ Icc a t, P u ≤ Q u) → Q t - P t ≤ Q a - P a := by
    intro a ha hle
    have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left ha.1
    have hsub' : uIcc a t ⊆ uIcc s t := by rw [uIcc_of_le ha.2, uIcc_of_le hst]; exact hsub
    have h1 : ∫ u in a..t, (Real.cot (Q u / 2) - Real.cot (P u / 2)) ≤ ∫ _u in a..t, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict ha.2 ((hQi.mono_set hsub').sub (hPi.mono_set hsub'))
        intervalIntegrable_const ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hPm, ae_restrict_of_ae_restrict_of_subset hsub hQm,
        ae_restrict_mem measurableSet_Icc] with u h1 h2 h3
      exact sub_nonpos.2 (cot_half_le h1 h2 (hle u h3))
    rw [← hd a ha, intervalIntegral.integral_zero] at h1
    linarith
  have hpos : ∀ a ∈ Icc s t, 0 < Q a - P a := by
    intro a ha
    by_contra! h0
    have hc : ContinuousOn (fun u : ℝ => Q (a + u) - P (a + u)) (Icc 0 (t - a)) :=
      (hQc.sub hPc).comp (continuous_const.add continuous_id).continuousOn fun u hu =>
        ⟨by linarith [hu.1, ha.1], by linarith [hu.2]⟩
    have h1 := N28_1Fin.no_separation (sub_nonneg.2 ha.2) hc (by simpa using h0) fun b hb hbp => by
      have h2 := hmono (a + b) ⟨by linarith [ha.1, hb.1], by linarith [hb.2]⟩ fun u hu => by
        have h3 := hbp (u - a) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [add_sub_cancel] at h3; linarith
      simpa using h2
    rw [add_sub_cancel] at h1
    linarith
  exact hmono s ⟨le_rfl, hst⟩ fun u hu => by linarith [hpos u hu]

/-- A characteristic of the driver `W` on `[s, t]`, inside one turn after the driver. -/
def IsChar (W : Angle) (s t : ℝ) (θ : ℝ → ℝ) : Prop := ∀ u ∈ Icc s t,
  HasDerivWithinAt θ (Real.cot ((θ u - W u.toNNReal) / 2)) (Icc s t) u ∧ θ u - W u.toNNReal ∈ Ioo 0 (2 * π)

variable {W : Angle} {s t : ℝ} {θ η : ℝ → ℝ}

theorem cont_real (hW : Continuous W) : Continuous fun u : ℝ => W u.toNNReal := hW.comp continuous_real_toNNReal

namespace IsChar

theorem cont (h : IsChar W s t θ) (hW : Continuous W) : ContinuousOn (fun u => θ u - W u.toNNReal) (Icc s t) :=
  (show ContinuousOn θ (Icc s t) from fun u hu => (h u hu).1.continuousWithinAt).sub (cont_real hW).continuousOn

theorem cot_cont (h : IsChar W s t θ) (hW : Continuous W) :
    ContinuousOn (fun u => Real.cot ((θ u - W u.toNNReal) / 2)) (Icc s t) := by
  intro u hu
  have hm := (h u hu).2
  have hs : Real.sin ((θ u - W u.toNNReal) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2])).ne'
  have hcot : ContinuousAt Real.cot ((θ u - W u.toNNReal) / 2) := by
    rw [show Real.cot = fun x => Real.cos x / Real.sin x from funext Real.cot_eq_cos_div_sin]
    exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hs
  exact ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => (θ u - W u.toNNReal) / 2) (g := Real.cot) hcot
    (((h.cont hW).div_const 2) u hu)

theorem int (h : IsChar W s t θ) (hW : Continuous W) (hst : s ≤ t) :
    IntervalIntegrable (fun u => Real.cot ((θ u - W u.toNNReal) / 2)) volume s t :=
  (h.cot_cont hW).intervalIntegrable_of_Icc hst

theorem mono (h : IsChar W s t θ) {a b : ℝ} (ha : s ≤ a) (hb : b ≤ t) : IsChar W a b θ := fun u hu =>
  have hu' : u ∈ Icc s t := ⟨ha.trans hu.1, hu.2.trans hb⟩
  ⟨(h u hu').1.mono (Icc_subset_Icc ha hb), (h u hu').2⟩

theorem integral (h : IsChar W s t θ) (hW : Continuous W) (hst : s ≤ t) :
    ∫ u in s..t, Real.cot ((θ u - W u.toNNReal) / 2) = θ t - θ s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (fun u hu => (h u hu).1.continuousWithinAt)
    (fun u hu => (h u (Ioo_subset_Icc_self hu)).1.hasDerivAt (Icc_mem_nhds hu.1 hu.2)) (h.int hW hst)

/-- Two characteristics separate backward in time. -/
theorem sep (h : IsChar W s t θ) (h' : IsChar W s t η) (hW : Continuous W) (hst : s ≤ t) (hlt : θ t < η t) :
    η t - θ t ≤ η s - θ s := by
  have := back_le hst (h.cont hW) (h'.cont hW) (h.int hW hst) (h'.int hW hst)
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (h u hu).2)
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (h' u hu).2)
    (fun a ha => by
      rw [intervalIntegral.integral_sub ((h'.mono ha.1 le_rfl).int hW ha.2) ((h.mono ha.1 le_rfl).int hW ha.2),
        (h'.mono ha.1 le_rfl).integral hW ha.2, (h.mono ha.1 le_rfl).integral hW ha.2]
      ring)
    (by linarith)
  linarith

/-- A characteristic beyond a force separates from it backward in time. -/
theorem sep_force (h : IsChar W s t θ) {P : Angle} (hP : ForceEq W P) (hW : Continuous W) (hs : 0 ≤ s) (hst : s ≤ t)
    (hlt : P t.toNNReal < θ t - W t.toNNReal) :
    θ t - W t.toNNReal - P t.toNNReal ≤ θ s - W s.toNNReal - P s.toNNReal := by
  have ht : 0 ≤ t := hs.trans hst
  exact back_le (P := fun u => P u.toNNReal) hst (hP.cont.comp continuous_real_toNNReal).continuousOn (h.cont hW) (hP.integrable hs ht) (h.int hW hst)
    (hP.ae_mem hs ht) ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (h u hu).2)
    (fun a ha => by
      have ha0 := hs.trans ha.1
      rw [intervalIntegral.integral_sub ((h.mono ha.1 le_rfl).int hW ha.2) (hP.integrable ha0 ht),
        (h.mono ha.1 le_rfl).integral hW ha.2, hP.integral ha0 ht]
      ring) hlt

/-- A characteristic before a force separates from it backward in time. -/
theorem force_sep (h : IsChar W s t θ) {P : Angle} (hP : ForceEq W P) (hW : Continuous W) (hs : 0 ≤ s) (hst : s ≤ t)
    (hlt : θ t - W t.toNNReal < P t.toNNReal) :
    P t.toNNReal - (θ t - W t.toNNReal) ≤ P s.toNNReal - (θ s - W s.toNNReal) := by
  have ht : 0 ≤ t := hs.trans hst
  exact back_le (Q := fun u => P u.toNNReal) hst (h.cont hW) (hP.cont.comp continuous_real_toNNReal).continuousOn (h.int hW hst) (hP.integrable hs ht)
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (h u hu).2) (hP.ae_mem hs ht)
    (fun a ha => by
      have ha0 := hs.trans ha.1
      rw [intervalIntegral.integral_sub (hP.integrable ha0 ht) ((h.mono ha.1 le_rfl).int hW ha.2),
        (h.mono ha.1 le_rfl).integral hW ha.2, hP.integral ha0 ht]
      ring) hlt

/-- The inverse map reads the characteristic. -/
theorem inv_eq {T : ℝ≥0} (h : IsChar W 0 T θ) (hW : Continuous W) (hg : diskGenerated W T) :
    radialInv W T (cis (θ T)) = cis (θ 0) :=
  N20_2.radialInv_cis_of_flow (cont_real hW).continuousOn hg.1 (fun u hu => (h u hu).1.congr_deriv (by
      rw [← N20_2.cot_neg]; congr 1; ring))
    fun u hu => (Real.sin_pos_of_pos_of_lt_pi (by linarith [(h u hu).2.1]) (by linarith [(h u hu).2.2])).ne'

end IsChar

/-- **A point between two forces has a characteristic back to time zero.** -/
theorem exists_char (hW : Continuous W) {P Q : Angle} (hP : ForceEq W P) (hQ : ForceEq W Q) {T : ℝ≥0} {x : ℝ}
    (h1 : W T + P T < x) (h2 : x < W T + Q T) : ∃ θ : ℝ → ℝ, θ T = x ∧ IsChar W 0 T θ := by
  have hpi := Real.pi_pos
  have hT : (0 : ℝ) ≤ T := T.2
  let g : ℝ → ℝ := fun u => W u.toNNReal
  have hg : Continuous g := cont_real hW
  have hgT : g T = W T := by simp only [g, Real.toNNReal_coe]
  let y0 := x - W T
  have hP0 := hP.mem T
  have hQ0 := hQ.mem T
  let ε := min (y0 - P T) (Q T - y0) / 2
  have hm1 := min_le_left (y0 - P T) (Q T - y0)
  have hm2 := min_le_right (y0 - P T) (Q T - y0)
  have hε : 0 < ε := half_pos (lt_min (by simp only [y0]; linarith) (by simp only [y0]; linarith))
  have hε1 : ε < y0 - P T := by simp only [ε] at hε ⊢; linarith
  have hε2 : ε < Q T - y0 := by simp only [ε] at hε ⊢; linarith
  have hεπ : ε < π := by linarith [hP0.1, hQ0.2]
  let w : ℝ → ℝ := fun r => -(g (T - r) - g T)
  have hw : Continuous w := ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const).neg
  let b : ℝ → ℝ := fun x => -gDrift 1 0 ε x
  have hb : Admissible b := by
    obtain ⟨⟨K, hK⟩, M, hM⟩ := WinDet.admissible_one hε hεπ
    exact ⟨⟨K, hK.neg⟩, M, fun y => by simpa only [b, abs_neg] using hM y⟩
  let X := pathSol b y0 w
  let U := uncSol b y0 w
  have hX0 : X 0 = y0 := by
    change uncSol b y0 w 0 + w 0 = y0
    rw [uncSol_zero hb hw]
    simp [w]
  have hXc : ContinuousOn X (Icc 0 (T : ℝ)) := continuousOn_pathSol hb hw hT
  have hU := uncSol_hasDerivWithinAt (x := y0) hb hw hT
  let Θ : ℝ → ℝ := fun u => U (T - u) + W T
  have hrel (u : ℝ) : Θ u - W u.toNNReal = X (T - u) := by
    change U (T - u) + W T - W u.toNNReal = U (T - u) + -(g (T - (T - u)) - g T)
    rw [hgT, sub_sub_cancel]
    ring
  have hΘT : Θ T = x := by
    change U (T - T) + W T = x
    rw [sub_self, show U 0 = y0 from uncSol_zero hb hw]
    simp only [y0]; ring
  have hchar : ∀ a ∈ Icc 0 (T : ℝ), (∀ r ∈ Icc 0 a, X r ∈ Icc ε (2 * π - ε)) → IsChar W (T - a) T Θ := by
    intro a ha hin u hu
    have hr : (T : ℝ) - u ∈ Icc 0 a := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := hU (T - u) ⟨hr.1, hr.2.trans ha.2⟩
    have h2 : HasDerivWithinAt (fun u : ℝ => (T : ℝ) - u) (-1) (Icc ((T : ℝ) - a) T) u :=
      ((hasDerivAt_id u).const_sub (T : ℝ)).hasDerivWithinAt
    have h3 := (h1.comp u h2 (fun c hc => ⟨by linarith [hc.2], by linarith [hc.1, ha.2]⟩)).add_const (W T)
    have h4 := hin _ hr
    refine ⟨h3.congr_deriv ?_, ?_⟩
    · change -gDrift 1 0 ε (X (T - u)) * (-1) = _
      rw [hrel, gDrift_of_mem h4]
      ring
    · rw [hrel]
      exact ⟨hε.trans_le h4.1, by linarith [h4.2]⟩
  have hall : ∀ r ∈ Icc 0 (T : ℝ), X r ∈ Ioo ε (2 * π - ε) := by
    by_contra! hno
    let S := {r ∈ Icc 0 (T : ℝ) | X r ∈ (Ioo ε (2 * π - ε))ᶜ}
    have hSc : IsCompact S := by
      have : S = Icc 0 (T : ℝ) ∩ X ⁻¹' (Ioo ε (2 * π - ε))ᶜ := rfl
      rw [this]
      exact isCompact_Icc.of_isClosed_subset (hXc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl)
        inter_subset_left
    have hSn : S.Nonempty := by obtain ⟨r, hr, h⟩ := hno; exact ⟨r, hr, h⟩
    have ha := hSc.sInf_mem hSn
    set a := sInf S
    have hbef : ∀ r ∈ Ico 0 a, X r ∈ Ioo ε (2 * π - ε) := by
      intro r hr
      by_contra h
      exact absurd (csInf_le hSc.bddBelow ⟨⟨hr.1, hr.2.le.trans ha.1.2⟩, h⟩) (not_le_of_gt hr.2)
    have ha0 : 0 < a := by
      refine lt_of_le_of_ne ha.1.1 fun h => ha.2 ?_
      rw [← h, hX0]
      exact ⟨by linarith [hP0.1], by linarith [hQ0.2]⟩
    have hin : ∀ r ∈ Icc 0 a, X r ∈ Icc ε (2 * π - ε) := by
      have hcl : closure (Ico 0 a) = Icc 0 a := closure_Ico ha0.ne
      intro r hr
      have hc : ContinuousWithinAt X (Ico 0 a) r := (hXc r ⟨hr.1, hr.2.trans ha.1.2⟩).mono fun u hu =>
        ⟨hu.1, hu.2.le.trans ha.1.2⟩
      exact closure_minimal (s := X '' Ico 0 a) (t := Icc ε (2 * π - ε))
        (by rintro _ ⟨u, hu, rfl⟩; exact Ioo_subset_Icc_self (hbef u hu)) isClosed_Icc (hc.mem_closure_image (by rw [hcl]; exact hr))
    have hch := hchar a ha.1 hin
    have hs0 : (0 : ℝ) ≤ T - a := by linarith [ha.1.2]
    have hsT : (T : ℝ) - a ≤ T := by linarith
    have e1 := hch.sep_force hP hW hs0 hsT (by rw [hΘT, Real.toNNReal_coe]; linarith)
    have e2 := hch.force_sep hQ hW hs0 hsT (by rw [hΘT, Real.toNNReal_coe]; linarith)
    rw [hrel, hrel, sub_sub_cancel, sub_self, hX0, Real.toNNReal_coe] at e1 e2
    have h3 := hP.mem ((T : ℝ) - a).toNNReal
    have h4 := hQ.mem ((T : ℝ) - a).toNNReal
    exact ha.2 ⟨by linarith [h3.1], by linarith [h4.2]⟩
  have h := hchar T ⟨hT, le_rfl⟩ fun r hr => Ioo_subset_Icc_self (hall r hr)
  rw [sub_self] at h
  exact ⟨Θ, hΘT, h⟩

end IGBlueprint.Lib.N47_2Fin
