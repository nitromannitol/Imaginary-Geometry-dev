import IGBlueprint.Lib.N49_3FinFlo
import IGBlueprint.Lib.N38_3FinAlive
import IGBlueprint.Lib.N20_1Forward

/-!
# Node 49.3: the two extreme marks of the radial flow

`mergeStep`, `endStep`, `openStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {W P Q : Angle}

theorem coe_le_of {t : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2

/-- A mark is a line of the boundary flow. -/
theorem flow_of_mark (hW : Continuous W) (hP : Continuous P) (hnc : ∀ t, noCollisionTime (fun s => P s - W s) t)
    (he : ∀ t, P t = P 0 + cotInt (fun s => P s - W s) t) (t : ℝ≥0) :
    Flow (fun r => W r.toNNReal) (fun r => P r.toNNReal) t := by
  have hc : Continuous fun s => P s - W s := hP.sub hW
  have hi := GapContraction.intervalIntegrable_cot (X := fun s => P s - W s) hc (hnc t)
  refine ⟨(hP.comp continuous_real_toNNReal).continuousOn, hi, fun s hs => ?_, ?_⟩
  · have := he s.toNNReal
    unfold cotInt at this
    rw [Real.coe_toNNReal _ hs.1] at this
    rw [this, Real.toNNReal_zero]
  · exact (ae_restrict_iff' measurableSet_Icc).1 (hnc t).1

theorem Marks2.flowP (h : Marks2 W P Q) (hW : Continuous W) (t : ℝ≥0) :
    Flow (fun r => W r.toNNReal) (fun r => P r.toNNReal) t := flow_of_mark hW h.contP h.ncP h.eqP t

theorem Marks2.flowQ (h : Marks2 W P Q) (hW : Continuous W) (t : ℝ≥0) :
    Flow (fun r => W r.toNNReal) (fun r => Q r.toNNReal) t := flow_of_mark hW h.contQ h.ncQ h.eqQ t

/-- The first time at which two continuous functions agree. -/
theorem exists_first {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t))
    (h0 : f 0 < g 0) (h1 : g t ≤ f t) : ∃ s ∈ Ioc 0 t, f s = g s ∧ ∀ r ∈ Ico 0 s, f r < g r := by
  set S := Icc 0 t ∩ (fun r => f r - g r) ⁻¹' Ici 0 with hS
  have hcl : IsClosed S := (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by show 0 ≤ f t - g t; linarith⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hm := hcl.csInf_mem hne hbdd
  set s := sInf S with hs
  have h2 : 0 ≤ f s - g s := hm.2
  have hlt : ∀ r ∈ Ico 0 s, f r < g r := fun r hr => by
    by_contra h3
    exact absurd (csInf_le hbdd (show r ∈ S from ⟨⟨hr.1, hr.2.le.trans hm.1.2⟩, by show 0 ≤ f r - g r; linarith [not_lt.1 h3]⟩))
      (not_le.2 hr.2)
  have hs0 : 0 < s := lt_of_le_of_ne hm.1.1 fun h => by rw [← h] at h2; linarith
  refine ⟨s, ⟨hs0, hm.1.2⟩, ?_, hlt⟩
  by_contra h3
  have h4 : 0 < f s - g s := lt_of_le_of_ne h2 fun h => h3 (by linarith)
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hm.1.2
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs0.le ((hf.sub hg).mono hsub) (show (0 : ℝ) ∈ Icc (f 0 - g 0) (f s - g s) from
    ⟨by linarith, h4.le⟩)
  have hr0' : f r - g r = 0 := hr0
  rcases hr.2.eq_or_lt with h5 | h5
  · rw [h5] at hr0'; linarith
  · linarith [hlt r ⟨hr.1, h5⟩]

theorem mergeStep : MergeStep := by
  intro W P Q hW h t ht
  have hpi := Real.pi_pos
  obtain ⟨s, hs, he, hlt⟩ := exists_first (f := fun r => P r.toNNReal) (g := fun r => Q r.toNNReal) t.coe_nonneg (h.flowP hW t).cont
    (h.flowQ hW t).cont (by simp only [Real.toNNReal_zero, h.startP, h.startQ]; linarith) (by simp only [Real.toNNReal_coe]; exact ht.ge)
  have hsm : s ∈ Icc 0 (t : ℝ) := Ioc_subset_Icc_self hs
  refine ⟨s.toNNReal, coe_le_of hsm, he, ?_⟩
  have h1 := no_meet (hW.comp continuous_real_toNNReal).continuousOn ((h.flowP hW t).mono hsm) ((h.flowQ hW t).mono hsm) hs.1
    (fun r hr => (hlt r hr).ne) he
  have h2 := h.low s.toNNReal
  have h3 := (h.le s.toNNReal).trans (h.high s.toNNReal)
  by_contra h4
  rw [not_or] at h4
  exact h1 ⟨by show 0 < P s.toNNReal - W s.toNNReal; exact sub_pos.2 (lt_of_le_of_ne h2 (Ne.symm h4.1)),
    by show P s.toNNReal - W s.toNNReal < 2 * π; linarith [lt_of_le_of_ne h3 h4.2]⟩

/-- The gap of a line which keeps off the driver stays on one sheet. -/
theorem gap_sheet {g : ℝ → ℝ} {t : ℝ} (hg : ContinuousOn g (Icc 0 t)) (h0 : g 0 ∈ Ioo 0 (2 * π))
    (hne : ∀ r ∈ Icc 0 t, Real.sin (g r / 2) ≠ 0) : ∀ r ∈ Icc 0 t, g r ∈ Ioo 0 (2 * π) := fun r hr => by
  have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
  constructor
  · by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hr.1 (hg.mono hsub) ⟨h, h0.1.le⟩
    exact hne x (hsub hx) (by rw [he]; simp)
  · by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hr.1 (hg.mono hsub) ⟨h0.2.le, h⟩
    exact hne x (hsub hx) (by rw [he, mul_div_cancel_left₀ _ (two_ne_zero)]; exact Real.sin_pi)

theorem endStep : EndStep := by
  intro W P Q hA h t ht a hfree
  have hpi := Real.pi_pos
  have hW := hA.cont
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  have hL := N38_3Fin.alive_of_closure hA hfree.1 hfree.2
  -- the angle on the first sheet
  obtain ⟨θ, h0, hd, hs⟩ := hL.shift (-⌊(a - W 0) / (2 * π)⌋)
  set k := ⌊(a - W 0) / (2 * π)⌋ with hk
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, t.coe_nonneg⟩
  have hθc : ContinuousOn θ (Icc 0 (t : ℝ)) := fun r hr => (hd r hr).continuousWithinAt
  have hs0 := hs 0 h0m
  rw [Real.toNNReal_zero] at hs0
  have hin0 : θ 0 - W 0 ∈ Ioo 0 (2 * π) := by
    have h1 := Int.floor_le ((a - W 0) / (2 * π))
    have h2 := Int.lt_floor_add_one ((a - W 0) / (2 * π))
    rw [← hk, le_div_iff₀ (by positivity)] at h1
    rw [← hk, div_lt_iff₀ (by positivity)] at h2
    have h3 : θ 0 - W 0 = a - W 0 - 2 * π * k := by rw [h0]; push_cast; ring
    refine ⟨lt_of_le_of_ne (by rw [h3]; linarith) fun h4 => hs0 (by rw [← h4]; simp), by rw [h3]; linarith⟩
  have hin := gap_sheet (g := fun r => θ r - W r.toNNReal) (hθc.sub hw.continuousOn) (by simpa using hin0) hs
  have hθ := flow_of_deriv t.coe_nonneg hw.continuousOn hd hin
  have hP := h.flowP hW t
  have hQ := h.flowQ hW t
  have htm : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  have key1 : P t < θ t := by
    by_contra hcon
    obtain ⟨s, hs1, he, hlt⟩ := exists_first (f := fun r => P r.toNNReal) (g := θ) t.coe_nonneg hP.cont hθc
      (by simp only [Real.toNNReal_zero, h.startP]; linarith [hin0.1]) (by simp only [Real.toNNReal_coe]; exact not_lt.1 hcon)
    have hsm : s ∈ Icc 0 (t : ℝ) := Ioc_subset_Icc_self hs1
    refine no_meet hw.continuousOn (hP.mono hsm) (hθ.mono hsm) hs1.1 (fun r hr => (hlt r hr).ne) he ?_
    show P (Real.toNNReal s) - W (Real.toNNReal s) ∈ Ioo 0 (2 * π)
    rw [show P (Real.toNNReal s) = θ s from he]; exact hin s hsm
  have key2 : θ t < Q t := by
    by_contra hcon
    obtain ⟨s, hs1, he, hlt⟩ := exists_first (f := θ) (g := fun r => Q r.toNNReal) t.coe_nonneg hθc hQ.cont
      (by simp only [Real.toNNReal_zero, h.startQ]; linarith [hin0.2]) (by simp only [Real.toNNReal_coe]; exact not_lt.1 hcon)
    have hsm : s ∈ Icc 0 (t : ℝ) := Ioc_subset_Icc_self hs1
    exact no_meet hw.continuousOn (hθ.mono hsm) (hQ.mono hsm) hs1.1 (fun r hr => (hlt r hr).ne) he (hin s hsm)
  rw [ht] at key1
  exact lt_asymm key1 key2

theorem openStep : OpenStep := by
  intro W P Q hA h t ht
  have hW := hA.cont
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨θ, ε, hε, hd, hg⟩ := between t.coe_nonneg hw (h.flowP hW t) (h.flowQ hW t) (fun r _ => h.low _) (fun r _ => h.high _)
    (by simp only [Real.toNNReal_coe]; exact ht)
  have hsin : ∀ r ∈ Icc (0 : ℝ) t, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := fun r hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hg r hr).1, hε.1]) (by linarith [(hg r hr).2, hε.1])).ne'
  refine ⟨θ 0, fun s hs he => ?_, ?_⟩
  · -- the access to the point is unique
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs)
    have h1 := N20_1J.circle_traj (W := W) (T := s) (fun r hr => (hd r (hsub hr)).mono hsub) (fun r hr => hsin r (hsub hr))
    have hκ : 0 < 2 * Real.sin (ε / 2) := by
      have := Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1) (by linarith [hε.2, Real.pi_pos]); positivity
    have h2 := N20_1.eq_terminal_of_radialInv_eq hW (hA.gen0 s).1 h1 hκ (fun r hr => by
      rw [cis_mul_cis, ← sub_eq_add_neg]; exact N20_1J.sep_of_gap hε.1 (hg r (hsub hr))) (RadSew.mem_closure_D_cis (W s)) he
    have hsm : (s : ℝ) ∈ Icc (0 : ℝ) t := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
    have h3 := N20_1J.sep_of_gap hε.1 (hg s hsm)
    have h4 : cis (θ s - W (s : ℝ).toNNReal) = 1 := by
      rw [Real.toNNReal_coe, sub_eq_add_neg, ← cis_mul_cis, ← h2, cis_mul_cis, add_neg_cancel]; simp [cis]
    rw [h4, sub_self, norm_zero] at h3
    linarith
  · have h1 := (N20_1J.inv_circle hw.continuousOn hd hε.1 hε.2 hg).2
    rw [← h1]
    have h2 := (hA.gen0 t).1 (cis (θ t)) (RadSew.mem_closure_D_cis _)
    exact closure_mono (hA.gen0 t).2.2.1.mapsTo.image_subset (h2.mono subset_closure |>.mem_closure_image (RadSew.mem_closure_D_cis _))

end IGBlueprint.Lib.N49_3Fin
