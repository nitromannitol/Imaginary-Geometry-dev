import IGBlueprint.Lib.N37_4FinBnl

/-!
# Node 37.4: positions on the two banks

`ck s`, `ik s`: the increasing change between positive positions and times after the time of `s`. `Cht e T s₀ t₀ Y`: the boundary points `Y p` of
the cover at the time `T`: the positive positions are on the left bank and the negative positions on the right bank. `exists_cht`: they exist
at a fresh time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin
  IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis)

variable {e : PlaneRay} {T s₀ t₀ s p q r : ℝ}

/-- The position of a time. -/
def ik (s r : ℝ) : ℝ := if s = 0 then Real.exp r else r - lt s

/-- The time of a position. -/
def ck (s p : ℝ) : ℝ := if s = 0 then Real.log p else p + lt s

theorem ck_low (hp : 0 < p) (h : 0 < s) : lt s < ck s p := by
  unfold ck; rw [ite_eq_right h.ne']; linarith

theorem ck_mono (s : ℝ) : StrictMonoOn (ck s) (Ioi 0) := by
  intro p hp q hq h
  unfold ck; split_ifs
  · exact Real.log_lt_log hp h
  · linarith

theorem ik_mono (s : ℝ) : StrictMono (ik s) := by
  intro p q h
  unfold ik; split_ifs
  · exact Real.exp_lt_exp.2 h
  · linarith

theorem ik_pos (hs : 0 ≤ s) (h : 0 < s → lt s < r) : 0 < ik s r := by
  unfold ik; split_ifs with h0
  · exact Real.exp_pos r
  · exact sub_pos.2 (h (hs.lt_of_ne (Ne.symm h0)))

theorem ck_ik (s r : ℝ) : ck s (ik s r) = r := by
  unfold ck ik; split_ifs
  · exact Real.log_exp r
  · ring

theorem ck_lt_iff (hp : 0 < p) : ck s p < T ↔ p < ik s T := by
  unfold ck ik; split_ifs
  · exact Real.log_lt_iff_lt_exp hp
  · exact lt_sub_iff_add_lt.symm

theorem ck_cont (s : ℝ) (hp : 0 < p) : ContinuousAt (ck s) p := by
  unfold ck; split_ifs
  · exact Real.continuousAt_log hp.ne'
  · fun_prop

/-- The positions which are drawn before the time `T`. -/
def pst (s₀ t₀ T : ℝ) : Set ℝ := Ioo (-ik t₀ T) (ik s₀ T)

/-- **The boundary points of the positions at the time `T`.** -/
structure Cht (e : PlaneRay) (T s₀ t₀ : ℝ) (Y : ℝ → ℝ) : Prop where
  k1 : 0 < ik s₀ T
  k2 : 0 < ik t₀ T
  mono : StrictMonoOn Y (pst s₀ t₀ T)
  img : Y '' pst s₀ t₀ T = Ioo (-e.U T) (-e.U T + 2 * π)
  force : Y 0 = -e.U T + (2 * π - e.X T)
  rgt : ∀ p ∈ Ioo 0 (ik s₀ T), Vis e T (Y p : ℂ) ∧ Psi e T (Y p : ℂ) = deck (-1) (e.tipLog (ck s₀ p)) ∧
    ∀ r, ck s₀ p < r → r ≤ T → e.η r ≠ e.η (ck s₀ p)
  lft : ∀ p ∈ Ioo (-ik t₀ T) 0, Vis e T (Y p : ℂ) ∧ Psi e T (Y p : ℂ) = e.tipLog (ck t₀ (-p)) ∧
    ∀ r, ck t₀ (-p) < r → r ≤ T → e.η r ≠ e.η (ck t₀ (-p))
  f0 : s₀ = 0 → e.inv T (cpt (Y 0)) = pt 0
  f1 : 0 < s₀ → Vis e T (Y 0 : ℂ) ∧ Psi e T (Y 0 : ℂ) = deck (-1) (e.tipLog (lt s₀))

theorem exists_cht (h : Ln e) (hf : ∀ u < T, e.η u ≠ e.η T) (La : Lst e T s₀ t₀) : ∃ Y, Cht e T s₀ t₀ Y := by
  obtain ⟨v, R, L, B⟩ := exists_banks h hf La
  set JR := Ioo (-e.U T) v with hJR
  set JL := Ioo v (-e.U T + 2 * π) with hJL
  have h1 : 0 < s₀ → lt s₀ < T := fun h0 => by
    obtain ⟨y, hy⟩ := exists_between B.v2
    have h2 : L y ∈ L '' JL := mem_image_of_mem _ hy
    rw [B.Li] at h2; exact (h2.1 h0).trans h2.2
  have h2 : 0 < t₀ → lt t₀ < T := fun h0 => by
    obtain ⟨y, hy⟩ := exists_between B.v1
    have h2 : R y ∈ R '' JR := mem_image_of_mem _ hy
    rw [B.Ri] at h2; exact (h2.1 h0).trans h2.2
  have k1 := ik_pos La.s0.1 h1
  have k2 := ik_pos La.t0.1 h2
  have pL : ∀ p ∈ Ioo 0 (ik s₀ T), ck s₀ p ∈ L '' JL := fun p hp => by
    rw [B.Li]; exact ⟨fun h0 => ck_low hp.1 h0, (ck_lt_iff hp.1).2 hp.2⟩
  have pR : ∀ p ∈ Ioo (-ik t₀ T) 0, ck t₀ (-p) ∈ R '' JR := fun p hp => by
    rw [B.Ri]; exact ⟨fun h0 => ck_low (by linarith [hp.2]) h0, (ck_lt_iff (by linarith [hp.2])).2 (by linarith [hp.1])⟩
  set Y : ℝ → ℝ := fun p => if p = 0 then v else if 0 < p then Function.invFunOn L JL (ck s₀ p) else Function.invFunOn R JR (ck t₀ (-p)) with hY
  have Y0 : Y 0 = v := by simp [hY]
  have YL : ∀ p ∈ Ioo 0 (ik s₀ T), Y p ∈ JL ∧ L (Y p) = ck s₀ p := fun p hp => by
    have e1 : Y p = Function.invFunOn L JL (ck s₀ p) := by simp [hY, hp.1.ne', hp.1]
    rw [e1]; exact ⟨Function.invFunOn_mem (pL p hp), Function.invFunOn_eq (pL p hp)⟩
  have YR : ∀ p ∈ Ioo (-ik t₀ T) 0, Y p ∈ JR ∧ R (Y p) = ck t₀ (-p) := fun p hp => by
    have e1 : Y p = Function.invFunOn R JR (ck t₀ (-p)) := by simp [hY, hp.2.ne, hp.2.not_gt]
    rw [e1]; exact ⟨Function.invFunOn_mem (pR p hp), Function.invFunOn_eq (pR p hp)⟩
  refine ⟨Y, k1, k2, ?_, ?_, by rw [Y0, B.vX], fun p hp => ?_, fun p hp => ?_, fun h0 => by rw [Y0]; exact B.f0 h0,
    fun h0 => by rw [Y0]; exact B.f1 h0⟩
  · intro p hp q hq hpq
    rcases lt_trichotomy p 0 with hp0 | rfl | hp0
    · have a1 := YR p ⟨hp.1, hp0⟩
      rcases lt_trichotomy q 0 with hq0 | rfl | hq0
      · have a2 := YR q ⟨hq.1, hq0⟩
        refine (B.Rm.lt_iff_gt a2.1 a1.1).1 ?_
        rw [a1.2, a2.2]
        exact ck_mono _ (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
      · rw [Y0]; exact a1.1.2
      · exact a1.1.2.trans (YL q ⟨hq0, hq.2⟩).1.1
    · rw [Y0]; exact (YL q ⟨hpq, hq.2⟩).1.1
    · have a1 := YL p ⟨hp0, hp.2⟩
      have a2 := YL q ⟨hp0.trans hpq, hq.2⟩
      refine (B.Lm.lt_iff_lt a1.1 a2.1).1 ?_
      rw [a1.2, a2.2]
      exact ck_mono _ hp0 (hp0.trans hpq) hpq
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rcases lt_trichotomy p 0 with hp0 | rfl | hp0
      · have a1 := (YR p ⟨hp.1, hp0⟩).1; exact ⟨a1.1, a1.2.trans B.v2⟩
      · rw [Y0]; exact ⟨B.v1, B.v2⟩
      · have a1 := (YL p ⟨hp0, hp.2⟩).1; exact ⟨B.v1.trans a1.1, a1.2⟩
    · rcases lt_trichotomy y v with h0 | rfl | h0
      · have hyJ : y ∈ JR := ⟨hy.1, h0⟩
        have h3 : R y ∈ R '' JR := mem_image_of_mem _ hyJ
        rw [B.Ri] at h3
        have h4 := ik_pos La.t0.1 h3.1
        have h5 : -ik t₀ (R y) ∈ Ioo (-ik t₀ T) 0 := ⟨neg_lt_neg (ik_mono _ h3.2), by linarith⟩
        have h6 := YR _ h5
        rw [neg_neg, ck_ik] at h6
        exact ⟨_, ⟨h5.1, h5.2.trans k1⟩, B.Rm.injOn h6.1 hyJ h6.2⟩
      · exact ⟨0, ⟨by linarith, k1⟩, Y0⟩
      · have hyJ : y ∈ JL := ⟨h0, hy.2⟩
        have h3 : L y ∈ L '' JL := mem_image_of_mem _ hyJ
        rw [B.Li] at h3
        have h5 : ik s₀ (L y) ∈ Ioo 0 (ik s₀ T) := ⟨ik_pos La.s0.1 h3.1, ik_mono _ h3.2⟩
        have h6 := YL _ h5
        rw [ck_ik] at h6
        exact ⟨_, ⟨by linarith [h5.1], h5.2⟩, B.Lm.injOn h6.1 hyJ h6.2⟩
  · obtain ⟨a1, a2⟩ := YL p hp
    obtain ⟨b1, b2⟩ := B.Lv _ a1
    have b3 := B.Ll _ a1
    rw [a2] at b2 b3; exact ⟨b1, b2, b3⟩
  · obtain ⟨a1, a2⟩ := YR p hp
    obtain ⟨b1, b2⟩ := B.Rv _ a1
    have b3 := B.Rl _ a1
    rw [a2] at b2 b3; exact ⟨b1, b2, b3⟩

namespace Cht
variable {Y : ℝ → ℝ} (C : Cht e T s₀ t₀ Y)
include C

theorem zero_mem : 0 ∈ pst s₀ t₀ T := ⟨by linarith [C.k2], C.k1⟩

theorem cont : ContinuousOn Y (pst s₀ t₀ T) := fun p hp => by
  refine (continuousAt_of_monotoneOn_of_image_mem_nhds C.mono.monotoneOn (isOpen_Ioo.mem_nhds hp) ?_).continuousWithinAt
  rw [C.img]; exact isOpen_Ioo.mem_nhds (C.img ▸ mem_image_of_mem _ hp)

theorem win (hp : p ∈ pst s₀ t₀ T) : Y p ∈ Ioo (-e.U T) (-e.U T + 2 * π) := C.img ▸ mem_image_of_mem _ hp

/-- A point of the window on the left bank is the point of its time. -/
theorem uniq_rgt (h : Ln e) (La : Lst e T s₀ t₀) (hp : p ∈ Ioo 0 (ik s₀ T)) {y : ℝ} (hy : y ∈ Ioo (-e.U T) (-e.U T + 2 * π))
    (hv : e.inv T (cpt y) ≠ pt 0) (hP : Psi e T (y : ℂ) = deck (-1) (e.tipLog (ck s₀ p))) : y = Y p := by
  have hF := h.fine
  rw [← C.img] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  have hpT := (ck_lt_iff hp.1).2 hp.2
  have hdi : ∀ {z w : ℂ}, deck (-1) z = deck (-1) w → z = w := fun {z w} h => by unfold deck at h; exact add_right_cancel h
  rcases lt_trichotomy q 0 with h0 | rfl | h0
  · exfalso
    have h1 := (C.lft q ⟨hq.1, h0⟩).2.1
    rw [hP] at h1
    have h2 := deck_neg_iff.1 h1
    obtain ⟨s, hs, es⟩ := N29_5Fin.exists_lt (ck s₀ p)
    obtain ⟨t, ht, et⟩ := N29_5Fin.exists_lt (ck t₀ (-q))
    have h3 := (La.max s hs t ht (by rw [es]; exact hpT.le) (by rw [et]; exact ((ck_lt_iff (by linarith)).2 (by linarith [hq.1])).le)
      (by rw [lineArc_mid hs, lineArc_mid ht, es, et, h2]; rfl)).1
    have h4 : 0 < s₀ := hs.1.trans_le h3
    have h5 := (lt_le_iff hs ⟨h4, La.s0.2⟩).2 h3
    rw [es] at h5
    exact absurd (ck_low hp.1 h4) (not_lt.2 h5)
  · exfalso
    rcases La.s0.1.eq_or_lt with h1 | h1
    · exact hv (C.f0 h1.symm)
    · rw [(C.f1 h1).2] at hP
      exact (ck_low hp.1 h1).ne (hF.line.inj (hdi hP))
  · rw [(C.rgt q ⟨h0, hq.2⟩).2.1] at hP
    rw [(ck_mono s₀).injOn h0 hp.1 (hF.line.inj (hdi hP))]

/-- A point of the window on the right bank is the point of its time. -/
theorem uniq_lft (h : Ln e) (La : Lst e T s₀ t₀) (hp : p ∈ Ioo (-ik t₀ T) 0) {y : ℝ} (hy : y ∈ Ioo (-e.U T) (-e.U T + 2 * π))
    (hv : e.inv T (cpt y) ≠ pt 0) (hP : Psi e T (y : ℂ) = e.tipLog (ck t₀ (-p))) : y = Y p := by
  have hF := h.fine
  rw [← C.img] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  have hp0 : 0 < -p := by linarith [hp.2]
  have hpT := (ck_lt_iff (s := t₀) hp0).2 (show -p < ik t₀ T by linarith [hp.1])
  rcases lt_trichotomy q 0 with h0 | rfl | h0
  · rw [(C.lft q ⟨hq.1, h0⟩).2.1] at hP
    have := (ck_mono t₀).injOn (show -q ∈ Ioi 0 from by simpa using h0) hp0 (hF.line.inj hP)
    rw [neg_injective this]
  · exfalso
    rcases La.s0.1.eq_or_lt with h1 | h1
    · exact hv (C.f0 h1.symm)
    · have ht : 0 < t₀ := lt_of_le_of_ne La.t0.1 fun h2 => h1.ne' ((La.zero_iff h).2 h2.symm)
      have h2 := La.hit
      rw [lineArc_mid ⟨h1, La.s0.2⟩, lineArc_mid ⟨ht, La.t0.2⟩, pk_injective.eq_iff] at h2
      rw [(C.f1 h1).2, h2] at hP
      have h3 : e.tipLog (lt t₀) = e.tipLog (ck t₀ (-p)) := by
        rw [← hP]; exact (deck_neg_iff.2 rfl).symm
      exact (ck_low hp0 ht).ne (hF.line.inj h3)
  · exfalso
    have h1 := (C.rgt q ⟨h0, hq.2⟩).2.1
    rw [hP] at h1
    have h2 := deck_neg_iff.1 h1.symm
    obtain ⟨s, hs, es⟩ := N29_5Fin.exists_lt (ck s₀ q)
    obtain ⟨t, ht, et⟩ := N29_5Fin.exists_lt (ck t₀ (-p))
    have h3 := (La.max s hs t ht (by rw [es]; exact ((ck_lt_iff h0).2 hq.2).le) (by rw [et]; exact hpT.le)
      (by rw [lineArc_mid hs, lineArc_mid ht, es, et, h2]; rfl)).1
    have h4 : 0 < s₀ := hs.1.trans_le h3
    have h5 := (lt_le_iff hs ⟨h4, La.s0.2⟩).2 h3
    rw [es] at h5
    exact absurd (ck_low h0 h4) (not_lt.2 h5)

end Cht
end IGBlueprint.Lib.N37_4Fin
