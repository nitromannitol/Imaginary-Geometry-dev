import IGBlueprint.Lib.N64_4FinGap
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N1_3
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N59_2FinCalib

/-!
# Node 64.4: the record of the foot, from the places of the contacts (`curveStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

variable {A Z : Curve} {K : ℝ} {s e : Side}

/-! ### The reflection -/

theorem toRight_real (s : Side) (v : ℝ) : s.toRight (realPt v) = realPt (s.sign*v) := by
  cases s
  · show pt (-(star (v:ℂ))) = pt _
    congr 1; simp [Side.sign]
  · show realPt v = _; simp [Side.sign]

theorem run_toRight (s : Side) (Z : Curve) (t : ℝ) : (Z.map s.toRight).run t = s.toRight (Z.run t) := by
  rw [N1_1.map_eq_cmap (N1_1.iso_toRight s)]; exact N1_3.run_cmap _ _ _

theorem lap_sign (s : Side) (v : ℝ) : coverLap (s.sign*v) = s.sign*coverLap v := by
  unfold coverLap
  cases s
  · simp only [Side.sign]; rw [neg_one_mul, neg_one_mul, mul_neg, div_neg]
  · simp [Side.sign]

theorem orient_eq (s : Side) : ∀ e, (orient s e = s ↔ e = .right) ∧ (orient s e = s.opp ↔ e = .left) := by
  cases s <;> intro e <;> cases e <;> simp [orient, Side.select, Side.opp]

theorem sign_mul (s : Side) (x : ℝ) : s.sign*(s.sign*x) = x := by cases s <;> simp [Side.sign]

/-- **The places after the reflection.** -/
theorem Spots.mirrored (h : Spots K s (orient s e) Z) : Spots K .right e (Z.map s.toRight) := by
  have h0 := fun t => run_toRight s Z t
  have hm : ∀ v : ℝ, realPt v ∈ (Z.map s.toRight).trace ↔ realPt (s.sign*v) ∈ Z.trace := fun v => by
    constructor
    · rintro ⟨t, ht, e⟩
      refine ⟨t, ht, ?_⟩
      rw [h0] at e
      rw [← toRight_real, ← e, N1_1.toRight_invol]
    · rintro ⟨t, ht, e⟩
      refine ⟨t, ht, ?_⟩
      rw [h0, e, toRight_real, sign_mul]
  have e1 : ∀ v : ℝ, s.sign*(s.sign*v) = Side.right.sign*v := fun v => by rw [sign_mul]; simp [Side.sign]
  have e2 : ∀ v : ℝ, s.sign*coverLap (s.sign*v) = Side.right.sign*coverLap v := fun v => by rw [lap_sign, sign_mul]; simp [Side.sign]
  have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  refine ⟨⟨fun t ht t' ht' e => ?_, ?_, ?_, ?_⟩, fun v hv hvZ n hn => ?_, fun he v hv hvZ => ?_, fun he v hv hvZ => ?_, fun he => ?_,
    fun hK he v hv hvZ => ?_, fun hK he v hv hvZ => ?_⟩
  · rw [h0, h0] at e
    exact h.simple ht ht' (by rw [← N1_1.toRight_invol s (Z.run t), e, N1_1.toRight_invol])
  · show (Z.map s.toRight).run 0 = _
    rw [h0, h.toArm.run_zero]
    have := toRight_real s 0
    unfold realPt at this
    rwa [mul_zero, Complex.ofReal_zero] at this
  · show (Z.map s.toRight).run 1 = _
    rw [h0, h.toArm.run_one]; cases s <;> rfl
  · rintro _ ⟨t, ht, rfl⟩
    rw [h0]
    have := h.sub (mem_run ht)
    cases s
    · exact N3_2.mapsTo_mirror this
    · exact this
  · have h1 := h.whole _ (mul_ne_zero hs hv) ((hm v).1 hvZ)
    rw [lap_sign, hn] at h1
    cases s
    · exact h1 (-n) (by simp [Side.sign])
    · exact h1 n (by simp [Side.sign])
  · exact h.opp (((orient_eq s e).2).2 he) _ (by rw [e1]; exact hv) ((hm v).1 hvZ)
  · have := h.own (((orient_eq s e).1).2 he) _ (by rw [e1]; exact hv) ((hm v).1 hvZ)
    rwa [e2] at this
  · obtain ⟨v, h1, h2⟩ := h.hit (((orient_eq s e).1).2 he)
    refine ⟨s.sign*v, by rw [← e1, sign_mul]; exact h1, (hm _).2 (by rwa [sign_mul])⟩
  · exact h.high hK (((orient_eq s e).1).2 he) _ (by rw [e1]; exact hv) ((hm v).1 hvZ)
  · have := h.high' hK (((orient_eq s e).2).2 he) _ (by rw [e1]; exact hv) ((hm v).1 hvZ)
    rwa [e2] at this

/-! ### The first lap -/

theorem lapAt_zero : lapAt 0 = pole := by
  unfold lapAt; rw [mul_zero]; unfold realPt; rw [Complex.ofReal_zero, N59_2Fin.exchange_zero]

theorem lapAt_ne {w : ℝ} (hw : w ≠ 0) : lapAt w = realPt (-(fullTurn*w)⁻¹) := by
  have h1 : fullTurn*w ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hw
  unfold lapAt
  rw [show realPt (fullTurn*w) = pt ((fullTurn*w : ℝ):ℂ) from rfl, N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 h1)]
  show pt _ = pt _
  congr 1; push_cast; rfl

theorem lapAt_cont : Continuous lapAt := N17_2Rev.continuous_exchange.comp ((show Continuous realPt from OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop))

theorem lap_closed : IsClosed (lapAt '' Icc (-1) 0) := (isCompact_Icc.image lapAt_cont).isClosed

theorem lapAt_lap {x : ℝ} (hx : x ≠ 0) : lapAt (coverLap x) = realPt x := by
  have h0 : fullTurn ≠ 0 := Real.two_pi_pos.ne'
  have h1 : coverLap x ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero h0 hx)
  rw [lapAt_ne h1]; congr 1; unfold coverLap; field_simp

theorem lap_mem {x : ℝ} (h : realPt x ∈ lapAt '' Icc (-1) 0) : 0 < x := by
  obtain ⟨w, hw, e⟩ := h
  rcases hw.2.eq_or_lt with h1 | h1
  · rw [h1, lapAt_zero] at e; exact absurd e.symm (realPt_ne_pole x)
  · rw [lapAt_ne h1.ne] at e
    rw [← real_inj e]
    exact neg_pos.2 (inv_lt_zero.2 (mul_neg_of_pos_of_neg Real.two_pi_pos h1))

theorem lap_neg {x : ℝ} (hx : 0 < x) : coverLap x < 0 := div_neg_of_neg_of_pos (by norm_num) (mul_pos Real.two_pi_pos hx)
theorem lap_pos {x : ℝ} (hx : x < 0) : 0 < coverLap x := div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg Real.two_pi_pos hx)

theorem lap_lt {x y : ℝ} (hx : x ≠ 0) (hxy : x < y) (h : 0 < x*y) : coverLap x < coverLap y := by
  have hp := Real.two_pi_pos
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have e : coverLap y - coverLap x = (y - x)/(fullTurn*(x*y)) := by
    unfold coverLap; have : fullTurn ≠ 0 := hp.ne'; field_simp; ring
  have : 0 < (y - x)/(fullTurn*(x*y)) := div_pos (sub_pos.2 hxy) (mul_pos hp h)
  linarith

theorem firstTime_mem (Z : Curve) (S : Set Sph) : Z.firstTime S ∈ Icc (0:ℝ) 1 := N15_4Fin.ft_mem S Z

theorem firstTime_le {S : Set Sph} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : Z.run t ∈ S) : Z.firstTime S ≤ t :=
  csInf_le (N15_4Fin.ft_bdd S Z) (mem_insert_of_mem _ ⟨ht, h⟩)

theorem firstTime_run {S : Set Sph} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : Z.run t ∈ S) : Z.run (Z.firstTime S) ∈ S := by
  have h1 := N15_4Fin.rep_ft hS (c := Z) ⟨⟨t, ht⟩, by rw [← N1_2.run_eq_rep]; exact h⟩
  rwa [← N1_2.run_eq_rep] at h1

/-! ### The contacts of an arm -/

/-- A contact is a genuine point. -/
theorem Arm.contact (h : Arm A) {t : ℝ} (ht : t ∈ lapContacts A) : ∃ x : ℝ, x ≠ 0 ∧ A.run t = realPt x ∧ realPt x ∈ A.trace ∧ number A t = coverLap x := by
  have hI : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht.1
  rcases N17_2Far.frontier_half_cases ht.2 with h1 | ⟨x, h1⟩
  · exact absurd h1 (h.ne_pole ⟨ht.1.1.le, ht.1.2⟩)
  · have h1 : A.run t = realPt x := h1
    refine ⟨x, ?_, h1, h1 ▸ mem_run hI, ?_⟩
    · rintro rfl
      exact h.ne_zero ⟨ht.1.1, ht.1.2.le⟩ (h1.trans (by unfold realPt; rw [Complex.ofReal_zero]))
    · unfold number lapOf; rw [h1]; rfl

theorem Arm.mem_contacts (h : Arm A) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : A.run t = realPt x) (h0 : x ≠ 0) : t ∈ lapContacts A :=
  ⟨⟨h.pos ht hx h0, h.lt_one ht hx⟩, hx ▸ N17_2Far.pt_real_mem x⟩

/-- **The gap at a contact.** -/
theorem Arm.trueGap (h : Arm A) (hw : ∀ v : ℝ, v ≠ 0 → realPt v ∈ A.trace → ∀ n : ℤ, coverLap v ≠ n) {k : ℝ} {t : ℝ} (ht : t ∈ lapContacts A) (e : Side) :
    trueGap A k e t ((1 + ⌊number A t⌋ - e.select (1/2) 0)*period k) := by
  obtain ⟨x, h0, h1, h2, h3⟩ := h.contact ht
  have hI : (Complex.I : ℂ) ∈ H := by show (0:ℝ) < Complex.I.im; simp
  have hv : realPt x ≠ pt 0 := fun e => h0 (by have := OnePoint.coe_injective e; exact_mod_cast this)
  have hne : N59_2Fin.ex (realPt x) ≠ 1 := fun e => by
    have h5 : N59_2Fin.ex (realPt x) = Complex.exp (coverTurn (x:ℂ)) := N59_2Fin.ex_pt (Complex.ofReal_ne_zero.2 h0)
    rw [h5, coverTurn_eq h0, Complex.exp_eq_one_iff] at e
    obtain ⟨n, hn⟩ := e
    refine hw x h0 h2 n ?_
    have h6 := congrArg Complex.im hn
    simp at h6
    have hp := Real.pi_pos
    nlinarith
  refine ⟨⟨ht.2, ?_⟩, ?_, ?_⟩
  · rintro (h4 | h4)
    · exact hv (h1.symm.trans h4)
    · exact realPt_ne_pole x (h1.symm.trans h4)
  · show coverOut Complex.I (A.run t) ∈ _
    rw [h1]
    have hE : N59_2Fin.ec (x:ℂ) ≠ 1 := by
      have h5 : N59_2Fin.ex (realPt x) = N59_2Fin.ec (x:ℂ) := N59_2Fin.ex_pt (Complex.ofReal_ne_zero.2 h0)
      rwa [← h5]
    refine ⟨(N59_2Fin.cv Complex.I (x:ℂ)).re, ?_⟩
    rw [show realPt x = pt (x:ℂ) from rfl, N59_2Fin.pt_cv hI (Complex.ofReal_ne_zero.2 h0) hE]
    show pt _ = pt _
    congr 1
    exact Complex.ext (by simp) (by simp [N59_2Fin.cv_real hI h0 hE])
  · have h4 : Ioo 0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht.1.1
    filter_upwards [h4] with u hu
    rw [h3]
    rcases lt_or_gt_of_ne h0 with h5 | h5
    · exact gap_eq h ht.1 h1 (r := .left) (by simp only [Side.sign]; linarith) (hw x h0 h2) ⟨hu.1.le, hu.2⟩
    · exact gap_eq h ht.1 h1 (r := .right) (by simp only [Side.sign]; linarith) (hw x h0 h2) ⟨hu.1.le, hu.2⟩

/-- A contact is a record of its side. -/
theorem Arm.record (h : Arm A) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : A.run t = realPt x) {r : Side} (hr : 0 < r.sign*x) : A.recordAt t r := by
  refine ⟨x, hr, hx, fun p hp y hy => ?_⟩
  rcases le_or_gt (r.sign*y) 0 with h1 | h1
  · exact h1.trans_lt hr
  · exact h.order (by cases r <;> simp [Side.sign]) ⟨hp.1, hp.2.le.trans ht.2⟩ ht hp.2 hy hx h1 hr

/-- The contacts of the other side, all of them in the order of the arm. -/
theorem Arm.forward (h : Arm A) (hw : ∀ v : ℝ, v ≠ 0 → realPt v ∈ A.trace → ∀ n : ℤ, coverLap v ≠ n) {B : Set ℝ} (hB : B ⊆ lapContacts A)
    (hneg : ∀ t ∈ B, ∀ x : ℝ, A.run t = realPt x → x < 0) {k : ℝ} (hk : 0 < period k) (e : Side) :
    StrictAntiOn (number A) B ∧ ∀ t ∈ B, 0 < number A t ∧ 0 < ((1 : ℝ) + ⌊number A t⌋ - e.select (1/2) 0)*period k ∧ A.recordAt t .left ∧
      N64_4Fin.trueGap A k e t (((1 : ℝ) + ⌊number A t⌋ - e.select (1/2) 0)*period k) := by
  refine ⟨fun t ht t' ht' htt => ?_, fun t ht => ?_⟩
  · obtain ⟨x, h0, h1, h2, h3⟩ := h.contact (hB ht)
    obtain ⟨x', h0', h1', h2', h3'⟩ := h.contact (hB ht')
    have g := hneg t ht x h1
    have g' := hneg t' ht' x' h1'
    have := h.order (σ := -1) (.inr rfl) (Ioo_subset_Icc_self (hB ht).1) (Ioo_subset_Icc_self (hB ht').1) htt h1 h1' (by linarith) (by linarith)
    rw [h3, h3']
    exact lap_lt h0' (by linarith) (mul_pos_of_neg_of_neg g' g)
  · obtain ⟨x, h0, h1, h2, h3⟩ := h.contact (hB ht)
    have g := hneg t ht x h1
    have h4 : 0 < number A t := h3 ▸ lap_pos g
    have h5 : (0:ℝ) ≤ ⌊number A t⌋ := by exact_mod_cast Int.floor_nonneg.2 h4.le
    refine ⟨h4, mul_pos ?_ hk, h.record (Ioo_subset_Icc_self (hB ht).1) h1 (by simp only [Side.sign]; linarith), h.trueGap hw (hB ht) e⟩
    cases e <;> simp only [Side.select, reduceCtorEq, ite_true, ite_false] <;> linarith

/-- **All clauses but the null set.** -/
theorem curveStep : CurveStep := by
  intro d hK hS hhalf
  have hR := (hS (orient (Fusion.side d) .right)).mirrored
  have hL := (hS (orient (Fusion.side d) .left)).mirrored
  have hk : 0 < period (dual d.K) := by
    have hK0 : 0 < d.K := by linarith [hK.1]
    have h1 : 0 < dual d.K ∧ dual d.K < 4 := by
      unfold dual; exact ⟨by positivity, by rw [div_lt_iff₀ hK0]; linarith [hK.1]⟩
    exact N59_2Fin.period_pos ⟨h1.1, h1.2⟩
  set A := rootedArm d .right with hA
  set O := rootedArm d .left with hO
  have hR : Spots d.K .right .right A := hR
  have hL : Spots d.K .right .left O := hL
  have aA := hR.toArm
  have aO := hL.toArm
  -- the foot
  obtain ⟨v, hv, t₀, ht₀, hvA⟩ := hR.hit rfl
  have hv : 0 < v := by simpa [Side.sign] using hv
  have own : ∀ x : ℝ, 0 < x → realPt x ∈ A.trace → coverLap x ∈ Ioo (-1) 0 := fun x hx hxA => by
    simpa [Side.sign] using hR.own rfl x (by simpa [Side.sign] using hx) hxA
  have inD : ∀ x : ℝ, 0 < x → realPt x ∈ A.trace → realPt x ∈ lapAt '' Icc (-1) 0 := fun x hx hxA =>
    ⟨coverLap x, Ioo_subset_Icc_self (own x hx hxA), lapAt_lap hx.ne'⟩
  set q := matchTime d with hq
  have hq' : q = A.firstTime (lapAt '' Icc (-1) 0) := rfl
  have hqI : q ∈ Icc (0:ℝ) 1 := firstTime_mem _ _
  have hvD : A.run t₀ ∈ lapAt '' Icc (-1) 0 := hvA ▸ inD v hv ⟨t₀, ht₀, hvA⟩
  have hq1 : q < 1 := (firstTime_le ht₀ hvD).trans_lt (aA.lt_one ht₀ hvA)
  have hqD : A.run q ∈ lapAt '' Icc (-1) 0 := firstTime_run lap_closed ht₀ hvD
  obtain ⟨x, hxq, hx0⟩ : ∃ x : ℝ, A.run q = realPt x ∧ 0 < x := by
    obtain ⟨w, hw, e⟩ := hqD
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [lapAt_zero] at e; exact aA.ne_pole ⟨hqI.1, hq1⟩ e.symm
    rw [lapAt_ne hw0] at e
    exact ⟨_, e.symm, lap_mem ⟨w, hw, lapAt_ne hw0⟩⟩
  have hxA : realPt x ∈ A.trace := hxq ▸ mem_run hqI
  have hqC : q ∈ lapContacts A := aA.mem_contacts hqI hxq hx0.ne'
  have hqn : number A q = coverLap x := by unfold number lapOf; rw [hxq]; rfl
  have hqI' : number A q ∈ Ioo (-1) 0 := hqn ▸ own x hx0 hxA
  have hfl : ⌊number A q⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; exact hqI'.1.le, by push_cast; linarith [hqI'.2]⟩
  have posOf : ∀ t ∈ lapContacts A, number A t < 0 → ∃ y : ℝ, 0 < y ∧ A.run t = realPt y ∧ number A t = coverLap y := fun t ht hn => by
    obtain ⟨y, h0, h1, h2, h3⟩ := aA.contact ht
    refine ⟨y, ?_, h1, h3⟩
    by_contra hc
    rw [h3] at hn
    exact absurd (lap_pos (lt_of_le_of_ne (not_lt.1 hc) h0)) (not_lt.2 hn.le)
  have least : ∀ t ∈ lapContacts A, number A t < 0 → q ≤ t := fun t ht hn => by
    obtain ⟨y, h0, h1, -⟩ := posOf t ht hn
    have hI := Ioo_subset_Icc_self ht.1
    exact firstTime_le hI (h1 ▸ inD y h0 (h1 ▸ mem_run hI))
  refine ⟨hqC, hqI', hhalf, aA.record hqI hxq (by simpa [Side.sign] using hx0), ?_, ⟨⟨hqC, hqI'.2⟩, fun t ht => least t ht.1 ht.2⟩, ?_, ?_, ?_⟩
  · have := aA.trueGap (k := dual d.K) hR.whole hqC .right
    rw [hfl] at this
    simpa [Side.select] using this
  · rintro t ⟨ht, hn⟩ t' ⟨ht', hn'⟩ htt
    obtain ⟨y, h0, h1, h3⟩ := posOf t ht hn
    obtain ⟨y', h0', h1', h3'⟩ := posOf t' ht' hn'
    have := aA.order (σ := 1) (.inl rfl) (Ioo_subset_Icc_self ht.1) (Ioo_subset_Icc_self ht'.1) htt h1 h1' (by linarith) (by linarith)
    show number A t < number A t'
    rw [h3, h3']
    exact lap_lt h0.ne' (by linarith) (mul_pos h0 h0')
  · intro e
    rcases e with _ | _
    · exact aO.forward hL.whole (fun t ht => ht.1) (fun t ht y hy => by
        obtain ⟨y', h0, h1, h2, -⟩ := aO.contact ht.1
        have e1 := real_inj (hy.symm.trans h1)
        by_contra hc
        rw [e1] at hc
        exact hL.opp rfl y' (by simpa [Side.sign] using lt_of_le_of_ne (not_lt.1 hc) h0.symm) h2) hk .left
    · exact aA.forward hR.whole (fun t ht => ht.1) (fun t ht y hy => by
        obtain ⟨y', h0, h1, h2, h3⟩ := aA.contact ht.1
        have e1 := real_inj (hy.symm.trans h1)
        by_contra hc
        rw [e1] at hc
        have := least t ht.1 (h3 ▸ lap_neg (lt_of_le_of_ne (not_lt.1 hc) h0.symm))
        have h6 : t < q := ht.2
        linarith) hk .right
  · intro h6
    have hneg : ∀ t ∈ lapContacts A, number A t < 0 := fun t ht => by
      obtain ⟨y, h0, h1, h2, h3⟩ := aA.contact ht
      rw [h3]
      refine lap_neg (lt_of_le_of_ne (not_lt.1 fun hc => ?_) h0.symm)
      exact hR.high h6 rfl y (by simpa [Side.sign] using hc) h2
    refine ⟨⟨hqC, fun t ht => least t ht (hneg t ht)⟩, Subset.antisymm (fun t ht => ht.1) fun t ht => ⟨ht, hneg t ht⟩, fun t ht => ?_⟩
    obtain ⟨y, h0, h1, h2, h3⟩ := aO.contact ht
    have hy : y < 0 := lt_of_le_of_ne (not_lt.1 fun hc => hL.opp rfl y (by simpa [Side.sign] using hc) h2) h0
    rw [h3]
    simpa [Side.sign] using hL.high' h6 rfl y (by simpa [Side.sign] using hy) h2

end IGBlueprint.Lib.N64_4Fin
