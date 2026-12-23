import IGBlueprint.Lib.N7_4FinYCC
import IGBlueprint.Lib.N10_8FinStp
import IGBlueprint.Lib.N2_8Four

/-!
# Node 7.4: the data of a pair after the second line has run up to a closed set

`cut_state`: after the second line has run up to a time at which it has not met the ray `s.opp`, the word of the
first line and the launch point of the second one are again the data of a pair, away from the origin.
`y_state`: this holds almost surely at the first visit of a closed set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_ne sign_opp sign_sq)
open IGBlueprint.Lib.N8_4Fin (ss)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {F : Set Sph}

/-- The heights of the first line after the cut, on the side opposite to `s`. -/
theorem cut_heights (hk : 0 < k) {b : Stage} {T : ℝ≥0} (hrw : b.reword (oword k s w e) T =
      N7_3Fin.pushed (oword k s w e) b.toDrive.realDriver T) {A : ℝ ≃o ℝ} (hA : Iso s.opp b T A) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ q, 0 < q → q ∉ S →
      (∀ r, 0 < r → q = A r → (b.reword (oword k s w e) T).heights k (s.opp.sign * q) + -hh k s =
        w.heights k (s.opp.sign * r + e)) ∧
      (q < A 0 → (b.reword (oword k s w e) T).heights k (s.opp.sign * q) + -hh k s =
        s.sign * lam k * (1 + avoid k)) := by
  obtain ⟨S, hS, h1⟩ := op_heights hA (v := oword k s w e) (N5_2.word_ordered _ _ _ _) k
  obtain ⟨S', hS', h2⟩ := oword_heights hk s w e
  have hfin1 : {q : ℝ | s.opp.sign * q ∈ S}.Finite :=
    hS.preimage (mul_right_injective₀ (sign_ne s.opp)).injOn
  have hfin2 : (A '' {r : ℝ | s.opp.sign * r ∈ S'}).Finite :=
    (hS'.preimage (mul_right_injective₀ (sign_ne s.opp)).injOn).image _
  refine ⟨_, hfin1.union hfin2, fun q hq hqS => ?_⟩
  rw [mem_union, not_or] at hqS
  rw [hrw]
  refine ⟨fun r hr he => ?_, fun hlt => ?_⟩
  · rw [(h1 q hq hqS.1).1 r hr he, h2 _ fun hm => hqS.2 ⟨r, hm, he.symm⟩]
    ring
  · rw [(h1 q hq hqS.1).2 hlt, sign_opp]
    have := bank_height (s := s) hk
    linarith

/-- **The data of a pair after a cut of the second line.** -/
theorem cut_state (hk : ordinary k) (he : 0 ≤ s.sign * e) (h : St k s w e) {b : Stage} {T : ℝ≥0}
    (hrw : b.reword (oword k s w e) T = N7_3Fin.pushed (oword k s w e) b.toDrive.realDriver T)
    (hrdy : (b.reword (oword k s w e) T).ready) {A : ℝ ≃o ℝ} (hA : Iso s.opp b T A) :
    0 < s.sign * yE s e b T ∧ St k s (yW k s w e b T) (yE s e b T) := by
  obtain ⟨S, hS, hH⟩ := cut_heights (s := s) (w := w) (e := e) hk.1 hrw hA
  set H := (b.reword (oword k s w e) T).heights k with hHd
  set r₀ := s.sign * e with hr0
  have hopp : s.opp.sign = -s.sign := sign_opp s
  have hyE : yE s e b T = s.sign * A r₀ := by
    have h1 : s.opp.sign * r₀ = -e := by rw [hopp, hr0, neg_mul, ss]
    have h2 := hA.loc r₀ he
    rw [h1] at h2
    unfold yE
    rw [h2, hopp]; ring
  have hA0 : A 0 ≤ A r₀ := A.monotone he
  have hpos : 0 < s.sign * yE s e b T := by rw [hyE, ss]; exact hA.pos.trans_le hA0
  have hStp : Stp fun y => H y + -hh k s := (stp_heights k _).add _
  have hlam := lam_pos hk.1
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hav' : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have hnear : ∀ d : Side, ∀ᶠ z in 𝓝[>] (0 : ℝ), w.heights k (d.sign * z) = d.sign * lam k * (1 + w.cum d 0) := by
    intro d
    have h1 := near_word hk.1 (stp_heights k w) 0 d le_rfl
    rw [← can_eq, h.can] at h1
    simpa only [add_zero] using h1
  have ho : -yE s e b T = s.opp.sign * A r₀ := by rw [hyE, hopp]; ring
  -- the inverse images of the points near the launch
  have hcont : ∀ d : Side, Tendsto (fun z : ℝ => d.sign * (s.opp.sign * (A.symm (s.opp.sign * (d.sign * z) + A r₀) - r₀)))
      (𝓝[>] 0) (𝓝[>] 0) := by
    intro d
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun z : ℝ => d.sign * (s.opp.sign * (A.symm (s.opp.sign * (d.sign * z) + A r₀) - r₀)) := by
        have := A.symm.continuous
        fun_prop
      have h2 := h1.tendsto 0
      simp only [mul_zero, zero_add, OrderIso.symm_apply_apply, sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 0 < z := hz
      rw [mem_Ioi, ← mul_assoc]
      rcases (show d.sign * s.opp.sign = 1 ∨ d.sign * s.opp.sign = -1 by
        cases d <;> cases s <;> simp [Side.sign, Side.opp]) with h1 | h1
      · have h2 : s.opp.sign * (d.sign * z) = z := by rw [← mul_assoc, mul_comm s.opp.sign, h1, one_mul]
        rw [h1, h2, one_mul, sub_pos, A.lt_symm_apply]
        linarith
      · have h2 : s.opp.sign * (d.sign * z) = -z := by rw [← mul_assoc, mul_comm s.opp.sign, h1]; ring
        rw [h1, h2, neg_one_mul, neg_pos, sub_neg, A.symm_apply_lt]
        linarith
  refine ⟨hpos, ?_, can_wdOf hk.1 hStp _, ?_, ?_⟩
  · -- the word is ready
    refine N5_2Fin.ready_of_cum (wdOf_ordered _ _ _) fun d => ?_
    refine lt_of_lt_of_le (lt_min hav (N8_1Fin.cum_of_ready h.rdy d)) (cum_ge hk.1 hStp le_rfl ?_)
    have hq : ∀ z : ℝ, d.sign * z + -yE s e b T = s.opp.sign * (s.opp.sign * (d.sign * z) + A r₀) := fun z => by
      rw [mul_add, ss, ho]
    have hfin : ∀ᶠ z in 𝓝[>] (0 : ℝ), s.opp.sign * (d.sign * z) + A r₀ ∉ insert (A 0) S := by
      have h1 := finite_affine (mul_ne_zero (sign_ne s.opp) (sign_ne d)) (A r₀) (hS.insert (A 0))
      filter_upwards [N8_2Fin.ne_of_finite h1 0] with z hz
      simpa only [mul_assoc, mem_preimage] using hz
    have hq0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < s.opp.sign * (d.sign * z) + A r₀ := by
      have h1 : Continuous fun z : ℝ => s.opp.sign * (d.sign * z) + A r₀ := by fun_prop
      refine nhdsWithin_le_nhds (h1.continuousAt.eventually (lt_mem_nhds ?_))
      beta_reduce
      rw [mul_zero, mul_zero, zero_add]
      exact hA.pos.trans_le hA0
    filter_upwards [hfin, hq0, (hcont d).eventually (hnear d), self_mem_nhdsWithin] with z hz hz0 hnz hzp
    have hzp' : 0 < z := hzp
    rw [mem_insert_iff, not_or] at hz
    rw [hq]
    set q := s.opp.sign * (d.sign * z) + A r₀ with hqd
    rcases lt_or_gt_of_ne hz.1 with h1 | h1
    · rw [(hH q hz0 hz.2).2 h1]
      -- the bank of the second line
      have hd : d = s := by
        by_contra hne
        have hd' : d = s.opp := by cases d <;> cases s <;> simp_all [Side.opp]
        have h2 : s.opp.sign * (d.sign * z) = z := by rw [hd', ss]
        have h3 : A r₀ < A 0 := by linarith
        exact absurd hA0 (not_le.2 h3)
      subst hd
      rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [min_le_left (avoid k) (w.cum d 0)]) hlam.le
    · have hr : 0 < A.symm q := by rw [A.lt_symm_apply]; exact h1
      rw [(hH q hz0 hz.2).1 _ hr (A.apply_symm_apply q).symm]
      have h2 : s.opp.sign * A.symm q + e = s.opp.sign * (A.symm q - r₀) := by
        rw [mul_sub, hr0, hopp, neg_mul s.sign (s.sign * e), ss]; ring
      rw [ss] at hnz
      rw [h2, hnz, ← mul_assoc, ← mul_assoc, sign_sq, one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [min_le_right (avoid k) (w.cum d 0)]) hlam.le
  · -- the heights before the launch point
    obtain ⟨S₁, hS₁, h1⟩ := wdOf_heights hk.1 hStp (-yE s e b T)
    obtain ⟨S₂, hS₂, h2⟩ := h.low
    have hf1 : {y : ℝ | s.opp.sign * (y + -yE s e b T) ∈ insert (A 0) S}.Finite := by
      have := finite_affine (sign_ne s.opp) (s.opp.sign * -yE s e b T) (hS.insert (A 0))
      simpa only [mul_add, preimage] using this
    have hf2 : {y : ℝ | s.opp.sign * A.symm (s.opp.sign * (y + -yE s e b T)) + e ∈ S₂}.Finite := by
      refine hS₂.preimage fun x _ y _ hxy => ?_
      have h3 := A.symm.injective (mul_left_cancel₀ (sign_ne s.opp) (add_right_cancel hxy))
      exact add_right_cancel (mul_left_cancel₀ (sign_ne s.opp) h3)
    refine ⟨S₁ ∪ _ ∪ _, (hS₁.union hf1).union hf2, fun y hy hy0 hy1 => ?_⟩
    simp only [mem_union, not_or] at hy
    obtain ⟨⟨hy2, hy3⟩, hy4⟩ := hy
    show s.sign * (yW k s w e b T).heights k y ≤ lam k
    rw [show (yW k s w e b T).heights k y = _ from h1 y hy2]
    beta_reduce
    have hq : y + -yE s e b T = s.opp.sign * (s.opp.sign * (y + -yE s e b T)) := (ss _ _).symm
    rw [mem_ofPred_eq, mem_insert_iff, not_or] at hy3
    rw [mem_ofPred_eq] at hy4
    set q := s.opp.sign * (y + -yE s e b T) with hqd
    have hqv : q = A r₀ - s.sign * y := by rw [hqd, ho, mul_add, ss, hopp]; ring
    have hq0 : 0 < q := by rw [hqv]; rw [hyE, ss] at hy1; linarith
    rw [hq]
    rcases lt_or_gt_of_ne hy3.1 with h3 | h3
    · rw [(hH q hq0 hy3.2).2 h3, ← mul_assoc, ← mul_assoc, sign_sq, one_mul]
      nlinarith
    · have hr : 0 < A.symm q := by rw [A.lt_symm_apply]; exact h3
      have hr' : A.symm q < r₀ := by rw [A.symm_apply_lt, hqv]; linarith
      rw [(hH q hq0 hy3.2).1 _ hr (A.apply_symm_apply q).symm]
      have h4 : s.sign * (s.opp.sign * A.symm q + e) = r₀ - A.symm q := by
        rw [mul_add, hopp, neg_mul, mul_neg, ss, ← hr0]; ring
      exact h2 _ hy4 (by rw [h4]; linarith) (by rw [h4]; linarith)
  · -- the word of the second line
    have h1 := oword_heights hk.1 s (yW k s w e b T) (yE s e b T)
    obtain ⟨S₁, hS₁, h2⟩ := wdOf_heights hk.1 hStp (-yE s e b T)
    have h3 : Aeq ((oword k s (yW k s w e b T) (yE s e b T)).heights k) H := by
      refine h1.trans ⟨(fun y => y + yE s e b T) ⁻¹' S₁, hS₁.preimage (add_left_injective _).injOn, fun y hy => ?_⟩
      show (yW k s w e b T).heights k (y + yE s e b T) + hh k s = H y
      rw [show (yW k s w e b T).heights k (y + yE s e b T) = _ from h2 _ hy]
      beta_reduce
      rw [add_neg_cancel_right]; ring
    exact (same_of_heights hk.1 (N5_2.word_ordered _ _ _ _) hrdy.1 h3).2.1.2 hrdy

/-- Injectivity up to the lifetime, also for `k = 4`. -/
theorem ae_inj_ord (hk : ordinary k) {v : Word} (hv : v.ready) :
    ∀ᵐ a ∂stageLaw k v, InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := by
  obtain ⟨X₀, X, hR, hXa, hlaw⟩ : IsStageLaw k v (stageLaw k v) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hv.1)
  have hinj : ∀ᵐ ω ∂X₀.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
    rcases hk.2.lt_or_eq with h | h
    · exact N2_8.ae_inj_of_runs hk.1 h hv.1 hR
    · subst h
      exact N2_8Four.injAtFour v X₀ X hR
  have hXm : Measurable X := hR.1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  have hgood : ∀ᵐ ω ∂X₀.law, X ω ∈ N2_8Transfer.G8 := by
    filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
    exact N2_8Transfer.mem_G8 hω.1 hω.2 hp.1 hi
  have hmap : ∀ᵐ a ∂X₀.law.map X, a ∈ N2_8Transfer.G8 :=
    (ae_map_iff hXm.aemeasurable N2_8Transfer.measurableSet_G8).2 hgood
  rw [← hlaw]
  filter_upwards [hmap] with a ha
  exact N2_8Transfer.injOn_of_injCond (of_decide_eq_true ha.2.2.1) ha.2.2.2.2.2.2

/-- Almost every stage of a ready word is regular. -/
theorem ae_regular (hk : ordinary k) {v : Word} (hv : v.ready) :
    ∀ᵐ a ∂stageLaw k v, N7_3Fin.Facts v a ∧ N42_1Fin.Reg v a := by
  filter_upwards [N8_2Fin.ae_stage hk hv, ae_inj_ord hk hv] with a h1 h2
  exact ⟨h1, h1.frozen, h1.gen, h1.zero, h1.trans, h2⟩

/-- The facts at the first visit of a closed set. -/
theorem ae_visit (hk : ordinary k) {v : Word} (hv : v.ready) (hF : IsClosed F) (h0 : pt 0 ∉ F) :
    ∀ᵐ b ∂stageLaw k v, b ∈ N10_6Fin.ES (N4_6ClosedHit.closedHit F) → 0 < cT F b ∧ (cT F b : ℝ≥0∞) < b.life ∧
      b.reword v (cT F b) = N7_3Fin.pushed v b.toDrive.realDriver (cT F b) ∧
      (b.reword v (cT F b)).ready := by
  have hS := N4_6ClosedHit.closedHit_valid hF
  have h1 := N10_7Fin.ae_ready_at hk hv (N10_6Fin.measurable_Tm hS) (N10_6Fin.measurableSet_ES hS)
    fun a ha => (N10_6Fin.ES_spec hS ha).1
  filter_upwards [h1, N8_2Fin.ae_stage hk hv] with b h2 h3 hb
  have h4 := (N10_6Fin.ES_spec hS hb).1
  exact ⟨(N10_8Fin.hit_spec hF h0 hb).1, h4, N8_2Fin.reword_lt h3 h4, h2 hb⟩

/-- **After the first visit of a closed set the data are again those of a pair.** -/
theorem y_state (hk : ordinary k) (he : 0 ≤ s.sign * e) (h : St k s w e) (hF : IsClosed F) (h0 : pt 0 ∉ F)
    (hc : ∀ᵐ b ∂stageLaw k (oword k s w e), Cl F s.opp b) :
    ∀ᵐ b ∂stageLaw k (oword k s w e), 0 < s.sign * yE s e b (cT F b) ∧
      St k s (yW k s w e b (cT F b)) (yE s e b (cT F b)) := by
  filter_upwards [hc, ae_visit hk h.out hF h0, ae_regular hk h.out] with b h1 h2 h3
  obtain ⟨h4, h5, h6, h7⟩ := h2 h1.1
  obtain ⟨A, hA⟩ := op_iso h3.2 h4 h5.le h1.2
  exact cut_state hk he h h6 h7 hA

end IGBlueprint.Lib.N7_4Fin
