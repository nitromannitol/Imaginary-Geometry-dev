import IGBlueprint.Lib.N7_4FinYCD

/-!
# Node 7.4: the data of a pair after a cut of the first line

`m_state`: after the first visit of a closed set by the first line, the word of its rest and the image of the
launch point of the second line are again the data of a pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Drv loc sign_opp sign_ne sign_sq)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {F : Set Sph}

private theorem ss (d : Side) (x : ℝ) : d.sign * (d.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]

/-- **The data of a pair after a cut of the first line.** -/
theorem m_state_of (hk : ordinary k) (he : 0 ≤ s.sign * e) (h : St k s w e) {a : Stage} {T : ℝ≥0}
    (hrw : a.reword w T = N7_3Fin.pushed w a.toDrive.realDriver T)
    (hrdy : (a.reword w T).ready) {A : ℝ ≃o ℝ} (hA : Iso s a T A) :
    0 < s.sign * mE s e a T ∧ St k s (mW k w a T) (mE s e a T) := by
  obtain ⟨S, hS, hH⟩ := op_heights hA h.rdy.1 k
  rw [← hrw] at hH
  obtain ⟨c1, c2, c3, c4⟩ := can_facts hk.1 hrdy.1
  set H := (a.reword w T).heights k with hHd
  have hmH : (mW k w a T).heights k = H := c3
  set r₀ := s.sign * e with hr0
  have hopp : s.opp.sign = -s.sign := sign_opp s
  have hE : mE s e a T = s.sign * A r₀ := by
    have h2 := hA.loc r₀ he
    rwa [show s.sign * r₀ = e by rw [hr0, ss]] at h2
  have hA0 : A 0 ≤ A r₀ := A.monotone he
  have hpos : 0 < s.sign * mE s e a T := by rw [hE, ss]; exact hA.pos.trans_le hA0
  have hlam := lam_pos hk.1
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  -- the heights at the points of the ray
  have hHy : ∀ q, 0 < q → s.sign * q ∉ S → (∀ r, 0 < r → q = A r → H (s.sign * q) = w.heights k (s.sign * r)) ∧
      (q < A 0 → H (s.sign * q) = s.sign * lam k) := hH
  have hhh : s.sign * lam k + hh k s = s.opp.sign * (lam k * (1 + avoid k)) := by
    rw [hopp]; unfold hh; rw [lp_eq hk.1]; unfold avoid; ring
  have hStw := stp_up (k := k) (s := s) w
  have hStH : Stp fun y => H y + hh k s := by
    have := stp_up (k := k) (s := s) (mW k w a T); rwa [hmH] at this
  refine ⟨hpos, c2.2 hrdy, c4, ?_, ?_⟩
  · -- the heights before the launch point
    obtain ⟨S₂, hS₂, h2⟩ := h.low
    have hf2 : {y : ℝ | s.sign * A.symm (s.sign * y) ∈ S₂}.Finite :=
      hS₂.preimage fun x _ y _ hxy =>
        mul_left_cancel₀ (sign_ne s) (A.symm.injective (mul_left_cancel₀ (sign_ne s) hxy))
    refine ⟨S ∪ _ ∪ {s.sign * A 0}, (hS.union hf2).union (finite_singleton _), fun y hy hy0 hy1 => ?_⟩
    simp only [mem_union, not_or, mem_singleton_iff] at hy
    obtain ⟨⟨hy2, hy3⟩, hy4⟩ := hy
    rw [mem_ofPred_eq] at hy3
    have hyq : y = s.sign * (s.sign * y) := (ss _ _).symm
    obtain ⟨b1, b2⟩ := hHy (s.sign * y) hy0 (by rw [← hyq]; exact hy2)
    rw [← hyq] at b1 b2
    rw [hmH]
    rcases lt_or_gt_of_ne (show s.sign * y ≠ A 0 from fun h => hy4 (by rw [← h]; exact hyq)) with h3 | h3
    · rw [b2 h3, ← mul_assoc, sign_sq, one_mul]
    · have hr : 0 < A.symm (s.sign * y) := by rw [A.lt_symm_apply]; exact h3
      have hr' : A.symm (s.sign * y) < r₀ := by
        rw [A.symm_apply_lt]; rwa [hE, ss] at hy1
      rw [b1 _ hr (A.apply_symm_apply _).symm]
      exact h2 _ hy3 (by rw [ss]; exact hr) (by rw [ss]; exact hr')
  · -- the word of the second line
    rw [oword_eq, hmH]
    have hnear : ∀ d : Side, ∀ᶠ z in 𝓝[>] (0 : ℝ), w.heights k (d.sign * z + e) + hh k s =
        d.sign * lam k * (1 + (oword k s w e).cum d 0) := fun d => by
      have h1 := near_word hk.1 hStw e d le_rfl
      rwa [← oword_eq] at h1
    have hcont : ∀ d : Side, Tendsto (fun z : ℝ => d.sign * (s.sign * (A.symm (s.sign * (d.sign * z) + A r₀) - r₀)))
        (𝓝[>] 0) (𝓝[>] 0) := by
      intro d
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Continuous fun z : ℝ => d.sign * (s.sign * (A.symm (s.sign * (d.sign * z) + A r₀) - r₀)) := by
          have := A.symm.continuous
          fun_prop
        have h2 := h1.tendsto 0
        simp only [mul_zero, zero_add, OrderIso.symm_apply_apply, sub_self] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : 0 < z := hz
        rw [mem_Ioi, ← mul_assoc]
        rcases (show d.sign * s.sign = 1 ∨ d.sign * s.sign = -1 by
          cases d <;> cases s <;> simp [Side.sign]) with h1 | h1
        · have h2 : s.sign * (d.sign * z) = z := by rw [← mul_assoc, mul_comm s.sign, h1, one_mul]
          rw [h1, h2, one_mul, sub_pos, A.lt_symm_apply]
          linarith
        · have h2 : s.sign * (d.sign * z) = -z := by rw [← mul_assoc, mul_comm s.sign, h1]; ring
          rw [h1, h2, neg_one_mul, neg_pos, sub_neg, A.symm_apply_lt]
          linarith
    refine N5_2Fin.ready_of_cum (wdOf_ordered _ _ _) fun d => ?_
    refine lt_of_lt_of_le (lt_min hav (N8_1Fin.cum_of_ready h.out d)) (cum_ge hk.1 hStH le_rfl ?_)
    have hq : ∀ z : ℝ, d.sign * z + mE s e a T = s.sign * (s.sign * (d.sign * z) + A r₀) := fun z => by
      rw [mul_add, ss, hE]
    have hfin : ∀ᶠ z in 𝓝[>] (0 : ℝ), s.sign * (s.sign * (d.sign * z) + A r₀) ∉ insert (s.sign * A 0) S := by
      have h1 := finite_affine (sign_ne d) (mE s e a T) (hS.insert (s.sign * A 0))
      filter_upwards [N8_2Fin.ne_of_finite h1 0] with z hz
      rw [← hq]; exact hz
    have hq0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < s.sign * (d.sign * z) + A r₀ := by
      have h1 : Continuous fun z : ℝ => s.sign * (d.sign * z) + A r₀ := by fun_prop
      refine nhdsWithin_le_nhds (h1.continuousAt.eventually (lt_mem_nhds ?_))
      beta_reduce
      rw [mul_zero, mul_zero, zero_add]
      exact hA.pos.trans_le hA0
    filter_upwards [hfin, hq0, (hcont d).eventually (hnear d), self_mem_nhdsWithin] with z hz hz0 hnz hzp
    have hzp' : 0 < z := hzp
    rw [mem_insert_iff, not_or] at hz
    rw [hq]
    set q := s.sign * (d.sign * z) + A r₀ with hqd
    rcases lt_or_gt_of_ne (show q ≠ A 0 from fun h => hz.1 (by rw [h])) with h1 | h1
    · rw [(hHy q hz0 hz.2).2 h1]
      have hd : d = s.opp := by
        by_contra hne
        have hd' : d = s := by cases d <;> cases s <;> simp_all [Side.opp]
        have h2 : s.sign * (d.sign * z) = z := by rw [hd', ss]
        have h3 : A r₀ < A 0 := by linarith
        exact absurd hA0 (not_le.2 h3)
      subst hd
      rw [hhh, ss]
      exact mul_le_mul_of_nonneg_left (by linarith [min_le_left (avoid k) ((oword k s w e).cum s.opp 0)]) hlam.le
    · have hr : 0 < A.symm q := by rw [A.lt_symm_apply]; exact h1
      rw [(hHy q hz0 hz.2).1 _ hr (A.apply_symm_apply q).symm]
      have h2 : s.sign * A.symm q = s.sign * (A.symm q - r₀) + e := by
        rw [mul_sub, hr0, ss]; ring
      rw [ss] at hnz
      rw [h2, hnz, ← mul_assoc, ← mul_assoc, sign_sq, one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [min_le_right (avoid k) ((oword k s w e).cum d 0)]) hlam.le

/-- **After the first visit of a closed set the data are again those of a pair.** -/
theorem m_state (hk : ordinary k) (he : 0 ≤ s.sign * e) (h : St k s w e) (hF : IsClosed F) (h0 : pt 0 ∉ F)
    (hc : ∀ᵐ a ∂stageLaw k w, Cl F s a) :
    ∀ᵐ a ∂stageLaw k w, 0 < s.sign * mE s e a (cT F a) ∧ St k s (mW k w a (cT F a)) (mE s e a (cT F a)) := by
  filter_upwards [hc, ae_visit hk h.rdy hF h0, ae_regular hk h.rdy] with a h1 h2 h3
  obtain ⟨b1, b2, b3, b4⟩ := h2 h1.1
  obtain ⟨A, hA⟩ := op_iso h3.2 b1 b2.le h1.2
  exact m_state_of hk he h b3 b4 hA

end IGBlueprint.Lib.N7_4Fin
