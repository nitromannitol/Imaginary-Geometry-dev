import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: the root of the first line in the region beyond the second

`exists_low_root`: the first line has exactly one root in the region, also when both lines start from one point,
and its word there is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit realPt_inj realPt_mem sign_opp sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {a : Stage} {y₁ : ℝ} {J : Finset ℝ}

/-- **The word of the first line at the tip of the region is ready**, for two lines from one point. -/
theorem tip_word (hk : 0 < k) (hw : w.ready) (hcan : can k w = w) (hB : Byd k s w 0 a y₁ J) :
    (wdOf k (hout k s (oword k s w 0) a) y₁).ready := by
  have hS : Stp (hout k s (oword k s w 0) a) := hB.stp.add _
  have hcum := fun d => N8_1Fin.cum_of_ready hw d
  have hav : -2 < avoid k := by unfold avoid; linarith
  have hsq := N7_3Fin.sign_sq s
  have hrv : rv (rch s a) y₁ = 0 := rv_of (hB.data.tip.trans N7_3Fin.realPt_zero.symm)
  have hcont := rv_cont hB.data.emb y₁
  -- the heights of `w` near the origin
  have hnear : ∀ d : Side, ∀ᶠ z in 𝓝[>] (0 : ℝ), w.heights k (d.sign * z) = d.sign * lam k * (1 + w.cum d 0) := by
    intro d
    have h1 := near_word hk (stp_heights k w) 0 d le_rfl
    rw [← can_eq, hcan] at h1
    simpa only [add_zero] using h1
  -- the image of a point near the tip
  have hval : ∀ d : Side, ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < d.sign * rv (rch s a) (d.sign * z + y₁) →
      w.heights k (rv (rch s a) (d.sign * z + y₁)) = d.sign * lam k * (1 + w.cum d 0) := by
    intro d
    have t0 := sgn_tend d y₁ 0
    rw [mul_zero, zero_add] at t0
    have t1 : Tendsto (fun z : ℝ => d.sign * rv (rch s a) (d.sign * z + y₁)) (𝓝[>] 0) (𝓝 0) := by
      have := (hcont.tendsto.comp t0).const_mul d.sign
      rwa [hrv, mul_zero] at this
    have t2 := t1.eventually (eventually_nhdsWithin_iff.1 (hnear d))
    filter_upwards [t2] with z hz h0
    have := hz h0
    rwa [← mul_assoc, N7_3Fin.sign_sq, one_mul] at this
  refine ready_of_cum (wdOf_ordered _ _ _) fun d => ?_
  rcases (show d = s ∨ d = s.opp by cases d <;> cases s <;> simp [Side.opp]) with rfl | rfl
  · -- on the side of the second line: its bank, or the ray
    obtain ⟨S, hSf, hH⟩ := hB.hts
    obtain ⟨S', hSf', hO⟩ := oword_heights hk d w 0
    have hfin2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < d.sign * rv (rch d a) (d.sign * z + y₁) →
        rv (rch d a) (d.sign * z + y₁) ∉ S' := by
      have t0 := sgn_tend d y₁ 0
      rw [mul_zero, zero_add] at t0
      have t1 : Tendsto (fun z : ℝ => d.sign * rv (rch d a) (d.sign * z + y₁)) (𝓝[>] 0) (𝓝 0) := by
        have := (hcont.tendsto.comp t0).const_mul d.sign
        rwa [hrv, mul_zero] at this
      have t2 := t1.eventually (eventually_nhdsWithin_iff.1 (sgn_fin d 0 0 hSf'))
      filter_upwards [t2] with z hz h0
      have := hz h0
      rwa [add_zero, ← mul_assoc, N7_3Fin.sign_sq, one_mul] at this
    refine lt_of_lt_of_le (lt_min hav (hcum d)) (cum_ge hk hS le_rfl ?_)
    filter_upwards [sgn_fin d y₁ 0 hSf, hval d, hfin2, self_mem_nhdsWithin] with z hz h1 h2 hz0
    have hz0' : 0 < z := hz0
    have hlam := lam_pos hk
    show _ ≤ d.sign * (rht k d (oword k d w 0) a (d.sign * z + y₁) + -hh k d)
    by_cases hm : rch d a (realPt (d.sign * z + y₁)) ∈ a.path.trace
    · rw [(hH _ hz).2 hm]
      have h3 := bank_height (s := d) hk
      have h4 : d.sign * (-(d.sign * lam k) + -hh k d) = lam k * (1 + avoid k) := by
        have : -(d.sign * lam k) + -hh k d = d.sign * lam k * (1 + avoid k) := by linarith
        rw [this, ← mul_assoc, ← mul_assoc, hsq, one_mul]
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by linarith [min_le_left (avoid k) (w.cum d 0)]) hlam.le
    · rcases hB.far (d.sign * z + y₁) (by rw [mul_add, ← mul_assoc, hsq]; linarith) with h3 | ⟨v, hv, h3⟩
      · exact absurd h3 hm
      · have h4 := rv_of h3
        rw [h4] at h1 h2
        rw [(hH _ hz).1 v h3 (h3 ▸ hm), hO v (h2 hv)]
        beta_reduce
        rw [add_zero, h1 hv, add_neg_cancel_right, ← mul_assoc, ← mul_assoc, hsq, one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [min_le_right (avoid k) (w.cum d 0)]) hlam.le
  · -- on the other side: the heights of the first word
    obtain ⟨S, hSf, hdat⟩ := hB.data.dat
    refine lt_of_lt_of_le (hcum s.opp) (cum_ge hk hS le_rfl ?_)
    filter_upwards [sgn_fin s.opp y₁ 0 hSf, hval s.opp, self_mem_nhdsWithin] with z hz h1 hz0
    have hz0' : 0 < z := hz0
    have hlt : s.sign * (s.opp.sign * z + y₁) < s.sign * y₁ := by
      rw [sign_opp, mul_add, neg_mul, mul_neg, ← mul_assoc, hsq]; linarith
    obtain ⟨h2, h3⟩ := hB.real hlt
    show _ ≤ s.opp.sign * (rht k s (oword k s w 0) a (s.opp.sign * z + y₁) + -hh k s)
    have h4 : rht k s (oword k s w 0) a (s.opp.sign * z + y₁) = _ := hdat _ hz hlt _ h2
    have h5 : ∀ r, s.sign * r < 0 → 0 < s.opp.sign * r := fun r hr => by rw [sign_opp]; linarith [neg_mul s.sign r]
    rw [h4, add_zero, h1 (h5 _ h3), add_neg_cancel_right, ← mul_assoc, ← mul_assoc,
      N7_3Fin.sign_sq, one_mul]

/-- **The root of the first line in the region**, for every launch on the side `s`. -/
theorem exists_low_root (hk : 0 < k) (hw : w.ready) (hcan : can k w = w) (he : 0 ≤ s.sign * e)
    (hB : Byd k s w e a y₁ J) : ∃ o, s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧
      (wdOf k (hout k s (oword k s w e) a) o).ready := by
  rcases he.lt_or_eq with h | h
  · obtain ⟨o, hoy, hor⟩ := hB.root h
    exact ⟨o, (hoy.trans_le hB.le).le, hor, outer_word hk hw hcan hB hoy hor⟩
  · obtain rfl : e = 0 := (mul_eq_zero.1 h.symm).resolve_left (sign_ne s)
    exact ⟨y₁, hB.le, by rw [neg_zero, N7_3Fin.realPt_zero]; exact hB.data.tip, tip_word hk hw hcan hB⟩

end IGBlueprint.Lib.N7_4Fin
