import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N40_2RepWord

/-!
# Node 47.2, the slit: the turns are permitted

`profile_permits`: if the word has the bound of `Word.branching` and the root is joined to `0` in the sense of `connectorTo`, then all
turns with angles in `[-π/2, π/2]` are permitted for the outward data of a candidate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w v : Word}

theorem dual_flowing (hK : 4 < K) : flowing (dual K) := ⟨N15_1.dual_pos hK, N15_1.dual_lt_four hK⟩

/-- `λ_K = (k/4) λ_k` and `χ_k = (2 - k/2) λ_k/π` for `k = 16/K`. -/
theorem consts (hK : 4 < K) : lam K = dual K / 4 * lam (dual K) ∧ π * chi (dual K) = (2 - dual K / 2) * lam (dual K) ∧
    0 < lam (dual K) := by
  have hk := (dual_flowing hK).1
  have hK0 : K ≠ 0 := by positivity
  have h1 := N16_1Fin.lam_dual (k := dual K) (q := K) hk (by unfold dual; field_simp)
  have h2 := N40_2Rep.chi_lam (q := dual K) hk
  have h3 : 0 < lam (dual K) := N40_2Rep.lam_pos hk
  refine ⟨h1, ?_, h3⟩
  rw [div_eq_iff h3.ne'] at h2
  rw [h2]; unfold avoid; ring

/-- The outward data on the side `s`. -/
theorem outer_value (hv : v.ordered) {s : Side} {t : ℝ} (ht : t ∈ s.ray) (hm : t ∉ (v.outerSteps K).changes) :
    s.sign * (v.outerSteps K).value t = lam K * (1 + v.cum s.opp |t|⁻¹) - π * chi (dual K) := by
  have ht' : 0 < s.sign * t := ht
  have h1 : -t⁻¹ ∉ v.marks := fun h => hm (by
    rw [← N7_1H.coe_marksF, ← N8_2Fin.breaks_eq] at h
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, by rw [inv_neg, inv_inv, neg_neg]⟩))
  have h2 : -t⁻¹ ∈ s.opp.ray := by
    show 0 < s.opp.sign * -t⁻¹
    have h3 : 0 < s.sign * t⁻¹ := by
      have : s.sign * t⁻¹ = s.sign * t * (t⁻¹) ^ 2 := by
        have : t ≠ 0 := fun h => by rw [h, mul_zero] at ht'; exact lt_irrefl _ ht'
        field_simp
      rw [this]
      have : t ≠ 0 := fun h => by rw [h, mul_zero] at ht'; exact lt_irrefl _ ht'
      positivity
    cases s <;> simp only [Side.opp, Side.sign] at h3 ⊢ <;> linarith
  show s.sign * (-v.heights K (-t⁻¹) + (if t < 0 then -(-π * chi (dual K)) else -π * chi (dual K))) = _
  rw [N42_1Fin.heights_cum hv h2 h1, abs_neg, abs_inv]
  cases s <;> simp only [Side.opp, Side.sign] at ht' ⊢
  · rw [ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith)]; ring

/-- **All turns with angles in `[-π/2, π/2]` are permitted.** -/
theorem outer_permits (hK : 4 < K) (hv : v.legal) {x₀ : ℝ} (hc : (v.outerSteps K).connectorTo (dual K) x₀)
    {u : BoundaryPlan} (hu : ∀ i ∈ u, |i.θ| ≤ π / 2) : ((v.outerSteps K).moved x₀).permits (dual K) u := by
  obtain ⟨c1, c2, c3⟩ := consts hK
  have hk := dual_flowing hK
  have hχ : 0 < chi (dual K) := by
    have h1 : 0 < (2 - dual K / 2) * lam (dual K) := mul_pos (by linarith [hk.2]) c3
    rw [← c2] at h1
    exact (mul_pos_iff_of_pos_left Real.pi_pos).1 h1
  intro i hi s x hx hxc
  have ht : x + x₀ ∉ (v.outerSteps K).changes := fun h => hxc (Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩)
  have h0 : x + x₀ ≠ 0 := fun h => ht (h ▸ Finset.mem_insert_self _ _)
  have hθ : -(π / 2 * chi (dual K)) ≤ s.sign * (i.θ * chi (dual K)) := by
    have h1 := abs_le.1 (hu i hi)
    cases s <;> simp only [Side.sign] <;> nlinarith
  show avoid (dual K) - 2 < -1 + s.sign * ((v.outerSteps K).value (x + x₀) + i.θ * chi (dual K)) / lam (dual K)
  suffices h : (dual K / 2 - 3) * lam (dual K) < s.sign * (v.outerSteps K).value (x + x₀) - π / 2 * chi (dual K) by
    have h1 : dual K / 2 - 3 < s.sign * ((v.outerSteps K).value (x + x₀) + i.θ * chi (dual K)) / lam (dual K) := by
      rw [lt_div_iff₀ c3, mul_add]
      linarith
    unfold avoid
    linarith
  by_cases hs : x + x₀ ∈ s.ray
  · rw [outer_value hv.1 hs ht, c1]
    have h1 := hv.2 s.opp |x + x₀|⁻¹ (by positivity)
    have h2 : 0 < dual K * lam (dual K) := mul_pos hk.1 c3
    nlinarith
  · have hx' : 0 < s.sign * x := hx
    have hs' : s.sign * (x + x₀) < 0 := lt_of_le_of_ne (not_lt.1 hs) (mul_ne_zero (N7_3Fin.sign_ne _) h0)
    obtain rfl | ⟨s', h1, h2⟩ := hc
    · rw [add_zero] at hs'; linarith
    have h1' : 0 < s'.sign * x₀ := h1
    have e : s' = s.opp := by
      cases s <;> cases s' <;> simp only [Side.sign, Side.opp] at h1' hx' hs' ⊢ <;> linarith
    subst e
    have ha : s.opp.sign * (s.opp.sign * (x + x₀)) = x + x₀ := by cases s <;> simp [Side.sign, Side.opp]
    have h3 := h2 (s.opp.sign * (x + x₀)) (by
      cases s <;> simp only [Side.sign, Side.opp] at h1' hx' hs' ⊢
      · rw [abs_of_pos (by linarith)]; constructor <;> linarith
      · rw [abs_of_neg (by linarith)]; constructor <;> linarith) (by rw [ha]; exact ht)
    rw [ha] at h3
    change -1 + s.opp.sign * ((v.outerSteps K).value (x + x₀) + -s.opp.sign * π / 2 * chi (dual K)) / lam (dual K) ≤ -2 at h3
    have h4 : s.opp.sign * ((v.outerSteps K).value (x + x₀) + -s.opp.sign * π / 2 * chi (dual K)) / lam (dual K) ≤ -1 := by linarith
    rw [div_le_iff₀ c3] at h4
    have h5 : 0 < dual K * lam (dual K) := mul_pos hk.1 c3
    cases s <;> simp only [Side.sign, Side.opp] at h4 ⊢ <;> nlinarith

/-- The word of a candidate is legal. -/
theorem word_legal (hK : 4 < K) (hw : w.branching K) {d : Candidate} (h1 : d.e ∈ frontier half) (h2 : d.e ≠ pt 0) :
    (if d.e = pole then w else w.retarget K (value d.e).re).legal := by
  by_cases h : d.e = pole
  · rw [ite_eq_left h]; exact hw.1
  · rw [ite_eq_right h]; exact N35_3.sums35 K w hK hw _ (target_ne h1 h2 h)

theorem profile_permits (hK : 4 < K) (hw : w.branching K) {d : Candidate} (hd : d.valid K w)
    {u : BoundaryPlan} (hu : ∀ i ∈ u, |i.θ| ≤ π / 2) : ((d.profile K w).moved d.x).permits (dual K) u :=
  outer_permits hK (word_legal hK hw hd.1 hd.2.1) hd.2.2.2 hu

end IGBlueprint.Lib.N47_2Fin
