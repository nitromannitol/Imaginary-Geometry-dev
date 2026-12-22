import IGBlueprint.Lib.N26_3_RingTest

/-! 26.3: ring tests with small weighted norm beyond a prescribed radius. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib
open QuantumZipper N30_2AnnulusBumps InteractingSLE.GFF

theorem outer_ring {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ b : ℝ, ∃ F : PlaneTest, RingTest F 0 a b d ∧ mass F = 1 := by
  obtain ⟨n, hn⟩ := (N30_2AnnulusSequence.tendsto_annulusVarianceBound.eventually
    (gt_mem_nhds (pow_pos hd 2))).exists
  set C : ℝ := 64 * expNegInvGlue 1 / bumpMass with hC
  have key : ∀ m : ℕ, ∃ b : ℝ, a < b ∧ ∃ F : PlaneTest,
      tsupport F ⊆ {w : ℂ | ‖w - 0‖ ∈ Ioo a b} ∧ (∫ w, F w) = (m : ℝ) ∧
      (∫ w, (F w * ‖w - 0‖) ^ 2) ≤ (m : ℝ) * C := by
    intro m
    induction m with
    | zero =>
      refine ⟨2 * a, by linarith, 0, ?_, ?_, ?_⟩
      · have : tsupport (((0 : PlaneTest)) : ℂ → ℝ) = ∅ := by
          show tsupport (fun _ : ℂ => (0 : ℝ)) = ∅
          simp [tsupport]
        rw [this]
        exact empty_subset _
      · show (∫ _ : ℂ, (0 : ℝ)) = ((0 : ℕ) : ℝ)
        simp
      · show (∫ w : ℂ, ((0 : ℝ) * ‖w - 0‖) ^ 2) ≤ ((0 : ℕ) : ℝ) * C
        simp
    | succ m ih =>
      obtain ⟨b, hab, F, hs, hm, hw⟩ := ih
      have hb : 0 < b := ha.trans hab
      let G : PlaneTest := annulusBump 0 (2 * b) (by positivity) (subset_univ _)
      have hsG : tsupport G ⊆ {w : ℂ | ‖w - 0‖ ∈ Ioo (2 * b / 2) (2 * (2 * b))} :=
        tsupport_annulusBump 0 (2 * b) (by positivity) (subset_univ _)
      have hbb : 2 * b / 2 = b := by ring
      have h4 : 2 * (2 * b) = 4 * b := by ring
      rw [hbb, h4] at hsG
      have hIF : Integrable F := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
      have hIG : Integrable G := G.continuous.integrable_of_hasCompactSupport G.hasCompactSupport
      refine ⟨4 * b, by linarith, F + G, ?_, ?_, ?_⟩
      · refine (tsupport_add (F : ℂ → ℝ) G).trans (union_subset (hs.trans ?_) (hsG.trans ?_))
        · intro w hw'
          exact ⟨hw'.1, hw'.2.trans (by linarith)⟩
        · intro w hw'
          exact ⟨hab.trans hw'.1, hw'.2⟩
      · show (∫ w, F w + G w) = ((m + 1 : ℕ) : ℝ)
        rw [integral_add hIF hIG, hm]
        rw [show (∫ w, G w) = 1 from integral_annulusBump 0 (2 * b) (by positivity) (subset_univ _)]
        push_cast
        ring
      · have hpt : ∀ w, ((F + G : PlaneTest) w * ‖w - 0‖) ^ 2
            = (F w * ‖w - 0‖) ^ 2 + (G w * ‖w - 0‖) ^ 2 := by
          intro w
          show ((F w + G w) * ‖w - 0‖) ^ 2 = _
          have hz : F w = 0 ∨ G w = 0 := by
            by_contra h
            obtain ⟨hF0, hG0⟩ := not_or.1 h
            have h1 := hs (subset_tsupport _ hF0)
            have h2 := hsG (subset_tsupport _ hG0)
            exact lt_asymm h1.2 h2.1
          rcases hz with h | h <;> rw [h] <;> ring
        simp_rw [hpt]
        rw [integral_add (N30_2AnnulusTests.integrable_weighted_sq 0 F)
          (N30_2AnnulusTests.integrable_weighted_sq 0 G)]
        have hG := annulusBump_weighted_sq_le (U := ⊤) 0 (2 * b) (by positivity) (subset_univ _)
        push_cast
        rw [add_mul, one_mul]
        exact add_le_add hw hG
  obtain ⟨b, hab, F, hs, hm, hw⟩ := key (n + 1)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set c : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹ with hc
  refine ⟨b, c • F, ⟨ha, hab, ?_, ?_⟩, ?_⟩
  · exact (tsupport_smul_subset_right (fun _ : ℂ => c) (F : ℂ → ℝ)).trans hs
  · have e : (∫ w, ((c • F : PlaneTest) w * ‖w - 0‖) ^ 2) = c ^ 2 * ∫ w, (F w * ‖w - 0‖) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show (c * F w * ‖w - 0‖) ^ 2 = c ^ 2 * (F w * ‖w - 0‖) ^ 2
      ring
    rw [e]
    have h1 : c ^ 2 * (∫ w, (F w * ‖w - 0‖) ^ 2) ≤ C / ((n : ℝ) + 1) := by
      refine (mul_le_mul_of_nonneg_left hw (sq_nonneg c)).trans_eq ?_
      rw [hc]
      push_cast
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 * Real.pi) ^ 3 by positivity)
    refine h2.trans (le_of_lt (lt_of_eq_of_lt ?_ hn))
    unfold N30_2AnnulusSequence.annulusVarianceBound
    rw [mul_div_assoc]
  · show (∫ w, c * F w) = 1
    rw [integral_const_mul, hm, hc, inv_mul_cancel₀ hn1.ne']

end IGBlueprint.Lib.N26_3
