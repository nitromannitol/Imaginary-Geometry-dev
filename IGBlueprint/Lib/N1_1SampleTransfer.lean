import IGBlueprint.Lib.N1_1ContactCap
import IGBlueprint.Lib.N1_1MomentTransfer
import IGBlueprint.Lib.N1_1TestBounds

/-! Sampling the interior martingales after a fixed observed prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω Λ : Type*} {mΛ : MeasurableSpace Λ} {P : Measure Λ} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΛ} {Y : ℝ≥0 → Λ → ℝ} {X : Ω → ℝ → ℝ}

theorem continuous_log_tests (hc : ∀ a, Continuous (Y · a)) (n : ℕ) (y m σ : ℝ) (a : Λ) :
    Continuous (fun s => logM Y n y m σ s a) ∧
    Continuous (fun s => logM Y n y m σ s a ^ 2 - logA Y n y σ s a) := by
  have hg := continuous_sGap hc y a
  have h := continuous_coefficients (m + σ^2/2) σ
  have hs := (continuous_const (y := (n + 1 : ℝ))).mul hg
  have hm : Continuous (fun s => logM Y n y m σ s a) :=
    (((smooth_test n).continuous.comp (continuous_const.mul
      (Real.continuous_exp.comp (hc a)))).sub continuous_const).sub
      ((continuous_primitive0 ((h.1.comp hs).mul hg)).comp NNReal.continuous_coe)
  exact ⟨hm,(hm.pow 2).sub
    ((continuous_primitive0 ((h.2.comp hs).mul (hg.pow 2))).comp NNReal.continuous_coe)⟩

theorem sampled_mean (Z : Λ → Ω) (m σ x I d : ℝ) (k n : ℕ)
    {u v : ℝ≥0} (huv : u ≤ v) {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y)
    (ha : StronglyAdapted 𝓕 Y) (hY : ∀ a, Continuous (Y · a)) (h0 : ∀ a, Y 0 a = 0)
    (hm : ∀ r : ℝ≥0,
      Martingale (fun s a => logM Y n y m σ (min s (exitT Y r a)) a) 𝓕 P ∧
      Martingale (fun s a => logM Y n y m σ (min s (exitT Y r a)) a ^ 2 -
        logA Y n y σ (min s (exitT Y r a)) a) 𝓕 P)
    (hc : ∀ w, Continuous (control X · w)) :
    let b := m + σ^2/2
    let M := fun t w => correctedTest b σ n (X w) (cap X k t w)
    let Q := fun t w => M t w ^ 2 - testClock σ n (X w) (cap X k t w)
    let H := hittingBtwn (fun (t : ℝ≥0) w => X w t) (Iic ε) u v
    (∀ᵐ a ∂P, Continuous (X (Z a)) ∧ (∀ r, 0 ≤ X (Z a) r) ∧ X (Z a) 0 = x ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun s => (X (Z a) s)⁻¹) volume 0 t) ∧
      u ≤ exitT (control X) k (Z a) ∧ (∫ t in (0 : ℝ)..u, (X (Z a) t)⁻¹) = I ∧
      M u (Z a) = d ∧ ∀ r : ℝ, 0 ≤ r →
        X (Z a) (u + physT (sGap Y y a) r) = sGap Y y a r) →
    (∫ a, M (H (Z a)) (Z a) - M u (Z a) ∂P) = 0 ∧
    (∫ a, Q (H (Z a)) (Z a) - Q u (Z a) ∂P) = 0 := by
  intro b M Q H hgood
  have hga : Adapted 𝓕 (fun t a => sGap Y y a t) := by
    intro t
    simp only [sGap,Real.toNNReal_coe]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (ha t).measurable)
  obtain ⟨τ,hτ,hfirst⟩ := contact_stop u v x I k hε hga (continuous_sGap hY y)
  obtain ⟨C,R,hb⟩ := test_bounds b σ x k hc
  let T := fun s a => u + sTphys Y y s a
  have hM₀ (a : Λ) : logM Y n y m σ 0 a = 0 := by simp [logM,h0]
  have hB₀ (a : Λ) : logM Y n y m σ 0 a ^ 2 - logA Y n y σ 0 a = 0 := by
    simp [hM₀,logA]
  refine transfer_centered (L := logM Y n y m σ)
    (B := fun s a => logM Y n y m σ s a ^ 2 - logA Y n y σ s a)
    (fun a => (continuous_log_tests hY n y m σ a).1) hM₀
    (fun a => (continuous_log_tests hY n y m σ a).2) hB₀ hY hm hτ Z M Q u H T d C R ?_
  filter_upwards [hgood] with a h
  obtain ⟨hC,hn,hx,hi,hu,hI,hd,he⟩ := h
  have hh : cap X k (H (Z a)) (Z a) = (T (τ a) a : ℝ) := by
    unfold T; rw [NNReal.coe_add,coe_sT]
    apply identify_contact huv hc hu hC hi hy hY he
    rw [hx,hI]
    exact hfirst a
  have hs : (T (τ a) a : ℝ) ≤ (exitT (control X) k (Z a) : ℝ) := by
    rw [← hh]
    exact min_le_right _ _
  have hcap : cap X k (H (Z a)) (Z a) = cap X k (T (τ a) a) (Z a) :=
    hh.trans (min_eq_left hs).symm
  have hM : M (H (Z a)) (Z a) = M (T (τ a) a) (Z a) := congrArg
    (correctedTest b σ n (X (Z a))) hcap
  refine ⟨hb _ hn hx hi n,hd,hM,?_,fun t ht => ?_⟩
  · unfold Q
    rw [hM,hcap]
  · apply contact_increments hu hC hy hY (h0 a) he m σ n t
    have hle : T t a ≤ T (τ a) a := add_le_add le_rfl (monotone_sTphys hY y a ht)
    have h' := (NNReal.coe_le_coe.mpr hle).trans hs
    unfold T at h'; rwa [NNReal.coe_add,coe_sT] at h'

end IGBlueprint.Lib.N1_1.GapCutoff
