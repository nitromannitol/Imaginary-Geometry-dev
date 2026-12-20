import IGBlueprint.Lib.N1_1Transport
import IGBlueprint.Lib.N1_1Adapt

/-! Identification of the sampled tests, including times before contact. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω Λ : Type*} {X : Ω → ℝ → ℝ} {ω : Ω} {u v : ℝ≥0} {k n : ℕ} {ε : ℝ}
    {Y : ℝ≥0 → Λ → ℝ} {a : Λ} {y : ℝ}

theorem identify_contact (huv : u ≤ v)
    (hc : ∀ w, Continuous (control X · w)) (hu : u ≤ exitT (control X) k ω)
    (hcX : Continuous (X ω))
    (hi : ∀ t : ℝ≥0, IntervalIntegrable (fun r => (X ω r)⁻¹) volume 0 t)
    (hy : 0 < y) (hY : ∀ d, Continuous (Y · d))
    (hx : ∀ r : ℝ, 0 ≤ r → X ω (u + physT (sGap Y y a) r) = sGap Y y a r)
    {τ : ℝ≥0}
    (hl : IsLeast {s | 0 ≤ contactScore u v (X ω 0) (∫ t in (0 : ℝ)..u, (X ω t)⁻¹)
      k ε (sGap Y y a) s} τ) :
    cap X k (hittingBtwn (fun (t : ℝ≥0) w => X w t) (Iic ε) u v ω) ω =
      u + physT (sGap Y y a) τ := by
  let g := sGap Y y a
  let T (s : ℝ≥0) := u + sTphys Y y s a
  have hg : Continuous g := continuous_sGap hY y a
  have hT : Continuous T := continuous_const.add
    (continuous_real_toNNReal.comp ((continuous_physT hg).comp NNReal.continuous_coe))
  have he (s : ℝ≥0) : (T s : ℝ) = u + physT g s := by unfold T; rw [NNReal.coe_add, coe_sT]
  have h0 : T 0 = u := by simp [T,sTphys,physT]
  have hm : Monotone T := fun _ _ h =>
    add_le_add le_rfl (monotone_sTphys hY y a h)
  have hi' : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun r => (X ω r)⁻¹) volume 0 (u + t) :=
    fun t ht => hi ⟨u + t, add_nonneg u.2 ht⟩
  have hw : IsLeast {s | (v ≤ T s ∨ (k : ℝ≥0) ≤ T s) ∨
        X ω (T s) ≤ ε ∨ (k : ℝ) ≤ control X (T s) ω} τ := by
    convert hl using 1
    ext s
    have h₁ : (v ≤ T s) ↔ (v : ℝ) ≤ u + physT g s := by rw [← he,NNReal.coe_le_coe]
    have h₂ : ((k : ℝ≥0) ≤ T s) ↔ (k : ℝ) ≤ u + physT g s := by
      rw [← he, ← NNReal.coe_natCast,NNReal.coe_le_coe]
    have h₃ := tail_reciprocal hg (fun r => sGap_pos hy a r) hcX hx s hi'
    simp only [mem_setOf_eq, contactScore_nonneg,h₁,h₂,control,he,h₃,g,hx s s.2]
  have hh := first_contact_time huv hc hu hT h0 hm hw
  unfold cap
  rw [← NNReal.coe_min,hh,he]

theorem contact_increments (hu : u ≤ exitT (control X) k ω)
    (hcX : Continuous (X ω))
    (hy : 0 < y) (hY : ∀ d, Continuous (Y · d)) (h0 : Y 0 a = 0)
    (hx : ∀ r : ℝ, 0 ≤ r → X ω (u + physT (sGap Y y a) r) = sGap Y y a r)
    (m σ : ℝ) (n : ℕ) (s : ℝ≥0)
    (hs : u + physT (sGap Y y a) s ≤ (exitT (control X) k ω : ℝ)) :
    let b := m + σ^2/2
    let t := u + sTphys Y y s a
    let M := fun r => correctedTest b σ n (X ω) (cap X k r ω)
    let Q := fun r => M r ^ 2 - testClock σ n (X ω) (cap X k r ω)
    M t = M u + logM Y n y m σ s a ∧
    Q t = Q u + (logM Y n y m σ s a ^ 2 - logA Y n y σ s a) +
      2 * M u * logM Y n y m σ s a := by
  intro b t M Q
  have he : cap X k t ω = (u : ℝ) + physT (sGap Y y a) s := by
    rw [cap, show (t : ℝ) = (u : ℝ) + physT (sGap Y y a) s by
      unfold t; rw [NNReal.coe_add,coe_sT], min_eq_left hs]
  have he₀ : cap X k u ω = (u : ℝ) := min_eq_left (NNReal.coe_le_coe.mpr hu)
  obtain ⟨hM,hA⟩ := tail_logs hcX hy hY h0 hx n m σ s
  have eM : M t = M u + logM Y n y m σ s a := by
    unfold M
    rw [he,he₀]
    exact hM
  refine ⟨eM,?_⟩
  unfold Q
  rw [eM,he,he₀,hA]
  ring

end IGBlueprint.Lib.N1_1.GapCutoff
