import IGBlueprint.Lib.PrintedR4AEndFamily
import IGBlueprint.Lib.PrintedR4AEndShift

/-!
# The added force point after the clock time

The distance from the driving function to the added point, over all levels, the equation of the
added point, and the equation of the driving function with the added point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open QuantumZipper.RS (realDrift realDrift_of_le)
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndMart
  IGBlueprint.PrintedIV.EndSigma IGBlueprint.PrintedIV.EndPoint IGBlueprint.PrintedIV.EndShift

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {B W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω}
  {T : ℕ → Ω → ℝ≥0∞}
variable (c : Ctx a α β z xL xR ρL ρR P 𝓕 𝓖 B W VL VR ζ G H T)

theorem tau_lt_sig_level (n : ℕ) (q : ℝ≥0) {ω : Ω} (hω : ω ∈ H) (k : ℕ) {s : ℝ≥0}
    (hs : s ≤ sg c n q k ω) : s ≤ tau H T (n + k) ω ∧ (s : ℝ≥0∞) < ζ ω := by
  have h1 : s ≤ sig H T z B W VL VR xL xR (n + k) ω := hs.trans ((fam c n q k).σ_le _ ω)
  have h2 : s ≤ tau H T (n + k) ω := h1.trans (sig_le_tau _ _)
  exact ⟨h2, lt_of_le_of_lt (ENNReal.coe_le_coe.2 h2) (tau_lt c.h (n + k) hω)⟩

theorem clock_tau_le (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) : (clock c).tau n q ω ≤ sg c n q k ω :=
  (fam c n q k).tau_le_σ _ ω

/-- The side of the added point. -/
def sd (n : ℕ) (q : ℝ≥0) (ω : Ω) : ℝ := (fam c n q 0).side ω

theorem side_fam (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) : (fam c n q k).side ω = sd c n q ω :=
  In.side_eq (ext_fam c n q (Nat.zero_le k) ω)

theorem sd_or (n : ℕ) (q : ℝ≥0) (ω : Ω) : sd c n q ω = 1 ∨ sd c n q ω = -1 :=
  (fam c n q 0).side_or ω

theorem sg_eq (n : ℕ) (q : ℝ≥0) (k : ℕ) (ω : Ω) :
    sg c n q k ω = (fam c n q k).σ (sd c n q ω) ω := by
  unfold sg
  rw [side_fam]

/-- The distance from the driving function to the added point, at any level which reaches `s`. -/
def uinf (n : ℕ) (q : ℝ≥0) (ω : Ω) (s : ℝ≥0) : ℝ :=
  if h : ∃ k, s ≤ sg c n q k ω then (fam c n q (Nat.find h)).U (sd c n q ω) s ω else 0

theorem uinf_eq (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} {s : ℝ≥0} (hs : s ≤ sg c n q k ω) :
    uinf c n q ω s = (fam c n q k).U (sd c n q ω) s ω := by
  have h : ∃ k, s ≤ sg c n q k ω := ⟨k, hs⟩
  rw [uinf, dif_pos h]
  have h1 := Nat.find_spec h
  have h2 := In.U_eq (ext_fam c n q (Nat.find_min' h hs) ω) (s := s) h1
  rw [side_fam] at h2
  exact h2.symm

theorem U_pos (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} {s : ℝ≥0} (h1 : (clock c).tau n q ω ≤ s)
    (h2 : s ≤ sg c n q k ω) : 0 < (fam c n q k).U (sd c n q ω) s ω
      ∧ (fam c n q k).δ ≤ (fam c n q k).U (sd c n q ω) s ω := by
  have h := ((fam c n q k).good_of_le (ω := ω) (s := s) h1 h2).2.2
  rw [side_fam] at h
  have := (fam c n q k).δ_pos
  exact ⟨by linarith, by linarith⟩

/-- **The equation of the distance to the added point after the clock time.** -/
theorem U_eqn (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0}
    (h1 : (clock c).tau n q ω ≤ s) (h2 : s ≤ sg c n q k ω) :
    (fam c n q k).U (sd c n q ω) s ω
      = (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω) ω
        - sd c n q ω * (W s ω - W ((clock c).tau n q ω) ω)
        + ∫ r in ((clock c).tau n q ω : ℝ)..s,
            2 / (fam c n q k).U (sd c n q ω) r.toNNReal ω := by
  set τ := (clock c).tau n q ω with hτ
  set e := sd c n q ω with he
  set I := fam c n q k with hI
  have hIτ : I.τ ω = τ := rfl
  have hst := (tau_lt_sig_level c n q hω k h2).1
  have hW : I.Wt s ω = W s ω := by
    change wS H T W (n + k) s ω = W s ω
    unfold wS stp
    rw [if_pos hω, min_eq_left hst]
  have hWτ : I.Wt τ ω = W τ ω := by
    change wS H T W (n + k) τ ω = W τ ω
    unfold wS stp
    rw [if_pos hω, min_eq_left (h1.trans hst)]
  have hXp : I.Xp e s ω = I.U e τ ω - e * (W s ω - W τ ω) := by
    unfold In.Xp
    rw [hIτ, min_eq_right h1, hW, hWτ, I.U_le_tau e (s := τ) (ω := ω) le_rfl]
  have hint : ∀ x y : ℝ, IntervalIntegrable (EndPicard.gate I.τ (realDrift I.δ) (I.U e) ω)
      volume x y := fun x y =>
    EndPicard.intervalIntegrable_gate (QuantumZipper.RS.lipschitz_realDrift I.δ_pos).continuous
      (fun v => QuantumZipper.RS.abs_realDrift_le I.δ_pos v)
      ω (I.cU e ω) x y
  have h0 : ∫ r in (0 : ℝ)..τ, EndPicard.gate I.τ (realDrift I.δ) (I.U e) ω r = 0 := by
    rw [intervalIntegral.integral_of_le τ.coe_nonneg]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    exact if_neg (not_lt.2 (by rw [hIτ]; exact hr.2))
  have h3 : ∫ r in (τ : ℝ)..s, EndPicard.gate I.τ (realDrift I.δ) (I.U e) ω r
      = ∫ r in (τ : ℝ)..s, 2 / I.U e r.toNNReal ω := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le (NNReal.coe_le_coe.2 h1)] at hr
    have hr1 : τ ≤ r.toNNReal :=
      (Real.toNNReal_coe.symm.trans_le (Real.toNNReal_le_toNNReal hr.1.le))
    have hr2 : r.toNNReal ≤ sg c n q k ω :=
      (Real.toNNReal_le_iff_le_coe.2 hr.2).trans h2
    unfold EndPicard.gate
    rw [hIτ, if_pos hr.1, realDrift_of_le (U_pos c n q hr1 hr2).2]
  rw [I.eqU e s ω, hXp, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 τ) (hint τ s),
    h0, zero_add, h3]

/-- The added point, measured from the driving function at the clock time. -/
def vA (n : ℕ) (q : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ := fun t =>
  sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) t
    + sd c n q ω * uinf c n q ω ((clock c).tau n q ω + t)

theorem gap_eq (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    vA c n q ω t - sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) t
      = sd c n q ω * (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω + t) ω := by
  unfold vA
  rw [uinf_eq c n q ht, add_sub_cancel_left]

theorem sd_sq (n : ℕ) (q : ℝ≥0) (ω : Ω) : sd c n q ω * sd c n q ω = 1 := by
  rcases sd_or c n q ω with h | h <;> rw [h] <;> norm_num

theorem gap_ne (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    vA c n q ω t - sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) t ≠ 0 := by
  rw [gap_eq c n q ht]
  refine mul_ne_zero (fun h => ?_) (U_pos c n q le_self_add ht).1.ne'
  have := sd_sq c n q ω
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem cont_gap_inv (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    ContinuousOn (fun u : ℝ => (sd c n q ω
      * (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω + u.toNNReal) ω)⁻¹)
      (uIcc (0 : ℝ) t) := by
  refine ContinuousOn.inv₀ ?_ fun u hu => ?_
  · exact (continuous_const.mul (((fam c n q k).cU (sd c n q ω) ω).comp
      (continuous_const.add continuous_real_toNNReal))).continuousOn
  · rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' : (clock c).tau n q ω + u.toNNReal ≤ sg c n q k ω :=
      (add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hu.2) _).trans ht
    have h := gap_ne c n q hu'
    rwa [gap_eq c n q hu'] at h

theorem intg_gap (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    IntervalIntegrable (fun u : ℝ =>
      (sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) u.toNNReal
        - vA c n q ω u.toNNReal)⁻¹) volume 0 t := by
  refine ((cont_gap_inv c n q ht).intervalIntegrable.neg).congr fun u hu => ?_
  rw [uIoc_of_le t.coe_nonneg] at hu
  have hu' : (clock c).tau n q ω + u.toNNReal ≤ sg c n q k ω :=
    (add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hu.2) _).trans ht
  simp only [Pi.neg_apply]
  rw [← neg_sub (vA c n q ω u.toNNReal), inv_neg, gap_eq c n q hu']

/-- **The equation of the added point.** -/
theorem vA_eq (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    vA c n q ω t = vA c n q ω 0 + ∫ u in (0 : ℝ)..t,
      2 / (vA c n q ω u.toNNReal
        - sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) u.toNNReal) := by
  set τ := (clock c).tau n q ω with hτ
  set e := sd c n q ω with he
  have he2 : e * e = 1 := sd_sq c n q ω
  have h0 : vA c n q ω 0 = e * (fam c n q k).U e τ ω := by
    unfold vA sh
    rw [← hτ, ← he, add_zero, sub_self, zero_add,
      uinf_eq c n q (k := k) (le_self_add.trans ht)]
  have hI : ∫ u in (0 : ℝ)..t, 2 / (vA c n q ω u.toNNReal
        - sh τ (W τ ω) (W · ω) u.toNNReal)
      = e * ∫ r in (τ : ℝ)..((τ + t : ℝ≥0) : ℝ), 2 / (fam c n q k).U e r.toNNReal ω := by
    rw [← integral_shift τ t (fun r => 2 / (fam c n q k).U e r ω),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' : τ + u.toNNReal ≤ sg c n q k ω :=
      (add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hu.2) _).trans ht
    try simp only []
    rw [gap_eq c n q hu', ← he]
    have h1 : e⁻¹ = e := inv_eq_of_mul_eq_one_right he2
    rw [div_eq_mul_inv, mul_inv, h1, div_eq_mul_inv]
    ring
  have hU := U_eqn c n q hω (k := k) (s := τ + t) le_self_add ht
  rw [← hτ, ← he] at hU
  rw [hI, h0]
  unfold vA sh
  rw [← hτ, ← he, uinf_eq c n q ht, hU]
  linear_combination (-(W (τ + t) ω - W τ ω)) * he2

theorem cont_vA (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {S : ℝ≥0∞}
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → (clock c).tau n q ω + t ≤ sg c n q k ω) :
    ContinuousOn (vA c n q ω) {t : ℝ≥0 | (t : ℝ≥0∞) < S} := by
  have hw : ContinuousOn (fun s => W s ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} :=
    (c.S.path ω (c.h.sub hω)).2.2.2.1
  have hadd : Continuous fun t : ℝ≥0 => (clock c).tau n q ω + t := continuous_const.add continuous_id
  have h1 : ContinuousOn (sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω))
      {t : ℝ≥0 | (t : ℝ≥0∞) < S} :=
    (hw.comp hadd.continuousOn fun t ht => (tau_lt_sig_level c n q hω k (hS t ht)).2).sub
      continuousOn_const
  have h2 : Continuous fun t => (fam c n q k).U (sd c n q ω) ((clock c).tau n q ω + t) ω :=
    ((fam c n q k).cU _ ω).comp hadd
  refine (h1.add (continuousOn_const.mul h2.continuousOn (f := fun _ => sd c n q ω))).congr
    fun t ht => ?_
  unfold vA
  rw [uinf_eq c n q (hS t ht)]
  rfl

end IGBlueprint.PrintedIV.EndFamily
