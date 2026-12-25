import IGBlueprint.Lib.PrintedR4AEndAdded
import IGBlueprint.Lib.PrintedR4AEndInsert
import IGBlueprint.Lib.PrintedR4AEndOrder

/-!
# The paths after the clock time solve the equations with the added force point

The driving function after the clock time satisfies its equation with the added driver, the added
point stays in its place among the old points, and the word at the clock time is good.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndMart
  IGBlueprint.PrintedIV.EndSigma IGBlueprint.PrintedIV.EndShift

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {B W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω}
  {T : ℕ → Ω → ℝ≥0∞}
variable (c : Ctx a α β z xL xR ρL ρR P 𝓕 𝓖 B W VL VR ζ G H T)

/-- A process after the clock time, measured from the driving function at the clock time. -/
def wr (n : ℕ) (q : ℝ≥0) (ω : Ω) (f : ℝ≥0 → Ω → ℝ) : ℝ≥0 → ℝ :=
  sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (f · ω)

/-- The word of the old force points at the clock time. -/
def wd (n : ℕ) (q : ℝ≥0) (ω : Ω) : MWord nL nR :=
  word (W · ω) (fun i => (VL i · ω)) (fun j => (VR j · ω)) ((clock c).tau n q ω)

theorem shifted_at (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {S : ℝ≥0∞}
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → (clock c).tau n q ω + t ≤ sg c n q k ω) :
    Shifted ρL ρR (wd c n q ω) (wr c n q ω W) (fun i => wr c n q ω (VL i))
      (fun j => wr c n q ω (VR j)) S :=
  shifted (c.S.path ω (c.h.sub hω))
    (tau_lt_sig_level c n q hω k (clock_tau_le c n q k ω)).2
    fun t ht => (tau_lt_sig_level c n q hω k (hS t ht)).2

/-- **The equation of the driving function after the clock time.** -/
theorem driver (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {t : ℝ≥0}
    (ht : (clock c).tau n q ω + t ≤ sg c n q k ω) :
    wr c n q ω W t = Real.sqrt a * X c n q ω t
      + (∑ i, ∫ u in (0 : ℝ)..t,
          ρL i / (wr c n q ω W u.toNNReal - wr c n q ω (VL i) u.toNNReal))
      + (∑ j, ∫ u in (0 : ℝ)..t,
          ρR j / (wr c n q ω W u.toNNReal - wr c n q ω (VR j) u.toNNReal))
      + ∫ u in (0 : ℝ)..t,
          2 * α * Real.sqrt a / (wr c n q ω W u.toNNReal - vA c n q ω u.toNNReal) := by
  set τ := (clock c).tau n q ω with hτ
  set e := sd c n q ω with he
  set I := fam c n q k with hI
  set s := τ + t with hs
  have hG : ω ∈ G := c.h.sub hω
  have hτs : τ ≤ s := le_self_add
  have hτs' : (τ : ℝ) ≤ s := NNReal.coe_le_coe.2 hτs
  obtain ⟨hsT, hsζ⟩ := tau_lt_sig_level c n q hω k (s := s) ht
  obtain ⟨hτT, hτζ⟩ := tau_lt_sig_level c n q hω k (s := τ) (clock_tau_le c n q k ω)
  have hres : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 s →
      IntervalIntegrable f volume 0 τ := fun hf => hf.mono_set (by
    rw [uIcc_of_le τ.coe_nonneg, uIcc_of_le s.coe_nonneg]
    exact Icc_subset_Icc_right hτs')
  have hsplit : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 s →
      (∫ r in (0 : ℝ)..s, f r) - ∫ r in (0 : ℝ)..τ, f r = ∫ r in (τ : ℝ)..s, f r :=
    fun hf => intervalIntegral.integral_interval_sub_left hf (hres hf)
  obtain ⟨-, -, -, -, -, -, -, hint, -⟩ := c.S.path ω hG
  have hiL : ∀ i, IntervalIntegrable
      (fun r : ℝ => ρL i / (W r.toNNReal ω - VL i r.toNNReal ω)) volume 0 s := fun i => by
    simpa only [div_eq_mul_inv] using ((hint s hsζ).1 i).1.const_mul (ρL i)
  have hiR : ∀ j, IntervalIntegrable
      (fun r : ℝ => ρR j / (W r.toNNReal ω - VR j r.toNNReal ω)) volume 0 s := fun j => by
    simpa only [div_eq_mul_inv] using ((hint s hsζ).2 j).1.const_mul (ρR j)
  have hcthf : ∀ w : ℂ, 0 < w.im → ContinuousAt (thf α β) w := fun w hw => by
    have hi : ContinuousAt (fun x : ℂ => x⁻¹) w := continuousAt_inv₀ (ne_zero_of_im hw)
    have hre : ContinuousAt (fun x : ℂ => (x⁻¹).re) w := Complex.continuous_re.continuousAt.comp hi
    have him : ContinuousAt (fun x : ℂ => (x⁻¹).im) w := Complex.continuous_im.continuousAt.comp hi
    exact continuousAt_const.mul ((continuousAt_const.mul him).sub (continuousAt_const.mul hre))
  set g : ℝ → ℝ := fun r => thf α β (xiS H T z W (n + k) r.toNNReal ω) with hg
  have hgc : Continuous g := cont_comp c.S c.h (thf α β) hcthf (n + k) ω
  have hthf : ∀ u : ℝ≥0, u ≤ s →
      (∫ r in (0 : ℝ)..u, thf α β (fwdMap (fun v => W v.toNNReal ω) r z))
        = ∫ r in (0 : ℝ)..u, g r := fun u hu => by
    have h1 : (∫ r in (0 : ℝ)..u, thf α β (fwdMap (fun v => W v.toNNReal ω) r z))
        = ∫ r in (0 : ℝ)..u, thf α β (flow z W ω r.toNNReal) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le u.coe_nonneg] at hr
      simp only [flow, Real.coe_toNNReal r hr.1]
    rw [h1, int_flow (thf α β) (n + k) hω (hu.trans hsT)]
  have hUc : Continuous fun r : ℝ => I.U e r.toNNReal ω :=
    (I.cU e ω).comp continuous_real_toNNReal
  set h : ℝ → ℝ := fun r => 2 * α * Real.sqrt a / (e * I.U e r.toNNReal ω) with hh
  have hUpos : ∀ r ∈ uIcc (τ : ℝ) s, 0 < I.U e r.toNNReal ω
      ∧ I.δ ≤ I.U e r.toNNReal ω := fun r hr => by
    rw [uIcc_of_le hτs'] at hr
    have h1 : τ ≤ r.toNNReal := Real.toNNReal_coe.symm.trans_le (Real.toNNReal_le_toNNReal hr.1)
    have h2 : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    exact U_pos c n q h1 (h2.trans ht)
  have he0 : e ≠ 0 := fun h0 => by
    have := sd_sq c n q ω
    rw [← he, h0, mul_zero] at this
    exact zero_ne_one this
  have hih : IntervalIntegrable h volume τ s :=
    (ContinuousOn.div continuousOn_const (continuous_const.mul hUc).continuousOn
      fun r hr => mul_ne_zero he0 (hUpos r hr).1.ne').intervalIntegrable
  have hadd : ∫ u in (0 : ℝ)..t,
      2 * α * Real.sqrt a / (wr c n q ω W u.toNNReal - vA c n q ω u.toNNReal)
        = - ∫ r in (τ : ℝ)..s, h r := by
    rw [← intervalIntegral.integral_neg, hs,
      ← integral_shift τ t (fun v => -(2 * α * Real.sqrt a / (e * I.U e v ω)))]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' : τ + u.toNNReal ≤ sg c n q k ω :=
      (add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hu.2) _).trans ht
    have hgap : wr c n q ω W u.toNNReal - vA c n q ω u.toNNReal
        = -(e * I.U e (τ + u.toNNReal) ω) := by
      rw [← neg_sub]
      exact congrArg Neg.neg (gap_eq c n q hu')
    try simp only []
    rw [hgap, div_neg]
  have hth : ∫ r in (τ : ℝ)..s, th c n q k ω r
      = (∫ r in (τ : ℝ)..s, g r) + ∫ r in (τ : ℝ)..s, 2 * α / (e * I.U e r.toNNReal ω) := by
    have hi2 : IntervalIntegrable (fun r : ℝ => 2 * α / (e * I.U e r.toNNReal ω)) volume τ s :=
      (ContinuousOn.div continuousOn_const (continuous_const.mul hUc).continuousOn
        fun r hr => mul_ne_zero he0 (hUpos r hr).1.ne').intervalIntegrable
    rw [← intervalIntegral.integral_add (hgc.intervalIntegrable _ _) hi2]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le hτs'] at hr
    have h1 : τ < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hr.1
    have h2 : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h3 : r.toNNReal ≤ I.σ (I.side ω) ω := by
      rw [side_fam, ← he]
      exact (h2.trans ht).trans_eq (sg_eq c n q k ω)
    have hδ : I.δ ≤ I.U e r.toNNReal ω := (U_pos c n q h1.le (h2.trans ht)).2
    have hsd : I.side ω = e := side_fam c n q k ω
    change I.θ α β r.toNNReal ω = _
    unfold In.θ In.Fe
    rw [if_pos ⟨h1, h3⟩, hsd, max_eq_left hδ]
    rfl
  have hX : X c n q ω t = B s ω - B τ ω + ∫ r in (τ : ℝ)..s, th c n q k ω r :=
    X_eq c n q k ω ht
  have hsa : Real.sqrt a * (∫ r in (τ : ℝ)..s, 2 * α / (e * I.U e r.toNNReal ω))
      = ∫ r in (τ : ℝ)..s, h r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hh]
    ring
  have hsumL : ∀ i, ∫ u in (0 : ℝ)..t,
      ρL i / (wr c n q ω W u.toNNReal - wr c n q ω (VL i) u.toNNReal)
        = (∫ r in (0 : ℝ)..s, ρL i / (W r.toNNReal ω - VL i r.toNNReal ω))
          - ∫ r in (0 : ℝ)..τ, ρL i / (W r.toNNReal ω - VL i r.toNNReal ω) := fun i => by
    rw [hsplit (hiL i), hs, ← integral_shift τ t (fun v => ρL i / (W v ω - VL i v ω))]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [wr, sh, ← hτ, sub_sub_sub_cancel_right]
  have hsumR : ∀ j, ∫ u in (0 : ℝ)..t,
      ρR j / (wr c n q ω W u.toNNReal - wr c n q ω (VR j) u.toNNReal)
        = (∫ r in (0 : ℝ)..s, ρR j / (W r.toNNReal ω - VR j r.toNNReal ω))
          - ∫ r in (0 : ℝ)..τ, ρR j / (W r.toNNReal ω - VR j r.toNNReal ω) := fun j => by
    rw [hsplit (hiR j), hs, ← integral_shift τ t (fun v => ρR j / (W v ω - VR j v ω))]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [wr, sh, ← hτ, sub_sub_sub_cancel_right]
  have e1 := c.S.eqn ω hG s hsζ
  have e2 := c.S.eqn ω hG τ hτζ
  rw [hthf s le_rfl] at e1
  rw [hthf τ hτs] at e2
  have e3 := hsplit (f := g) (hgc.intervalIntegrable _ _)
  have hw : wr c n q ω W t = W s ω - W τ ω := rfl
  simp only [hsumL, hsumR, Finset.sum_sub_distrib]
  rw [hw, hadd, hX, hth, ← hsa, e1, e2, ← e3]
  ring

/-- The added point starts on its own side, away from the driving function. -/
theorem vA_zero (n : ℕ) (q : ℝ≥0) (ω : Ω) :
    0 < sd c n q ω * vA c n q ω 0 := by
  have hτ := clock_tau_le c n q 0 ω
  have h0 : (clock c).tau n q ω + 0 ≤ sg c n q 0 ω := by rwa [add_zero]
  have h1 := gap_eq c n q h0
  rw [add_zero] at h1
  have h2 : sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) 0 = 0 := by
    unfold sh
    rw [add_zero, sub_self]
  rw [h2, sub_zero] at h1
  rw [h1, ← mul_assoc, sd_sq, one_mul]
  exact (U_pos c n q le_rfl hτ).1

/-- An old force point and the added point keep the order which they have at the clock time. -/
theorem order_added (n : ℕ) (q : ℝ≥0) {k : ℕ} {ω : Ω} (hω : ω ∈ H) {S : ℝ≥0∞}
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → (clock c).tau n q ω + t ≤ sg c n q k ω)
    {v : ℝ≥0 → ℝ} {x : ℝ}
    (hv : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S →
      IntervalIntegrable (fun s : ℝ => (wr c n q ω W s.toNNReal - v s.toNNReal)⁻¹) volume 0 t ∧
        v t = x + ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - wr c n q ω W s.toNNReal))
    (hsign : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → 0 ≤ sd c n q ω * (v t - wr c n q ω W t))
    (hcol : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < S
      ∧ wr c n q ω W s.toNNReal = v s.toNNReal} = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S) :
    (x ≤ vA c n q ω 0 → v t ≤ vA c n q ω t) ∧ (vA c n q ω 0 ≤ x → vA c n q ω t ≤ v t) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) t, ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < S := fun u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) ht
  have hode : ∀ (f : ℝ≥0 → ℝ) (y : ℝ),
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < S →
        f u = y + ∫ s in (0 : ℝ)..u, 2 / (f s.toNNReal - wr c n q ω W s.toNNReal)) →
      ∀ u ∈ Icc (0 : ℝ) t, f u.toNNReal
        = y + ∫ s in (0 : ℝ)..u, 2 / (f s.toNNReal - wr c n q ω W s.toNNReal) := by
    intro f y hf u hu
    have h := hf _ (hmem u hu)
    rwa [Real.coe_toNNReal u hu.1] at h
  have h1 := hode v x fun u hu => (hv u hu).2
  have h2 := hode (vA c n q ω) (vA c n q ω 0) fun u hu => vA_eq c n q hω (hS u hu)
  have i1 := (hv t ht).1
  have i2 := intg_gap c n q (hS t ht)
  have p1 : ∀ u ∈ Icc (0 : ℝ) t,
      0 ≤ sd c n q ω * (v u.toNNReal - wr c n q ω W u.toNNReal) := fun u hu =>
    hsign _ (hmem u hu)
  have p2 : ∀ u ∈ Icc (0 : ℝ) t,
      0 ≤ sd c n q ω * (vA c n q ω u.toNNReal - wr c n q ω W u.toNNReal) := fun u hu => by
    have h := gap_eq c n q (hS _ (hmem u hu))
    change vA c n q ω u.toNNReal - wr c n q ω W u.toNNReal = _ at h
    rw [h, ← mul_assoc, sd_sq, one_mul]
    exact (U_pos c n q le_self_add (hS _ (hmem u hu))).1.le
  have n1 : ∀ᵐ u : ℝ, u ∈ Icc (0 : ℝ) t → v u.toNNReal ≠ wr c n q ω W u.toNNReal := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcol] with u hu hut heq
    exact hu ⟨hut.1, hmem u hut, heq.symm⟩
  have n2 : ∀ᵐ u : ℝ, u ∈ Icc (0 : ℝ) t →
      vA c n q ω u.toNNReal ≠ wr c n q ω W u.toNNReal :=
    ae_of_all _ fun u hu heq => gap_ne c n q (hS _ (hmem u hu)) (sub_eq_zero.2 heq)
  have ht' : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  constructor
  · intro hx
    have h := EndSigma.le_of_ode (sd_or c n q ω) h1 h2 i1 i2 p1 p2 n1 n2 hx t.coe_nonneg t ht'
    simpa only [Real.toNNReal_coe] using h
  · intro hx
    have h := EndSigma.le_of_ode (sd_or c n q ω) h2 h1 i2 i1 p2 p1 n2 n1 hx t.coe_nonneg t ht'
    simpa only [Real.toNNReal_coe] using h

end IGBlueprint.PrintedIV.EndFamily
