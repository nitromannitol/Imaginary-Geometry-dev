import IGBlueprint.Lib.PrintedR4AEndData
import IGBlueprint.Lib.PrintedR4AEndReal

/-!
# The arguments of the force points along a path

Each of them is monotone.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen
  IGBlueprint.PrintedIV.EndReal

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

/-- `-1` on the left, `1` on the right. -/
def sg : Fin nL ⊕ Fin nR → ℝ := Sum.elim (fun _ => -1) fun _ => 1

/-- `g_r z - V_i(r)`. -/
def zf (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (i : Fin nL ⊕ Fin nR) (ω : Ω) (r : ℝ) : ℂ :=
  flow z W ω r.toNNReal + (W r.toNNReal ω : ℂ) - (vv VL VR i r.toNNReal ω : ℂ)

theorem zf_im (i : Fin nL ⊕ Fin nR) (ω : Ω) (r : ℝ) :
    (zf z W VL VR i ω r).im = (flow z W ω r.toNNReal).im := by
  simp [zf]

theorem arg_mem {w : ℂ} (hw : 0 < w.im) : 0 < w.arg ∧ w.arg < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) fun h => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')⟩
  exact hw.ne' (Complex.arg_eq_zero_iff.1 h.symm).2

theorem drf_eq (a α β : ℝ) {w : ℂ} (hw : 0 < w.im) :
    drf a α β w = cc a α * (Real.cos w.arg / Real.sin w.arg * clk w)
      + Real.sqrt a * β * clk w := by
  have hw0 := ne_zero_of_im hw
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hq : Complex.normSq w ≠ 0 := (Complex.normSq_pos.2 hw0).ne'
  have hi := hw.ne'
  rw [Complex.cos_arg hw0, Complex.sin_arg, div_div_div_cancel_right₀ hn]
  unfold drf clk
  rw [Complex.inv_re, Complex.inv_im]
  field_simp
  try ring

theorem cc_pos {a α : ℝ} (ha : 0 < a) (hα : -((4 - a) / (2 * Real.sqrt a)) < α) : 0 < cc a α := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have h1 : (4 - a) / (2 * Real.sqrt a) * Real.sqrt a = (4 - a) / 2 := by field_simp
  have h2 := mul_lt_mul_of_pos_right hα hs
  rw [neg_mul, h1] at h2
  unfold cc
  linarith

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

omit h in
theorem im_flow_pos {ω : Ω} (hω : ω ∈ G) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ ω) :
    0 < (flow z W ω s).im :=
  Ito.im_fwdMap_pos_of_continuousOn (NNReal.coe_nonneg _) (contDr S hω hs) S.hz
    (exists_sol S hω hs) ⟨NNReal.coe_nonneg _, le_rfl⟩

omit S h in
theorem lt_of_le_toReal {s : ℝ≥0} {ω : Ω} (hs : (s : ℝ≥0∞) < ζ ω) {r : ℝ} (hr : r ≤ s) :
    (r.toNNReal : ℝ≥0∞) < ζ ω :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr)) hs

/-- A function of the flow which is continuous in the upper half plane, along the path. -/
theorem intg_flow (f : ℂ → ℝ) (hf : ∀ w : ℂ, 0 < w.im → ContinuousAt f w) {ω : Ω} (hω : ω ∈ G)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ ω) :
    ContinuousOn (fun r : ℝ => f (flow z W ω r.toNNReal)) (Icc 0 (s : ℝ)) := by
  intro r hr
  have hc : ContinuousOn (fun r : ℝ => flow z W ω r.toNNReal) (Icc 0 (s : ℝ)) :=
    (contF S hω).comp continuous_real_toNNReal.continuousOn fun r hr =>
      lt_of_le_toReal hs hr.2
  exact ContinuousAt.comp_continuousWithinAt (g := f)
    (f := fun r : ℝ => flow z W ω r.toNNReal) (x := r)
    (hf _ (im_flow_pos S hω (lt_of_le_toReal hs hr.2))) (hc r hr)

theorem cont_inv_flow {ω : Ω} (hω : ω ∈ G) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ ω) :
    ContinuousOn (fun r : ℝ => (2 : ℂ) / flow z W ω r.toNNReal) (Icc 0 (s : ℝ)) := by
  have hc : ContinuousOn (fun r : ℝ => flow z W ω r.toNNReal) (Icc 0 (s : ℝ)) :=
    (contF S hω).comp continuous_real_toNNReal.continuousOn fun r hr =>
      lt_of_le_toReal hs hr.2
  exact continuousOn_const.div hc fun r hr =>
    ne_zero_of_im (im_flow_pos S hω (lt_of_le_toReal hs hr.2))

theorem zf_eqn (i : Fin nL ⊕ Fin nR) {ω : Ω} (hω : ω ∈ G) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (r.toNNReal : ℝ≥0∞) < ζ ω) :
    IntervalIntegrable (fun s : ℝ => (2 : ℂ) / flow z W ω s.toNNReal
        - ((2 / (vv VL VR i s.toNNReal ω - W s.toNNReal ω) : ℝ) : ℂ)) volume 0 r ∧
      zf z W VL VR i ω r = z - (xx xL xR i : ℂ) + ∫ s in (0 : ℝ)..r, ((2 : ℂ)
        / flow z W ω s.toNNReal
          - ((2 / (vv VL VR i s.toNNReal ω - W s.toNNReal ω) : ℝ) : ℂ)) := by
  have er : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
  have hode : IntervalIntegrable
        (fun s : ℝ => (W s.toNNReal ω - vv VL VR i s.toNNReal ω)⁻¹) volume 0 r ∧
      vv VL VR i r.toNNReal ω = xx xL xR i
        + ∫ s in (0 : ℝ)..r, 2 / (vv VL VR i s.toNNReal ω - W s.toNNReal ω) := by
    obtain ⟨-, -, -, -, -, -, -, hode, -⟩ := S.path ω hω
    have h1 := hode r.toNNReal hr
    rw [er] at h1
    rcases i with i | i
    · exact h1.1 i
    · exact h1.2 i
  have hi1 : IntervalIntegrable (fun s : ℝ => (2 : ℂ) / flow z W ω s.toNNReal) volume 0 r := by
    have := (cont_inv_flow S h hω hr).intervalIntegrable_of_Icc (μ := volume)
      (NNReal.coe_nonneg _)
    rwa [er] at this
  have hi2 : IntervalIntegrable
      (fun s : ℝ => 2 / (vv VL VR i s.toNNReal ω - W s.toNNReal ω)) volume 0 r := by
    refine (hode.1.const_mul (-2)).congr fun s _ => ?_
    rw [← neg_sub (vv VL VR i s.toNNReal ω), inv_neg, neg_mul_neg, div_eq_mul_inv]
  have hi2' : IntervalIntegrable
      (fun s : ℝ => ((2 / (vv VL VR i s.toNNReal ω - W s.toNNReal ω) : ℝ) : ℂ)) volume 0 r :=
    ⟨hi2.1.ofReal, hi2.2.ofReal⟩
  refine ⟨hi1.sub hi2', ?_⟩
  have hf := flow_eqn S h hω hr
  rw [er] at hf
  rw [intervalIntegral.integral_sub hi1 hi2', intervalIntegral.integral_ofReal]
  unfold zf
  rw [hf, hode.2]
  push_cast
  ring

/-- Each argument is monotone. -/
theorem arg_mono (i : Fin nL ⊕ Fin nR) {ω : Ω} (hω : ω ∈ G) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : (y.toNNReal : ℝ≥0∞) < ζ ω) :
    0 ≤ sg i * ((zf z W VL VR i ω y).arg - (zf z W VL VR i ω x).arg) := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hlt : ∀ r ≤ y, (r.toNNReal : ℝ≥0∞) < ζ ω := fun r hr =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hr)) hy
  set dz : ℝ → ℂ := fun s => (2 : ℂ) / flow z W ω s.toNNReal
    - ((2 / (vv VL VR i s.toNNReal ω - W s.toNNReal ω) : ℝ) : ℂ) with hdz
  have hI : ∀ r, 0 ≤ r → r ≤ y → IntervalIntegrable dz volume 0 r := fun r h0 hr =>
    (zf_eqn S h i hω h0 (hlt r hr)).1
  have hz : ∀ t ∈ Icc x y, zf z W VL VR i ω t = zf z W VL VR i ω x + ∫ s in x..t, dz s := by
    intro t ht
    have ht0 := hx.trans ht.1
    rw [(zf_eqn S h i hω ht0 (hlt t ht.2)).2, (zf_eqn S h i hω hx (hlt x hxy)).2,
      ← intervalIntegral.integral_interval_sub_left (hI t ht0 ht.2) (hI x hx hxy)]
    ring
  have hη := im_flow_pos S hω hy
  have him : ∀ t ∈ Icc x y, (flow z W ω y.toNNReal).im ≤ (zf z W VL VR i ω t).im := by
    intro t ht
    rw [zf_im]
    exact anti_im S hω (Real.toNNReal_le_toNNReal ht.2) hy
  rw [arg_sub hxy hη ((hI x hx hxy).symm.trans (hI y hy0 le_rfl)) hz him,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
  have hnull : ∀ᵐ s ∂volume.restrict (Icc x y),
      vv VL VR i s.toNNReal ω ≠ W s.toNNReal ω := by
    have h0 : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ω
        ∧ W s.toNNReal ω = vv VL VR i s.toNNReal ω} = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, hL, hR, -⟩ := S.path ω hω
      rcases i with i | i
      · exact hL i
      · exact hR i
    rw [ae_restrict_iff' measurableSet_Icc]
    refine measure_mono_null (fun s hs => ?_) h0
    simp only [mem_compl_iff, mem_setOf_eq, Classical.not_imp, not_not] at hs
    exact ⟨hx.trans hs.1.1, hlt s hs.1.2, hs.2.symm⟩
  filter_upwards [hnull, ae_restrict_mem measurableSet_Icc] with s hs hmem
  have hsζ := hlt s hmem.2
  have hξ := im_flow_pos S hω hsζ
  have hord : 0 ≤ sg i * (vv VL VR i s.toNNReal ω - W s.toNNReal ω) := by
    obtain ⟨-, -, -, -, -, -, hord, -⟩ := S.path ω hω
    obtain ⟨-, hL, hR, -⟩ := hord _ hsζ
    rcases i with i | i
    · have h1 : VL i s.toNNReal ω ≤ W s.toNNReal ω := hL i
      simp only [sg, vv, Sum.elim_inl]
      linarith
    · have h1 : W s.toNNReal ω ≤ VR i s.toNNReal ω := hR i
      simp only [sg, vv, Sum.elim_inr]
      linarith
  set u := vv VL VR i s.toNNReal ω - W s.toNNReal ω with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 hs
  set ξ := flow z W ω s.toNNReal with hξd
  have hzf : zf z W VL VR i ω s = ξ - (u : ℂ) := by
    unfold zf
    rw [← hξd, hu]
    push_cast
    ring
  have hne : ξ - (u : ℂ) ≠ 0 := ne_zero_of_im (by simpa using hξ)
  have hξ0 := ne_zero_of_im hξ
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0
  have key : dz s / zf z W VL VR i ω s = ((-(2 / u) : ℝ) : ℂ) * ξ⁻¹ := by
    rw [hzf, hdz]
    simp only [← hξd, ← hu]
    rw [div_eq_iff hne]
    push_cast
    field_simp
    ring
  show 0 ≤ sg i * (dz s / zf z W VL VR i ω s).im
  rw [key, Complex.im_ofReal_mul]
  have h1 : (ξ⁻¹).im ≤ 0 := by
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hξ.le) (Complex.normSq_nonneg _)
  have h2 : 0 ≤ sg i / u := by
    have e : sg i / u = sg i * u / u ^ 2 := by field_simp
    rw [e]
    exact div_nonneg hord (sq_nonneg _)
  have e : sg i * (-(2 / u) * (ξ⁻¹).im) = 2 * (sg i / u) * (-(ξ⁻¹).im) := by ring
  rw [e]
  exact mul_nonneg (mul_nonneg two_pos.le h2) (neg_nonneg.2 h1)

/-- Late on, the weighted sum of the arguments hardly moves. -/
theorem sum_small {ω : Ω} (hω : ω ∈ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < ζ ω ∧ ∀ x y : ℝ, (t₀ : ℝ) ≤ x → x ≤ y →
      (y.toNNReal : ℝ≥0∞) < ζ ω →
      |(∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω y).arg)
        - ∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω x).arg| ≤ ε := by
  set F : ℝ → ℝ := fun r => ∑ i, |Sum.elim ρL ρR i| * (sg i * (zf z W VL VR i ω r).arg) with hF
  have hstep : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (y.toNNReal : ℝ≥0∞) < ζ ω →
      |(∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω y).arg)
        - ∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω x).arg| ≤ F y - F x := by
    intro x y hx hxy hy
    simp only [hF, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    have h0 := arg_mono S h i hω hx hxy hy
    have h1 : |sg i| = (1 : ℝ) := by rcases i with i | i <;> simp [sg]
    rw [← mul_sub, ← mul_sub, ← mul_sub, abs_mul]
    congr 1
    rw [← abs_of_nonneg h0, abs_mul, h1, one_mul]
  set R := F '' {r : ℝ | 0 ≤ r ∧ (r.toNNReal : ℝ≥0∞) < ζ ω} with hR
  have hRne : R.Nonempty := ⟨F 0, 0, ⟨le_rfl, by simpa using zeta_pos S hω⟩, rfl⟩
  have hRb : BddAbove R := by
    refine ⟨∑ i, |Sum.elim ρL ρR i| * π, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h1 : |sg i| = (1 : ℝ) := by rcases i with i | i <;> simp [sg]
    rw [h1, one_mul]
    exact Complex.abs_arg_le_pi _
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hRne (sub_lt_self (sSup R) hε)
  have et : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
  refine ⟨t.toNNReal, ht.2, fun x y htx hxy hy => ?_⟩
  rw [et] at htx
  have hx0 : 0 ≤ x := ht.1.trans htx
  have hx : (x.toNNReal : ℝ≥0∞) < ζ ω :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hxy)) hy
  have h1 : F t ≤ F x := by
    have := (abs_nonneg _).trans (hstep t x ht.1 htx hx)
    linarith
  have h2 : F y ≤ sSup R := le_csSup hRb ⟨y, ⟨hx0.trans hxy, hy⟩, rfl⟩
  exact (hstep x y hx0 hxy hy).trans (by linarith)

end Paths

end IGBlueprint.PrintedIV.EndMart
