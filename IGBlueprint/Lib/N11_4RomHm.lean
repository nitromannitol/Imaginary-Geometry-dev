import IGBlueprint.Lib.N10_7FinZp
import InteractingSLE.Foundations.Harmonic.MaxPrinciple

/-!
# Node 11.4, the room lemma: the harmonic measure of the low part of the banks

`ang a b w`: `π` times the harmonic measure of `(-a, b)` from `w`, written with `arctan`.
`compare`: a bounded harmonic function which is at most `α` near `(-a, b)` and at most `β` near the rest of the line
is at most `β + (α - β) ang / π`.
`ang_ray`: `ang` does not grow along a ray from `0`; `ang_near`: at most twice as large at a point near by;
`ang_far`: small far away; `ang_big`: at least `π / 2` when both ends are far.
`gau R`: the explicit bounded harmonic function which is near one for `|z| ≪ R`, near zero for `|z| ≫ R`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.R11w.Rom

open InteractingSLE
open QuantumZipper (H)

def at1 (w : ℂ) (x : ℝ) : ℝ := Real.arctan ((x - w.re) / w.im)

def ang (a b : ℝ) (w : ℂ) : ℝ := at1 w b - at1 w (-a)

theorem at1_mono {w : ℂ} (hw : 0 < w.im) {x y : ℝ} (h : x ≤ y) : at1 w x ≤ at1 w y :=
  Real.arctan_mono (by gcongr)

theorem at1_lt (w : ℂ) (x : ℝ) : at1 w x < π / 2 := Real.arctan_lt_pi_div_two _

theorem lt_at1 (w : ℂ) (x : ℝ) : -(π / 2) < at1 w x := Real.neg_pi_div_two_lt_arctan _

theorem ang_nonneg {w : ℂ} (hw : 0 < w.im) {a b : ℝ} (h : -a ≤ b) : 0 ≤ ang a b w :=
  sub_nonneg.2 (at1_mono hw h)

theorem ang_le (a b : ℝ) (w : ℂ) : ang a b w ≤ π := by
  have := at1_lt w b; have := lt_at1 w (-a)
  unfold ang; linarith

theorem at1_eq {w : ℂ} (hw : 0 < w.im) (x : ℝ) : at1 w x = arg (w - x) - π / 2 := by
  have h := QuantumZipper.RS.arg_eq_pi_div_two_sub_arctan (z := w - x) (by simpa using hw)
  rw [h]
  have e : (w - (x : ℂ)).re / (w - (x : ℂ)).im = -((x - w.re) / w.im) := by
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]; ring
  rw [e, Real.arctan_neg]; unfold at1; ring

theorem ang_eq {w : ℂ} (hw : 0 < w.im) (a b : ℝ) : ang a b w = arg (w - b) - arg (w - (-a : ℝ)) := by
  unfold ang; rw [at1_eq hw, at1_eq hw]; ring

/-- Along a ray from `0`. -/
theorem ang_ray {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t) {w : ℂ} (hw : 0 < w.im) :
    ang a b (t * w) ≤ ang a b w := by
  have t0 : 0 < t := zero_lt_one.trans_le ht
  have e : ∀ x : ℝ, at1 (t * w) x = at1 w (x / t) := fun x => by
    unfold at1; congr 1; simp only [re_ofReal_mul, im_ofReal_mul]; field_simp
  unfold ang
  rw [e, e]
  have h1 : b / t ≤ b := div_le_self hb ht
  have h2 : -a ≤ -a / t := by
    rw [neg_div]; exact neg_le_neg (div_le_self ha ht)
  exact sub_le_sub (at1_mono hw h1) (at1_mono hw h2)

theorem at1_deriv {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    HasDerivAt (at1 w) (w.im / (w.im ^ 2 + (x - w.re) ^ 2)) x := by
  have h := (((hasDerivAt_id x).sub_const w.re).div_const w.im).arctan
  refine h.congr_deriv ?_
  simp only [id]
  have : (0:ℝ) < w.im ^ 2 + (x - w.re) ^ 2 := by positivity
  field_simp

/-- A nearby point sees at most twice the angle. -/
theorem ang_near {v w : ℂ} (hv : 0 < v.im) (h : ‖w - v‖ ≤ v.im / 8) {a b : ℝ} (hab : -a ≤ b) :
    0 < w.im ∧ ang a b w ≤ 2 * ang a b v := by
  have hre : |w.re - v.re| ≤ v.im / 8 := by
    have := (abs_re_le_norm (w - v)).trans h; rwa [sub_re] at this
  have him : |w.im - v.im| ≤ v.im / 8 := by
    have := (abs_im_le_norm (w - v)).trans h; rwa [sub_im] at this
  obtain ⟨r1, r2⟩ := abs_le.1 hre
  obtain ⟨i1, i2⟩ := abs_le.1 him
  have hw : 0 < w.im := by linarith
  refine ⟨hw, ?_⟩
  have hd : ∀ x, HasDerivAt (fun x => 2 * at1 v x - at1 w x)
      (2 * (v.im / (v.im ^ 2 + (x - v.re) ^ 2)) - w.im / (w.im ^ 2 + (x - w.re) ^ 2)) x := fun x =>
    ((at1_deriv hv x).const_mul 2).sub (at1_deriv hw x)
  have hmono : Monotone fun x => 2 * at1 v x - at1 w x := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv, sub_nonneg]
    have p1 : (0:ℝ) < v.im ^ 2 + (x - v.re) ^ 2 := by positivity
    have p2 : (0:ℝ) < w.im ^ 2 + (x - w.re) ^ 2 := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ p2 p1]
    set y := v.im
    set q := x - w.re with hq
    have eq : x - v.re = q + (w.re - v.re) := by rw [hq]; ring
    rw [eq]
    set s := w.re - v.re
    have k1 : (q + s) ^ 2 ≤ 5 / 4 * q ^ 2 + 5 * s ^ 2 := by nlinarith [sq_nonneg (q / 2 - 2 * s)]
    have k2 : s ^ 2 ≤ y ^ 2 / 64 := by nlinarith
    have k3 : (7 / 8 * y) ^ 2 ≤ w.im ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have k4 : y ^ 2 + (q + s) ^ 2 ≤ 3 / 2 * (w.im ^ 2 + q ^ 2) := by nlinarith [sq_nonneg q, sq_nonneg y]
    calc w.im * (y ^ 2 + (q + s) ^ 2) ≤ (9 / 8 * y) * (3 / 2 * (w.im ^ 2 + q ^ 2)) :=
          mul_le_mul (by linarith) k4 (by positivity) (by positivity)
      _ ≤ 2 * y * (w.im ^ 2 + q ^ 2) := by nlinarith
  have := hmono hab
  simp only at this
  unfold ang; linarith

/-- Far away the interval is seen under a small angle. -/
theorem ang_far {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) {w : ℂ} (hw : 0 < w.im)
    (h : 8 * M ≤ ‖w‖) : ang a b w * ‖w‖ ≤ 4 * M := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by rw [e] at hw; simp at hw
  have hM : 0 ≤ M := ha.trans haM
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have hre : |w.re| ≤ ‖w‖ := abs_re_le_norm w
  obtain ⟨r1, r2⟩ := abs_le.1 hre
  have him : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm w)
  set N := ‖w‖
  -- the denominator
  have hD : N ^ 2 / 2 ≤ w.im ^ 2 + (b - w.re) * (-a - w.re) := by
    have e : w.im ^ 2 + (b - w.re) * (-a - w.re) = N ^ 2 + w.re * (a - b) - a * b := by rw [hn]; ring
    rw [e]
    have k1 : |a - b| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : -(N * M) ≤ w.re * (a - b) := by
      have := mul_le_mul hre k1 (abs_nonneg _) hw0.le
      rw [← abs_mul] at this
      exact (neg_le_neg this).trans (neg_abs_le _)
    have k3 : a * b ≤ M * M := mul_le_mul haM hbM hb hM
    nlinarith
  have hDp : 0 < w.im ^ 2 + (b - w.re) * (-a - w.re) := lt_of_lt_of_le (by positivity) hD
  have e1 : ang a b w = Real.arctan ((b + a) * w.im / (w.im ^ 2 + (b - w.re) * (-a - w.re))) := by
    unfold ang at1
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add]
    · congr 1
      have : (0:ℝ) < 1 - (b - w.re) / w.im * -((-a - w.re) / w.im) := by
        have : 1 - (b - w.re) / w.im * -((-a - w.re) / w.im) =
          (w.im ^ 2 + (b - w.re) * (-a - w.re)) / w.im ^ 2 := by field_simp; try ring
        rw [this]; positivity
      rw [div_eq_div_iff this.ne' hDp.ne']
      field_simp
      ring
    · have : 1 - (b - w.re) / w.im * -((-a - w.re) / w.im) =
          (w.im ^ 2 + (b - w.re) * (-a - w.re)) / w.im ^ 2 := by field_simp; try ring
      have h2 : 0 < 1 - (b - w.re) / w.im * -((-a - w.re) / w.im) := by rw [this]; positivity
      linarith
  have h0 : 0 ≤ (b + a) * w.im / (w.im ^ 2 + (b - w.re) * (-a - w.re)) := by positivity
  have h1 : ang a b w ≤ (b + a) * w.im / (w.im ^ 2 + (b - w.re) * (-a - w.re)) := by
    rw [e1]
    have := Real.le_tan (Real.arctan_nonneg.2 h0) (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at this
  refine (mul_le_mul_of_nonneg_right h1 hw0.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hDp]
  calc (b + a) * w.im * N ≤ (2 * M) * N * N := by
        have : b + a ≤ 2 * M := by linarith
        gcongr
    _ = 4 * M * (N ^ 2 / 2) := by ring
    _ ≤ _ := by gcongr

/-- If both ends are far, the angle is large. -/
theorem ang_big {a b : ℝ} {w : ℂ} (hw : 0 < w.im) (ha : 2 * ‖w‖ ≤ a) (hb : 2 * ‖w‖ ≤ b) :
    π / 2 ≤ ang a b w := by
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_re_le_norm w)
  have him : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm w)
  have h1 : π / 4 ≤ at1 w b := by
    rw [← Real.arctan_one]
    refine Real.arctan_mono ?_
    rw [le_div_iff₀ hw]; linarith
  have h2 : at1 w (-a) ≤ -(π / 4) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    refine Real.arctan_mono ?_
    rw [div_le_iff₀ hw]; linarith
  unfold ang; linarith

theorem ang_harm (a b : ℝ) : InnerProductSpace.HarmonicOnNhd (ang a b) H := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have key : ∀ x : ℝ, InnerProductSpace.HarmonicAt (fun w : ℂ => arg (w - x)) z := fun x => by
    have hs : z - x ∈ slitPlane := Or.inr (by simpa using hz'.ne')
    have ha : AnalyticAt ℂ (fun w : ℂ => Complex.log (w - x)) z :=
      (analyticAt_id.sub analyticAt_const).clog hs
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 ha.harmonicAt_im
    exact Complex.log_im _
  have h := (key b).sub (key (-a))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [hH.mem_nhds hz] with w hw
  exact (ang_eq hw a b).symm

theorem arg_lim {x t : ℝ} (h : t ≠ x) :
    Tendsto (fun w : ℂ => arg (w - x)) (𝓝[H] (t : ℂ)) (𝓝 (if t < x then π else 0)) := by
  have hc : Tendsto (fun w : ℂ => w - x) (𝓝[H] (t : ℂ)) (𝓝[{z | 0 ≤ z.im}] ((t : ℂ) - x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    show 0 ≤ (w - (x : ℂ)).im
    simpa using (le_of_lt (show 0 < w.im from hw))
  have e : ((t : ℂ) - x) = ((t - x : ℝ) : ℂ) := by push_cast; rfl
  split_ifs with h1
  · have h2 := Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := (t : ℂ) - x)
      (by rw [e, ofReal_re]; linarith) (by simp)
    have h3 := h2.tendsto.comp hc
    have h4 : arg ((t : ℂ) - x) = π := by rw [e]; exact arg_ofReal_of_neg (by linarith)
    rwa [h4] at h3
  · have h1' : 0 < t - x := sub_pos.2 (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h))
    have h2 : ContinuousAt arg ((t : ℂ) - x) := continuousAt_arg (Or.inl (by rw [e, ofReal_re]; exact h1'))
    have h3 := h2.tendsto.comp (hc.mono_right nhdsWithin_le_nhds)
    have h4 : arg ((t : ℂ) - x) = 0 := by rw [e]; exact arg_ofReal_of_nonneg h1'.le
    rwa [h4] at h3

/-- **Comparison** with the harmonic measure of an interval. -/
theorem compare {f : ℂ → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f H) {C : ℝ} (hC : ∀ z ∈ H, f z ≤ C)
    {a b α β : ℝ} (hab : -a ≤ b)
    (hin : ∀ t : ℝ, -a < t → t < b → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ≤ α)
    (hout : ∀ t : ℝ, t < -a ∨ b < t → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ≤ β) {w : ℂ} (hw : 0 < w.im) :
    f w ≤ β + (α - β) * (ang a b w / π) := by
  set θ : ℂ → ℝ := fun z => ang a b z / π with hθ
  have hθh : InnerProductSpace.HarmonicOnNhd (fun z => (α - β) * θ z) H := by
    have h := (ang_harm a b).const_smul (c := (α - β) / π)
    intro z hz
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).1 (h z hz)
    show (α - β) / π * ang a b y = (α - β) * (ang a b y / π); ring
  have hθb : ∀ z ∈ H, |(α - β) * θ z| ≤ |α - β| := fun z hz => by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (div_nonneg (ang_nonneg hz hab) Real.pi_pos.le)]
    exact (div_le_one Real.pi_pos).2 (ang_le a b z)
  have hlim : ∀ t : ℝ, t ≠ -a → t ≠ b → Tendsto θ (𝓝[H] (t : ℂ)) (𝓝 (if -a < t ∧ t < b then 1 else 0)) := by
    intro t h1 h2
    have h3 := ((arg_lim h2).sub (arg_lim h1)).div_const π
    have h4 : ((if t < b then π else 0) - if t < -a then π else 0) / π = if -a < t ∧ t < b then 1 else 0 := by
      rcases lt_or_gt_of_ne h1 with k1 | k1
      · have k2 : t < b := k1.trans_le hab
        simp [k1, k2, not_lt.2 k1.le]
      · by_cases k2 : t < b
        · simp [k1, k2, not_lt.2 k1.le, Real.pi_ne_zero]
        · simp [k2, not_lt.2 k1.le]
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show _ = ang a b z / π
    rw [ang_eq hz]
  have key := le_zero_of_harmonicOnNhd_H {-a, b} (f := fun z => f z - β - (α - β) * θ z)
    (fun z hz => ((hf z hz).sub (InnerProductSpace.harmonicAt_const β)).sub (hθh z hz)) ⟨C - β + |α - β|, ?_⟩ ?_ w hw
  · have : f w - β - (α - β) * (ang a b w / π) ≤ 0 := key
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := hC z hz
    have h2 := (abs_le.1 (hθb z hz)).1
    show f z - β - (α - β) * θ z ≤ _
    linarith
  · intro t ht ε hε
    have ht' : t ≠ -a ∧ t ≠ b := by simpa [not_or] using ht
    have h1 := (hlim t ht'.1 ht'.2).const_mul (α - β)
    by_cases h2 : -a < t ∧ t < b
    · rw [ite_eq_left h2, mul_one] at h1
      filter_upwards [hin t h2.1 h2.2, h1.eventually (lt_mem_nhds (show α - β - ε < α - β by linarith))] with z h3 h4
      show f z - β - (α - β) * θ z ≤ ε
      linarith
    · rw [ite_eq_right h2, mul_zero] at h1
      have h3 : t < -a ∨ b < t := by
        by_contra hn
        push Not at hn
        exact h2 ⟨lt_of_le_of_ne hn.1 (Ne.symm ht'.1), lt_of_le_of_ne hn.2 ht'.2⟩
      filter_upwards [hout t h3, h1.eventually (lt_mem_nhds (show (0:ℝ) - ε < 0 by linarith))] with z h4 h5
      show f z - β - (α - β) * θ z ≤ ε
      linarith

/-! ### An explicit function -/

/-- Real part of `i R / (z + i R)`. -/
def gau (R : ℝ) (z : ℂ) : ℝ := (I * R / (z + I * R)).re

section gau
variable {R : ℝ} {z : ℂ}

theorem gau_ne (hR : 0 < R) (hz : 0 < z.im) : z + I * R ≠ 0 := fun e => by
  have := congrArg im e
  simp at this
  linarith

theorem gau_norm (hR : 0 < R) (hz : 0 < z.im) : R ≤ ‖z + I * R‖ ∧ ‖z‖ ≤ ‖z + I * R‖ := by
  constructor
  · refine le_trans ?_ (abs_im_le_norm _)
    refine le_trans ?_ (le_abs_self _)
    simp; linarith
  · rw [← abs_of_nonneg (norm_nonneg z), ← abs_of_nonneg (norm_nonneg (z + I * R)), ← sq_le_sq, ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    nlinarith

theorem gau_low (hR : 0 < R) (hz : 0 < z.im) : 1 - ‖z‖ / R ≤ gau R z := by
  have h1 : (1:ℂ) - I * R / (z + I * R) = z / (z + I * R) := by
    rw [eq_div_iff (gau_ne hR hz), sub_mul, div_mul_cancel₀ _ (gau_ne hR hz)]; ring
  have h2 : 1 - gau R z = (z / (z + I * R)).re := by rw [← h1]; simp [gau]
  have h3 : (z / (z + I * R)).re ≤ ‖z‖ / R := by
    refine (re_le_norm _).trans ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hR (gau_norm hR hz).1
  linarith

theorem gau_up (hR : 0 < R) (hz : 0 < z.im) : gau R z * ‖z‖ ≤ R := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 fun e => by rw [e] at hz; simp at hz
  rw [← le_div_iff₀ h0]
  refine (re_le_norm _).trans ?_
  rw [norm_div]
  have : ‖I * (R:ℂ)‖ = R := by simp [abs_of_pos hR]
  rw [this]
  exact div_le_div_of_nonneg_left hR.le h0 (gau_norm hR hz).2

theorem gau_mem (hR : 0 < R) (hz : 0 < z.im) : gau R z ∈ Icc (0:ℝ) 1 := by
  constructor
  · have h : gau R z = R * (z.im + R) / normSq (z + I * R) := by
      unfold gau; rw [div_re]; simp
    rw [h]
    have := normSq_nonneg (z + I * R)
    positivity
  · refine (re_le_norm _).trans ?_
    rw [norm_div]
    have : ‖I * (R:ℂ)‖ = R := by simp [abs_of_pos hR]
    rw [this]
    exact div_le_one_of_le₀ (gau_norm hR hz).1 (norm_nonneg _)

theorem gau_harm (hR : 0 < R) {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W H) (hm : MapsTo W H H) :
    InnerProductSpace.HarmonicOnNhd (fun z => gau R (W z)) H := by
  intro z hz
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have h1 : DifferentiableOn ℂ (fun z => I * R / (W z + I * R)) H :=
    (differentiableOn_const _).div (hW.add (differentiableOn_const _)) fun y hy => gau_ne hR (hm hy)
  exact (h1.analyticAt (hH.mem_nhds hz)).harmonicAt_re

end gau

end IGBlueprint.R11w.Rom
