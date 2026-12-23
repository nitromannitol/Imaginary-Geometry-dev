import IGBlueprint.Lib.N29_4FinMean

/-! # Node 29.4: the force mean of a path high in the half-plane

Pathwise bounds, asymptotics along the imaginary axis and increments, with constants that depend
only on the word and on a bound `M` of the path and of the first coefficient. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
open QuantumZipper (greenH)
local notation "QH" => QuantumZipper.H

/-! ### Constants -/

def Sw (w : Word) : ℝ := ∑ i, |rr w i|
def Xw (w : Word) : ℝ := ∑ i, |xx w i|
def UU (w : Word) (M : ℝ) : ℝ := Xw w + 6 * M
def EE (w : Word) (M : ℝ) : ℝ := 14 * M + Sw w * UU w M
/-- The value at infinity of the force mean along the imaginary axis. -/
def K0 (q : ℝ) (w : Word) (b : ℝ) : ℝ := b - cc q * (2 + ∑ i, rr w i) * (π / 2)
def CN (q : ℝ) (w : Word) (b M : ℝ) : ℝ := |b| + cc q * ((2 + Sw w) * π + EE w M) + |chi q|
def CA (q : ℝ) (w : Word) (M : ℝ) : ℝ :=
  cc q * ((2 + Sw w) * (2 * (64 * M ^ 2) + UU w M ^ 2) + EE w M * (4 * (64 * M ^ 2) + UU w M)) +
    |chi q| * (64 * M ^ 2)

theorem Sw_nonneg (w : Word) : 0 ≤ Sw w := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem Xw_nonneg (w : Word) : 0 ≤ Xw w := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem UU_nonneg (w : Word) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ UU w M := by
  unfold UU; linarith [Xw_nonneg w]
theorem EE_nonneg (w : Word) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ EE w M := by
  have := mul_nonneg (Sw_nonneg w) (UU_nonneg w hM); unfold EE; linarith

/-- The first coefficient of a path with driver value `W` and extra mass `e`. -/
def Ap (a : HalfPath) (w : Word) (t : ℝ≥0) (W e : ℝ) : ℝ :=
  AA (rr w) W (VV a w t) e (a.edge .left t) (a.edge .right t)

variable {a : HalfPath} {w : Word} {s t : ℝ≥0} {M W W' e : ℝ} {q b : ℝ}

theorem LR (ha : a.valid) (t : ℝ≥0) : a.edge .left t ≤ a.edge .right t := by
  rcases eq_or_ne (a.cap t) 0 with h | h
  · obtain ⟨-, h0, -, -, -, hE, -⟩ := n29_3 a ha
    have h1 : ∀ s, a.edge s t = 0 := fun s => by
      obtain ⟨c, -, hc⟩ := (hE s).2.1
      have h2 := (hE s).1
      rw [hc, Function.comp_apply, h0] at h2
      rw [hc, Function.comp_apply, h, h2]
    rw [h1, h1]
  · exact ((n29_3 a ha).2.2.2.2.2.2.1 t (pos_iff_ne_zero.2 h)).le

section
variable (ha : a.valid) (hw : w.legal) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M)

include ha hw hM0 hM in
theorem VV_le (i : Ix w) : |VV a w t i| ≤ UU w M := by
  have h1 := mark_le ha (by linarith) hM (sign_xx hw i)
  have h2 : |xx w i| ≤ Xw w := Finset.single_le_sum (f := fun i => |xx w i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  unfold UU; exact h1.trans (by linarith)

include ha hM0 hM in
theorem edge_le' (s : Side) : |a.edge s t| ≤ UU w M :=
  (edge_le ha (by linarith) hM).trans (by unfold UU; linarith [Xw_nonneg w])

include ha hM0 hM in
theorem W_le (hW : W ∈ Icc (a.edge .left t) (a.edge .right t)) : |W| ≤ 6 * M := by
  have h1 := edge_le (s := .left) ha (by linarith) hM
  have h2 := edge_le (s := .right) ha (by linarith) hM
  exact abs_le.2 ⟨(abs_le.1 h1).1.trans hW.1, hW.2.trans (abs_le.1 h2).2⟩

include ha hw hM0 hM in
/-- The extra mass times the width is bounded by the first coefficient. -/
theorem e_le (hW : W ∈ Icc (a.edge .left t) (a.edge .right t)) (hA : |Ap a w t W e| ≤ M) :
    |e| * (a.edge .right t - a.edge .left t) ≤ EE w M := by
  have hLR := LR ha t
  have h1 := W_le ha hM0 hM hW
  have h2 : |∑ i, rr w i * VV a w t i| ≤ Sw w * UU w M := by
    unfold Sw; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (VV_le ha hw hM0 hM i) (abs_nonneg _)
  have h3 : e * (a.edge .right t - a.edge .left t) =
      2 * Ap a w t W e - 2 * W - ∑ i, rr w i * VV a w t i := by unfold Ap AA; ring
  rw [← abs_of_nonneg (sub_nonneg.2 hLR), ← abs_mul, h3]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) h2).trans ?_)
  rw [abs_mul, abs_mul, abs_two]; unfold EE; linarith

theorem im_Lf_le (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) {z : ℂ}
    (hz : 50 * M ≤ z.im) : |(Lf a t z).im| ≤ 64 * M ^ 2 / z.im ^ 2 :=
  (Complex.abs_im_le_norm _).trans (log_far ha hM0 hM hz)

include ha hw hM0 hM in
theorem Nz_le (hq : 0 < q) (hW : W ∈ Icc (a.edge .left t) (a.edge .right t))
    (hA : |Ap a w t W e| ≤ M) {z : ℂ} (hz : 50 * M ≤ z.im) : |Nz a q w b t W e z| ≤ CN q w b M := by
  have h1 := im_far' ha hM0 hM le_rfl hz
  refine NN_abs_le (cc_pos hq).le (by linarith) (LR ha t) (e_le ha hw hM0 hM hW hA) ?_
  refine (im_Lf_le ha hM0 hM hz).trans ?_
  have : 0 < z.im := by linarith
  rw [div_le_one (by positivity)]
  nlinarith

include ha hM0 hM in
theorem far_I {k : ℝ} (hk : 50 * M ≤ k) : ‖Gf a t (k * Complex.I) - k * Complex.I‖ ≤ 64 * M ^ 2 / k := by
  have hk0 : 0 < k := by linarith
  have hM' : 0 < M := by linarith
  have hn : ‖(k : ℂ) * Complex.I‖ = k := by simp [abs_of_pos hk0]
  have h1 := far_exp ha hM' hM (z := (k : ℂ) * Complex.I) (by simpa using hk0) (by rw [hn]; linarith)
  have hκ := two_cap_le ha hM' hM
  have hκ0 : (0:ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have h2 : ‖2 * (a.cap t : ℂ) / ((k : ℂ) * Complex.I)‖ = 2 * a.cap t / k := by
    rw [norm_div, norm_mul, hn, Complex.norm_ofNat]; simp
  rw [hn] at h1
  calc _ = ‖(Gf a t (k * Complex.I) - k * Complex.I - 2 * (a.cap t : ℂ) / ((k : ℂ) * Complex.I)) +
        2 * (a.cap t : ℂ) / ((k : ℂ) * Complex.I)‖ := by ring_nf
    _ ≤ 24 * M * a.cap t / k ^ 2 + 2 * a.cap t / k := (norm_add_le _ _).trans (by rw [h2]; gcongr)
    _ ≤ 24 * M * (M ^ 2 / 2) / k ^ 2 + M ^ 2 / k := by gcongr; linarith
    _ ≤ _ := by
      have : 24 * M * (M ^ 2 / 2) / k ^ 2 ≤ M ^ 2 / k := by
        rw [div_le_div_iff₀ (by positivity) hk0]
        nlinarith [mul_pos (pow_pos hM' 2) hk0]
      calc _ ≤ M ^ 2 / k + M ^ 2 / k := by gcongr
        _ = 2 * M ^ 2 / k := by ring
        _ ≤ _ := by gcongr; norm_num

include ha hw hM0 hM in
/-- **Read-out of the first coefficient.** -/
theorem N_read (hq : 0 < q) (hW : W ∈ Icc (a.edge .left t) (a.edge .right t))
    (hE : |e| * (a.edge .right t - a.edge .left t) ≤ EE w M) {k : ℝ} (hk : 100 * M ≤ k) :
    |k * (Nz a q w b t W e (k * Complex.I) - K0 q w b) + 2 * cc q * Ap a w t W e| ≤ CA q w M / k := by
  have hk0 : 0 < k := by linarith
  have hki : ((k : ℂ) * Complex.I).im = k := by simp
  have h1 := far_I ha hM0 hM (k := k) (by linarith)
  have h2 := (Complex.abs_im_le_norm _).trans (far_sub ha (by linarith) hM (z := (k : ℂ) * Complex.I)
    (by simpa using hk0) (by simp [abs_of_pos hk0]; linarith))
  rw [Complex.sub_im, hki] at h2
  have h3 := im_Lf_le ha hM0 hM (z := (k : ℂ) * Complex.I) (by rw [hki]; linarith)
  rw [hki] at h3
  exact NN_read (cc_pos hq).le (by linarith) (by positivity) (UU_nonneg w (by linarith)) h1
    (by linarith [(abs_le.1 h2).1]) ((W_le ha hM0 hM hW).trans (by unfold UU; linarith [Xw_nonneg w]))
    (VV_le ha hw hM0 hM) (edge_le' ha hM0 hM .left) (edge_le' ha hM0 hM .right) (LR ha t) hE h3

include ha hM0 hM in
/-- **Read-out of the capacity.** -/
theorem J_read {k : ℝ} (hk : 100 * M ≤ k) :
    |k * ((Gf a t (k * Complex.I)).im - k) + 2 * a.cap t| ≤ 12 * M ^ 3 / k := by
  have hk0 : 0 < k := by linarith
  have hM' : 0 < M := by linarith
  have hn : ‖(k : ℂ) * Complex.I‖ = k := by simp [abs_of_pos hk0]
  have h1 := far_exp ha hM' hM (z := (k : ℂ) * Complex.I) (by simpa using hk0) (by rw [hn]; linarith)
  rw [hn] at h1
  have hκ := two_cap_le ha hM' hM
  have h2 := (Complex.abs_im_le_norm _).trans h1
  have h3 : (2 * (a.cap t : ℂ) / ((k : ℂ) * Complex.I)).im = -(2 * a.cap t / k) := by
    have : 2 * (a.cap t : ℂ) / ((k : ℂ) * Complex.I) = ((-(2 * a.cap t / k) : ℝ) : ℂ) * Complex.I := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      push_cast
      field_simp
      rw [Complex.I_sq]; ring
    rw [this]; simp
  rw [Complex.sub_im, Complex.sub_im, h3] at h2
  have hki : ((k : ℂ) * Complex.I).im = k := by simp
  rw [hki] at h2
  have e1 : k * ((Gf a t (k * Complex.I)).im - k) + 2 * a.cap t =
      k * ((Gf a t (k * Complex.I)).im - k - -(2 * a.cap t / k)) := by field_simp; ring
  rw [e1, abs_mul, abs_of_pos hk0]
  calc _ ≤ k * (24 * M * a.cap t / k ^ 2) := by gcongr
    _ ≤ k * (24 * M * (M ^ 2 / 2) / k ^ 2) := by gcongr; linarith
    _ = _ := by field_simp; ring

include ha hM0 hM in
/-- High points keep their distance. -/
theorem sep_far {z v : ℂ} (hz : 50 * M ≤ z.im) (hv : 50 * M ≤ v.im) :
    ‖z - v‖ / 2 ≤ ‖Gf a t z - Gf a t v‖ := by
  have hM' : 0 < M := by linarith
  have hconv : Convex ℝ {z : ℂ | 50 * M ≤ z.im} :=
    convex_halfSpace_ge (f := fun z : ℂ => z.im) Complex.imLm.isLinear _
  have hsub : ∀ z ∈ {z : ℂ | 50 * M ≤ z.im}, z ∈ QH \ Kf a t := fun z hz => by
    have hz : 50 * M ≤ z.im := hz
    exact mem_ext hM'.le hM (by linarith) (by linarith [im_le_norm (z := z)])
  have hg := mapOut ha t
  have hd : ∀ z ∈ {z : ℂ | 50 * M ≤ z.im}, HasDerivWithinAt (fun z => Gf a t z - z)
      (deriv (Gf a t) z - 1) {z : ℂ | 50 * M ≤ z.im} z := fun z hz =>
    (((hg.1.1.differentiableAt ((hull ha t).isOpen.mem_nhds (hsub z hz))).hasDerivAt).sub
      (hasDerivAt_id' z)).hasDerivWithinAt
  have hb : ∀ z ∈ {z : ℂ | 50 * M ≤ z.im}, ‖deriv (Gf a t) z - 1‖ ≤ 1 / 2 := fun z hz => by
    have hz' : 50 * M ≤ z.im := hz
    refine (norm_deriv_sub_one_le_of_isMapOut (hull ha t) hg hM' (Kf_subset hM'.le hM)
      (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hv hz
  have h2 : ‖z - v‖ ≤ ‖Gf a t z - Gf a t v‖ + ‖(Gf a t z - z) - (Gf a t v - v)‖ := by
    calc ‖z - v‖ = ‖(Gf a t z - Gf a t v) - ((Gf a t z - z) - (Gf a t v - v))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

theorem greenH_eq {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (hxy : x ≠ y) :
    greenH x y = Real.log (1 + 4 * x.im * y.im / ‖x - y‖ ^ 2) / 2 := by
  have h1 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h2 : ‖x - (starRingEnd ℂ) y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * x.im * y.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp; ring
  have h3 : 0 < ‖x - (starRingEnd ℂ) y‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrArg Complex.im h; simp at this; linarith
  unfold QuantumZipper.greenH
  have e1 : 1 + 4 * x.im * y.im / ‖x - y‖ ^ 2 = (‖x - (starRingEnd ℂ) y‖ / ‖x - y‖) ^ 2 := by
    rw [div_pow, h2]; field_simp
  rw [e1, Real.log_pow, Real.log_div h3.ne' h1.ne']; push_cast; ring

theorem greenH_bd {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (hxy : x ≠ y) :
    0 ≤ greenH x y ∧ greenH x y ≤ 2 * x.im * y.im / ‖x - y‖ ^ 2 := by
  have h1 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h2 : 0 ≤ 4 * x.im * y.im / ‖x - y‖ ^ 2 := by positivity
  rw [greenH_eq hx hy hxy]
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) zero_le_two, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 4 * x.im * y.im / ‖x - y‖ ^ 2)
  calc _ ≤ (4 * x.im * y.im / ‖x - y‖ ^ 2) / 2 := by gcongr; linarith
    _ = _ := by ring

include ha hM0 hM in
theorem green_le {z v : ℂ} (hz : 50 * M ≤ z.im) (hv : 50 * M ≤ v.im) (hzv : z ≠ v) :
    0 ≤ greenH (Gf a t z) (Gf a t v) ∧
      greenH (Gf a t z) (Gf a t v) ≤ 8 * z.im * v.im / ‖z - v‖ ^ 2 := by
  have hM' : 0 < M := by linarith
  have h1 := sep_far ha hM0 hM hz hv
  have h0 : 0 < ‖z - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hzv)
  have hne : Gf a t z ≠ Gf a t v := fun h => by rw [h, sub_self, norm_zero] at h1; linarith
  have hzi := im_far' ha hM0 hM le_rfl hz
  have hvi := im_far' ha hM0 hM le_rfl hv
  have him : ∀ z : ℂ, 50 * M ≤ z.im → (Gf a t z).im ≤ z.im := fun z hz =>
    IsMapOut.im_le (hull ha t) (mapOut ha t)
      (mem_ext hM'.le hM (by linarith) (by linarith [im_le_norm (z := z)]))
  obtain ⟨h2, h3⟩ := greenH_bd (x := Gf a t z) (y := Gf a t v) (by linarith) (by linarith) hne
  refine ⟨h2, h3.trans ?_⟩
  have hz0 : 0 < z.im := by linarith
  have hv0 : 0 < v.im := by linarith
  calc _ ≤ 2 * z.im * v.im / (‖z - v‖ / 2) ^ 2 := by
        have := him z hz; have := him v hv
        have : 0 ≤ (Gf a t v).im := by linarith
        gcongr
    _ = _ := by field_simp; ring

include ha hM0 hM in
/-- **Read-out of the Green function**: `k G(ik, v) → 2 Im g(v)`, boundedly. -/
theorem green_read {v : ℂ} (hv : 50 * M ≤ v.im) :
    (∀ k : ℝ, 50 * M ≤ k → 2 * ‖v‖ ≤ k →
      |k * greenH (Gf a t (k * Complex.I)) (Gf a t v)| ≤ 32 * ‖v‖) ∧
    Tendsto (fun k : ℕ => (k : ℝ) * greenH (Gf a t ((k : ℝ) * Complex.I)) (Gf a t v)) atTop
      (𝓝 (2 * (Gf a t v).im)) := by
  have hM' : 0 < M := by linarith
  have hki : ∀ k : ℝ, ((k : ℂ) * Complex.I).im = k := fun k => by simp
  have hv0 : 0 < ‖v‖ := by linarith [im_le_norm (z := v)]
  have hvi := im_far' ha hM0 hM le_rfl hv
  constructor
  · intro k hk hkv
    have hk0 : 0 < k := by linarith
    have hn : ‖(k : ℂ) * Complex.I‖ = k := by simp [abs_of_pos hk0]
    have hd : k / 2 ≤ ‖(k : ℂ) * Complex.I - v‖ := by
      have := norm_sub_norm_le ((k : ℂ) * Complex.I) v
      rw [hn] at this; linarith
    have hne : (k : ℂ) * Complex.I ≠ v := fun h => by rw [h, sub_self, norm_zero] at hd; linarith
    obtain ⟨h1, h2⟩ := green_le ha hM0 hM (z := (k : ℂ) * Complex.I) (by rw [hki]; exact hk) hv hne
    rw [abs_of_nonneg (mul_nonneg hk0.le h1)]
    rw [hki] at h2
    calc _ ≤ k * (8 * k * v.im / ‖(k : ℂ) * Complex.I - v‖ ^ 2) := by gcongr
      _ ≤ k * (8 * k * ‖v‖ / (k / 2) ^ 2) := by gcongr; exact im_le_norm
      _ = _ := by field_simp; ring
  · -- the limit
    set y := Gf a t v with hy
    have hy0 : 0 < y.im := by linarith
    set x : ℕ → ℂ := fun k => Gf a t ((k : ℝ) * Complex.I) with hx
    have hlarge : ∀ B : ℝ, ∀ᶠ k : ℕ in atTop, B ≤ (k : ℝ) := fun B =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop B
    -- `x k / k → i`
    have hxk : Tendsto (fun k : ℕ => x k / (k : ℂ)) atTop (𝓝 Complex.I) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_const_div_atTop_nhds_zero_nat M)
      filter_upwards [hlarge (50 * M)] with k hk
      have hk0 : (0 : ℝ) < k := by linarith
      have h1 := far_sub ha hM' hM (z := (k : ℝ) * Complex.I) (by simpa using hk0)
        (by simp; linarith)
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      have e1 : x k / (k : ℂ) - Complex.I = (x k - (k : ℝ) * Complex.I) / (k : ℂ) := by
        push_cast; field_simp
      rw [e1, norm_div, Complex.norm_natCast]
      gcongr
    have hinv : Tendsto (fun k : ℕ => y / (k : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using tendsto_const_div_atTop_nhds_zero_nat ‖y‖
    have hd := hxk.sub hinv
    rw [sub_zero] at hd
    set u : ℕ → ℝ := fun k => 4 * (x k).im * y.im / ‖x k - y‖ ^ 2 with hu
    -- `k u_k → 4 Im y`
    have hku : Tendsto (fun k : ℕ => (k : ℝ) * u k) atTop (𝓝 (4 * y.im)) := by
      have h1 : Tendsto (fun k : ℕ => 4 * (x k / (k : ℂ)).im * y.im /
          ‖x k / (k : ℂ) - y / (k : ℂ)‖ ^ 2) atTop (𝓝 (4 * Complex.I.im * y.im / ‖Complex.I‖ ^ 2)) :=
        (((Complex.continuous_im.tendsto _).comp hxk).const_mul 4 |>.mul_const _).div
          (hd.norm.pow 2) (by simp)
      simp only [Complex.I_im, Complex.norm_I, one_pow, div_one, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [hlarge 1] with k hk
      have hk0 : (0 : ℝ) < k := by linarith
      rw [← sub_div, norm_div, Complex.norm_natCast, Complex.div_natCast_im]
      simp only [hu]
      field_simp
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have h1 := hku.mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hlarge 1] with k hk
      have hk0 : (0 : ℝ) < k := by linarith
      field_simp
    -- `log (1 + u) / u → 1`
    have hev : ∀ᶠ k : ℕ in atTop, 0 < u k ∧
        greenH (x k) y = Real.log (1 + u k) / 2 := by
      filter_upwards [hlarge (50 * M), hlarge (‖v‖ + 1)] with k hk hk2
      have hk0 : (0 : ℝ) < k := by linarith
      have h1 : 49 * M ≤ (x k).im := im_far' ha hM0 hM le_rfl (z := (k : ℝ) * Complex.I)
        (by rw [hki]; exact hk)
      have hne' : ((k : ℝ) : ℂ) * Complex.I ≠ v := fun h => by
        have := congrArg norm h
        simp at this; linarith
      have hne : x k ≠ y := fun h => by
        have h2 := sep_far ha hM0 hM (z := (k : ℝ) * Complex.I) (v := v) (by rw [hki]; exact hk) hv
        simp only [hx, hy] at h
        rw [h, sub_self, norm_zero] at h2
        have h3 : 0 < ‖((k : ℝ) : ℂ) * Complex.I - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
        linarith
      have h3 : 0 < ‖x k - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h4 : 0 < (x k).im := by linarith
      exact ⟨by positivity, greenH_eq h4 hy0 hne⟩
    have hlow : Tendsto (fun k : ℕ => (k : ℝ) * u k * (1 / (1 + u k)) / 2) atTop
        (𝓝 (4 * y.im * (1 / (1 + 0)) / 2)) :=
      ((hku.mul ((tendsto_const_nhds.div (tendsto_const_nhds.add hu0) (by norm_num)))).div_const 2)
    have hupp : Tendsto (fun k : ℕ => (k : ℝ) * u k / 2) atTop (𝓝 (4 * y.im / 2)) := hku.div_const 2
    have e1 : 4 * y.im * (1 / (1 + 0)) / 2 = 2 * y.im := by ring
    have e2 : 4 * y.im / 2 = 2 * y.im := by ring
    rw [e1] at hlow; rw [e2] at hupp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [hev] with k ⟨h1, h2⟩
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      change _ ≤ (k : ℝ) * greenH (x k) y
      rw [h2]
      have h4 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + u k)
      have h5 : u k * (1 / (1 + u k)) = 1 - (1 + u k)⁻¹ := by field_simp; ring
      calc _ = (k : ℝ) * ((u k * (1 / (1 + u k))) / 2) := by ring
        _ ≤ _ := by gcongr; rw [h5]; exact h4
    · filter_upwards [hev] with k ⟨h1, h2⟩
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      change (k : ℝ) * greenH (x k) y ≤ _
      rw [h2]
      have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u k)
      calc _ ≤ (k : ℝ) * (u k / 2) := by gcongr; linarith
        _ = _ := by ring

end

end IGBlueprint.Lib.N29_4Fin
