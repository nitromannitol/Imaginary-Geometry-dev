import IGBlueprint.Lib.N29_8FinForce
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 29.8: the identity of the mean

`force_eq`: a harmonic function off the path with logarithmic growth and the four constant heights on the
banks, read with the derivative argument, is the mean of the forces of the cone word.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N26_2 (chartBound removable_access)

variable {X : HalfPath} {s : ℝ≥0}

theorem lam_eq (q : ℝ) : (Real.sqrt q)⁻¹ * π = lam q := by
  show (Real.sqrt q)⁻¹ * π = π / Real.sqrt q
  ring

/-- The weights of the cone word, times `λ`. -/
theorem cone_left {p : Seed} (hp : p.good) (d : ℝ) :
    lam p.q * ((p.r - d) / lam p.q - 2) = p.r - d - 2 * lam p.q := by
  have : lam p.q ≠ 0 := by
    unfold lam; exact div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hp.1).ne'
  field_simp

theorem cone_right {p : Seed} (hp : p.good) (d : ℝ) :
    lam p.q * (d / lam p.q - 2) = d - 2 * lam p.q := by
  have : lam p.q ≠ 0 := by
    unfold lam; exact div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hp.1).ne'
  field_simp

/-- The step part of the mean in the chart. -/
def stepPart (X : HalfPath) (s : ℝ≥0) (p : Seed) (d W : ℝ) (y : ℂ) : ℝ :=
  -lam p.q + d - (Real.sqrt p.q)⁻¹ * (2 * (y - W).arg + ((p.r - d) / lam p.q - 2) * (y - X.edge .left s).arg +
    (d / lam p.q - 2) * (y - X.edge .right s).arg)

/-- The four heights. -/
def bankValue (X : HalfPath) (s : ℝ≥0) (p : Seed) (d W : ℝ) (x : ℝ) : ℝ :=
  if x < X.edge .left s then lam p.q - p.r + d else if x < W then -lam p.q else
    if x < X.edge .right s then lam p.q else -lam p.q + d

theorem force_chart (ha : X.valid) (p : Seed) (d W : ℝ) {y : ℂ} (hy : y ∈ H) :
    X.forceMean p.q (coneWord p d) (-lam p.q + d) s W 0 (Fi X s y) = stepPart X s p d W y - p.σ * al X s y := by
  have hF := (Fi_conf ha s).2.mapsTo hy
  have hFe : Fi X s y ∈ X.exterior s := by rw [ext_eq ha]; exact hF
  have hm : ∀ e : Side, X.mark e 0 s = X.edge e s := fun e => by
    unfold HalfPath.mark; rw [abs_zero, ite_eq_left (extent_nonneg ha e s)]
  unfold HalfPath.forceMean stepPart
  simp only [g_eq ha s hFe, Gf_Fi ha hy, argDeriv_eq ha s hFe]
  have h1 : X.weightedArgs (coneWord p d) .left s y = ((p.r - d) / lam p.q - 2) * (y - X.edge .left s).arg := by
    exact (Fin.sum_univ_one (fun _ : Fin 1 => ((p.r - d) / lam p.q - 2) * (y - X.mark .left 0 s).arg)).trans
      (by rw [hm])
  have h2 : X.weightedArgs (coneWord p d) .right s y = (d / lam p.q - 2) * (y - X.edge .right s).arg := by
    exact (Fin.sum_univ_one (fun _ : Fin 1 => (d / lam p.q - 2) * (y - X.mark .right 0 s).arg)).trans
      (by rw [hm])
  rw [h1, h2]
  unfold al alc Seed.σ
  ring

theorem arg_lim {x c : ℝ} (h : x ≠ c) :
    Tendsto (fun y : ℂ => (y - c).arg) (𝓝[H] (x : ℂ)) (𝓝 (if x < c then π else 0)) := by
  have h1 : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ((x : ℂ) - c) :=
    contOn_arg _ ⟨by simp, sub_ne_zero.2 fun h0 => h (Complex.ofReal_injective h0)⟩
  have h2 : Tendsto (fun y : ℂ => y - c) (𝓝[H] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im ∧ z ≠ 0}] ((x : ℂ) - c)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y.im := hy
    refine ⟨by simp; exact hy'.le, fun h0 => ?_⟩
    rw [sub_eq_zero.1 h0] at hy'; simp at hy'
  have h3 := h1.tendsto.comp h2
  have h4 : ((x : ℂ) - c).arg = if x < c then π else 0 := by
    rw [← Complex.ofReal_sub]
    split_ifs with h5
    · exact Complex.arg_ofReal_of_neg (sub_neg.2 h5)
    · exact Complex.arg_ofReal_of_nonneg (sub_nonneg.2 (not_lt.1 h5))
  rw [h4] at h3; exact h3

theorem step_lim {p : Seed} (hp : p.good) {d W x : ℝ} (h1 : X.edge .left s < W) (h2 : W < X.edge .right s)
    (hxl : x ≠ X.edge .left s) (hxW : x ≠ W) (hxr : x ≠ X.edge .right s) :
    Tendsto (stepPart X s p d W) (𝓝[H] (x : ℂ)) (𝓝 (bankValue X s p d W x)) := by
  have h3 := (((arg_lim hxW).const_mul 2).add ((arg_lim hxl).const_mul ((p.r - d) / lam p.q - 2))).add
    ((arg_lim hxr).const_mul (d / lam p.q - 2))
  have h4 := (h3.const_mul (Real.sqrt p.q)⁻¹).const_sub (-lam p.q + d)
  refine h4.trans (le_of_eq ?_)
  congr 1
  have hl := lam_eq p.q
  have e1 := cone_left hp d
  have e2 := cone_right hp d
  unfold bankValue
  have hs : ∀ c : ℝ, (Real.sqrt p.q)⁻¹ * (c * π) = lam p.q * c := fun c => by rw [← hl]; ring
  rcases lt_or_gt_of_ne hxl with a | a
  · have b : x < W := a.trans h1
    have c : x < X.edge .right s := b.trans h2
    rw [ite_eq_left b, ite_eq_left a, ite_eq_left c, ite_eq_left a, mul_add, mul_add, hs, hs, hs, e1, e2]; ring
  rcases lt_or_gt_of_ne hxW with b | b
  · have c : x < X.edge .right s := b.trans h2
    rw [ite_eq_left b, ite_eq_right a.not_gt, ite_eq_left c, ite_eq_right a.not_gt, ite_eq_left b, mul_zero, add_zero, mul_add, hs, hs, e2]; ring
  rcases lt_or_gt_of_ne hxr with c | c
  · rw [ite_eq_right b.not_gt, ite_eq_right a.not_gt, ite_eq_left c, ite_eq_right a.not_gt, ite_eq_right b.not_gt, ite_eq_left c, mul_zero, mul_zero,
      add_zero, zero_add, hs, e2]; ring
  · rw [ite_eq_right b.not_gt, ite_eq_right a.not_gt, ite_eq_right c.not_gt, ite_eq_right a.not_gt, ite_eq_right b.not_gt, ite_eq_right c.not_gt]; ring

theorem step_bd (X : HalfPath) (s : ℝ≥0) (p : Seed) (d W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ y, |stepPart X s p d W y| ≤ C := by
  refine ⟨|-lam p.q + d| + |(Real.sqrt p.q)⁻¹| * (2 * π + |(p.r - d) / lam p.q - 2| * π + |d / lam p.q - 2| * π) + 1,
    by positivity, fun y => ?_⟩
  unfold stepPart
  have h := Complex.abs_arg_le_pi
  have h1 : |2 * (y - W).arg + ((p.r - d) / lam p.q - 2) * (y - X.edge .left s).arg +
      (d / lam p.q - 2) * (y - X.edge .right s).arg| ≤
        2 * π + |(p.r - d) / lam p.q - 2| * π + |d / lam p.q - 2| * π := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    gcongr <;> exact h _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.sqrt p.q)⁻¹)
  linarith

/-- **The identity of the mean.** -/
theorem force_eq (ha : X.valid) {W : ℝ} (h1 : X.edge .left s < W) (h2 : W < X.edge .right s)
    {p : Seed} (hp : p.good) {d : ℝ} {n : ℂ → ℝ} (hn : InnerProductSpace.HarmonicOnNhd n (H \ Kf X s))
    (hg : ∀ g r, bankChart (H \ Kf X s) r g → chartBound (n ∘ g) r)
    (hB : ∀ x : ℝ, x ≠ X.edge .left s → x ≠ W → x ≠ X.edge .right s →
      Tendsto (fun y => n (Fi X s y) + p.σ * al X s y) (𝓝[H] (x : ℂ)) (𝓝 (bankValue X s p d W x))) :
    ∀ v ∈ H \ Kf X s, n v = X.forceMean p.q (coneWord p d) (-lam p.q + d) s W 0 v := by
  set D : ℂ → ℝ := fun y => n (Fi X s y) - X.forceMean p.q (coneWord p d) (-lam p.q + d) s W 0 (Fi X s y) with hD
  have hF := Fi_conf ha s
  have hDe : ∀ y ∈ H, D y = n (Fi X s y) + p.σ * al X s y - stepPart X s p d W y := fun y hy => by
    simp only [hD]; rw [force_chart ha p d W hy]; ring
  have hharm : InnerProductSpace.HarmonicOnNhd D H := fun y hy => by
    have hFd : DifferentiableAt ℂ (Fi X s) y := hF.1.differentiableAt (H_open.mem_nhds hy)
    have hFy := hF.2.mapsTo hy
    have h3 : InnerProductSpace.HarmonicAt (fun v => n v - X.forceMean p.q (coneWord p d) (-lam p.q + d) s W 0 v)
        (Fi X s y) := by
      refine (hn _ hFy).sub (harmonic_mean ha _ _ _ _ _ _ ?_)
      rw [ext_eq ha]; exact hFy
    exact N4_1.harmonicAt_comp h3 (hF.1.analyticAt (H_open.mem_nhds hy))
  have hlim : ∀ x : ℝ, x ≠ X.edge .left s → x ≠ W → x ≠ X.edge .right s →
      Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := fun x a b c => by
    have h3 := (hB x a b c).sub (step_lim hp (d := d) h1 h2 a b c)
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hDe y hy).symm
  obtain ⟨Cs, hCs, hst⟩ := step_bd X s p d W
  have hSf : (({X.edge .left s, W, X.edge .right s} : Set ℝ)).Finite := by simp
  -- every point of the line
  have h0 : ∀ x : ℝ, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x₀
    obtain ⟨r, hr, hfr⟩ : ∃ r > 0, ∀ x ∈ Ioo (-r) r, x ≠ 0 → x₀ + x ∉ ({X.edge .left s, W, X.edge .right s} : Set ℝ) := by
      have h3 : (({X.edge .left s, W, X.edge .right s} : Set ℝ) \ {x₀})ᶜ ∈ 𝓝 x₀ :=
        ((hSf.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h3
      refine ⟨r, hr, fun x hx hx0 hmem => hsub (a := x₀ + x) ?_ ⟨hmem, by simpa using hx0⟩⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]; exact ⟨hx.1, hx.2⟩
    have hsh : ∀ x : ℝ, Tendsto (fun w : ℂ => (x₀ : ℂ) + w) (𝓝[H] (x : ℂ)) (𝓝[H] ((x₀ + x : ℝ) : ℂ)) := fun x => by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [Complex.ofReal_add]
        exact ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have : 0 < w.im := hw
        show 0 < ((x₀ : ℂ) + w).im
        simpa using this
    have hbd : chartBound (fun w => D ((x₀ : ℂ) + w)) r := by
      intro u hu
      obtain ⟨C, hC, hCb⟩ := hg _ r (bank_shift ha x₀ hr) u hu
      obtain ⟨C', hC', hCb'⟩ := al_log ha (s := s) (|x₀| + r)
      refine ⟨C + |p.σ| * C' + Cs, by positivity, fun w hw => ?_⟩
      have hwH : 0 < w.im := hw.1
      have hwH' : (x₀ : ℂ) + w ∈ H := by show 0 < ((x₀ : ℂ) + w).im; simpa using hwH
      have e1 := hCb w hw
      have hwn : ‖w‖ < u := by have := hw.2; rwa [mem_ball_zero_iff] at this
      have e2 := hCb' _ hwH' ((norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hu.2]))
      have him : ((x₀ : ℂ) + w).im = w.im := by simp
      rw [him] at e2
      set m := 1 + max 0 (-Real.log w.im) with hm
      have hm1 : 1 ≤ m := by rw [hm]; linarith [le_max_left 0 (-Real.log w.im)]
      show |D ((x₀ : ℂ) + w)| ≤ _
      rw [hDe _ hwH']
      have e3 := hst ((x₀ : ℂ) + w)
      have e4 : |p.σ * al X s ((x₀ : ℂ) + w)| ≤ |p.σ| * (C' * m) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      have e5 := abs_sub (n (Fi X s ((x₀ : ℂ) + w)) + p.σ * al X s ((x₀ : ℂ) + w)) (stepPart X s p d W ((x₀ : ℂ) + w))
      have e6 := abs_add_le (n (Fi X s ((x₀ : ℂ) + w))) (p.σ * al X s ((x₀ : ℂ) + w))
      have e1' : |n (Fi X s ((x₀ : ℂ) + w))| ≤ C * m := e1
      nlinarith
    have hharm' : Harmonic (halfDisk r) (fun w => D ((x₀ : ℂ) + w)) := fun w hw => by
      have hwH' : (x₀ : ℂ) + w ∈ H := by
        have : 0 < w.im := hw.1
        show 0 < ((x₀ : ℂ) + w).im; simpa using this
      exact N4_1.harmonicAt_comp (hharm _ hwH') (analyticAt_const.add analyticAt_id)
    have h3 := (removable_access r hr _ hharm' hbd 0 ⟨by linarith, hr⟩ fun x hx hx0 => by
      have h4 := hfr x hx hx0
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h4
      exact (hlim (x₀ + x) h4.1 h4.2.1 h4.2.2).comp (hsh x)).1
    have h4 : Tendsto (fun y : ℂ => y - x₀) (𝓝[H] (x₀ : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℂ => y - x₀) (𝓝 (x₀ : ℂ)) (𝓝 ((x₀ : ℂ) - x₀)) :=
          (continuous_id.sub (continuous_const (y := (x₀ : ℂ)))).tendsto (x₀ : ℂ)
        rw [sub_self] at this
        rw [Complex.ofReal_zero]; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have : 0 < y.im := hy
        show 0 < (y - (x₀ : ℂ)).im
        simpa using this
    refine (h3.comp h4).congr fun y => ?_
    simp only [Function.comp_apply, add_sub_cancel]
  -- infinity
  have hinf : Tendsto D (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
    obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ x ∈ ({X.edge .left s, W, X.edge .right s} : Set ℝ), |x| ≤ R₁ := by
      obtain ⟨R₁, h⟩ := hSf.isBounded.exists_norm_le; exact ⟨R₁, h⟩
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (Filter.mem_inf_principal.1
      ((al_infty ha (s := s)).eventually (ball_mem_nhds 0 one_pos)))
    obtain ⟨R₂, hR₂⟩ := hK.isBounded.exists_norm_le
    set r : ℝ := (max (|R₁|) (|R₂|) + 1)⁻¹ with hr
    have hr0 : 0 < r := by positivity
    have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → max (|R₁|) (|R₂|) + 1 < ‖-w⁻¹‖ := fun w hw hwr => by
      rw [norm_neg, norm_inv, lt_inv_comm₀ (by positivity) (norm_pos_iff.2 hw)]; exact hwr
    have hmH : ∀ w ∈ H, -w⁻¹ ∈ H := fun w hw => by
      have h3 : w ≠ 0 := fun h => by rw [h] at hw; exact absurd (show 0 < (0 : ℂ).im from hw) (by simp)
      show 0 < (-w⁻¹).im
      rw [im_neg_inv]; exact div_pos hw (Complex.normSq_pos.2 h3)
    have hmne : ∀ w ∈ H, w ≠ 0 := fun w hw h => by
      rw [h] at hw; exact absurd (show 0 < (0 : ℂ).im from hw) (by simp)
    have hbd : chartBound (fun w => D (-w⁻¹)) r := by
      intro u hu
      obtain ⟨C, hC, hCb⟩ := hg _ r (bank_inv ha hr0) u hu
      refine ⟨C + |p.σ| + Cs, by positivity, fun w hw => ?_⟩
      have hwn : ‖w‖ < u := by have := hw.2; rwa [mem_ball_zero_iff] at this
      have hwH' := hmH w hw.1
      have e1 : |n (Fi X s (-w⁻¹))| ≤ _ := hCb w hw
      have e2 : |al X s (-w⁻¹)| ≤ 1 := by
        have h3 : -w⁻¹ ∉ K := fun h => by
          have h4 := hR₂ _ h
          have h5 := hfar w (hmne w hw.1) (hwn.trans hu.2)
          linarith [le_abs_self R₂, le_max_right (|R₁|) (|R₂|)]
        have := hKs h3 hwH'
        simp only [dist_zero_right, Real.norm_eq_abs] at this
        exact this.le
      set m := 1 + max 0 (-Real.log w.im) with hm
      have hm1 : 1 ≤ m := by rw [hm]; linarith [le_max_left 0 (-Real.log w.im)]
      show |D (-w⁻¹)| ≤ _
      rw [hDe _ hwH']
      have e3 := hst (-w⁻¹)
      have e4 : |p.σ * al X s (-w⁻¹)| ≤ |p.σ| * 1 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      have e5 := abs_sub (n (Fi X s (-w⁻¹)) + p.σ * al X s (-w⁻¹)) (stepPart X s p d W (-w⁻¹))
      have e6 := abs_add_le (n (Fi X s (-w⁻¹))) (p.σ * al X s (-w⁻¹))
      nlinarith [abs_nonneg p.σ]
    have hharm' : Harmonic (halfDisk r) (fun w => D (-w⁻¹)) := fun w hw =>
      N4_1.harmonicAt_comp (f := fun w : ℂ => -w⁻¹) (hharm _ (hmH w hw.1)) (analyticAt_id.inv (hmne w hw.1)).neg
    have h3 := (removable_access r hr0 _ hharm' hbd 0 ⟨by linarith, hr0⟩ fun x hx hx0 => by
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
      have h4 := hfar x hxc (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx)
      have h5 : -x⁻¹ ∉ ({X.edge .left s, W, X.edge .right s} : Set ℝ) := fun h => by
        have h6 := hR₁ _ h
        have h7 : ‖-(x : ℂ)⁻¹‖ = |-x⁻¹| := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs]
        rw [h7] at h4
        linarith [le_abs_self R₁, le_max_left (|R₁|) (|R₂|)]
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h5
      refine (hlim (-x⁻¹) h5.1 h5.2.1 h5.2.2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h6 : ContinuousAt (fun w : ℂ => -w⁻¹) (x : ℂ) := (continuousAt_inv₀ hxc).neg
        have h7 := h6.tendsto
        have h8 : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h8] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hmH w hw).1
    have h4 : Tendsto (fun y : ℂ => -y⁻¹) (cocompact ℂ ⊓ 𝓟 H) (𝓝[H] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (tendsto_inv₀_cobounded (α := ℂ)).neg
        rw [neg_zero, Metric.cobounded_eq_cocompact] at this
        rw [Complex.ofReal_zero]; exact this.mono_left inf_le_left
      · filter_upwards [mem_inf_of_right (mem_principal_self H)] with y hy using hmH y hy
    refine (h3.comp h4).congr fun y => ?_
    simp only [Function.comp_apply, inv_neg, inv_inv, neg_neg]
  intro v hv
  obtain ⟨y, hy, rfl⟩ := hF.2.surjOn hv
  exact sub_eq_zero.1 (zero_of_limits hharm h0 hinf y hy)

end IGBlueprint.Lib.N29_8Fin
