import IGBlueprint.Lib.PrintedR4A

/-!
# A single valued branch of the field with the singularity

A polyline from `z` to infinity (the segments `p 0, …, p n` and then the ray going straight up)
carries the cut of `arg (· - z)`. Off the cut `lineK` is harmonic, has the singularity of
`-α arg (· - z) - β log |· - z|` plus `mirrorPart`, and vanishes on the real line.
`exists_cutK` multiplies it by a cutoff which is `1` near a given compact set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex InnerProductSpace
open scoped ComplexConjugate Real Manifold ContDiff

namespace IGBlueprint.PrintedIV

/-- The segments `p 0, …, p n` followed by the ray going up from `p n`. -/
def cutSet (p : ℕ → ℂ) (n : ℕ) : Set ℂ :=
  (⋃ k ∈ Finset.range n, segment ℝ (p k) (p (k + 1))) ∪
    (fun s : ℝ => p n + s * I) '' Ici 0

/-- The argument of `w - p 0` with its cut along `cutSet p n`. -/
def lineArg (p : ℕ → ℂ) (n : ℕ) (w : ℂ) : ℝ :=
  (∑ k ∈ Finset.range n, arg ((w - p k) / (w - p (k + 1)))) + arg (I * (w - p n)) - π / 2

/-- `mirrorPart - α arg (· - z) - β log |· - z|` with `z = p 0` and the cut `cutSet p n`. -/
def lineK (α β : ℝ) (p : ℕ → ℂ) (n : ℕ) (w : ℂ) : ℝ :=
  -α * (arg (w - conj (p 0)) + lineArg p n w) +
    β * (Real.log ‖w - conj (p 0)‖ - Real.log ‖w - p 0‖)

variable {p : ℕ → ℂ} {n : ℕ} {w : ℂ}

theorem isClosed_cutSet : IsClosed (cutSet p n) := by
  refine IsClosed.union (isClosed_biUnion_finset fun k _ => ?_) ?_
  · rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  · have h : Isometry fun s : ℝ => p n + s * I := by
      refine Isometry.of_dist_eq fun a b => ?_
      rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub,
        norm_real, dist_eq_norm]
    exact h.isClosedEmbedding.isClosedMap _ isClosed_Ici

theorem mem_cutSet_of_le {k : ℕ} (hk : k ≤ n) : p k ∈ cutSet p n := by
  rcases hk.lt_or_eq with h | h
  · exact Or.inl (mem_biUnion (Finset.mem_range.2 h) (left_mem_segment ℝ _ _))
  · exact Or.inr ⟨0, self_mem_Ici, by simp [h]⟩

theorem ne_of_notMem_cutSet (hw : w ∉ cutSet p n) {k : ℕ} (hk : k ≤ n) : w - p k ≠ 0 :=
  fun h => hw (by rw [sub_eq_zero.1 h]; exact mem_cutSet_of_le hk)

theorem div_mem_slitPlane (hw : w ∉ cutSet p n) {k : ℕ} (hk : k < n) :
    (w - p k) / (w - p (k + 1)) ∈ slitPlane := by
  have h1 := ne_of_notMem_cutSet hw hk.le
  have h2 := ne_of_notMem_cutSet hw (Nat.succ_le_of_lt hk)
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set r : ℝ := -((w - p k) / (w - p (k + 1))).re with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have e : (w - p k) / (w - p (k + 1)) = -(r : ℂ) := by
    apply Complex.ext <;> simp [hr, him]
  rw [div_eq_iff h2] at e
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hr1' : (1 : ℂ) + r ≠ 0 := by exact_mod_cast hr1.ne'
  refine hw (Or.inl (mem_biUnion (Finset.mem_range.2 hk) ?_))
  refine ⟨1 / (1 + r), r / (1 + r), by positivity, by positivity, by field_simp, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination -e

theorem ray_mem_slitPlane (hw : w ∉ cutSet p n) : I * (w - p n) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  refine hw (Or.inr ⟨(w - p n).im, ?_, ?_⟩)
  · simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at hre
    exact mem_Ici.2 (by linarith)
  · simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add] at him
    apply Complex.ext
    · simp only [sub_re] at him; simp; linarith
    · simp

theorem sub_conj_mem_slitPlane (h : -(p 0).im < w.im) : w - conj (p 0) ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  rw [sub_im, conj_im]; intro hc; linarith

theorem harmonicAt_lineArg (hw : w ∉ cutSet p n) : HarmonicAt (lineArg p n) w := by
  have hsum : HarmonicAt (fun w => ∑ k ∈ Finset.range n, arg ((w - p k) / (w - p (k + 1)))) w := by
    have h : ∀ k ∈ Finset.range n,
        HarmonicAt (fun w => arg ((w - p k) / (w - p (k + 1)))) w := fun k hk => by
      have hk' := Finset.mem_range.1 hk
      have ha : AnalyticAt ℂ (fun w => log ((w - p k) / (w - p (k + 1)))) w :=
        ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
          (ne_of_notMem_cutSet hw (Nat.succ_le_of_lt hk'))).clog (div_mem_slitPlane hw hk')
      simpa only [log_im] using ha.harmonicAt_im
    clear hw
    revert h
    induction Finset.range n using Finset.induction with
    | empty => exact fun _ => by simpa using harmonicAt_const (x := w) (c := (0 : ℝ))
    | insert a s ha ih =>
      intro h
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
  have hr : HarmonicAt (fun w => arg (I * (w - p n))) w := by
    have ha : AnalyticAt ℂ (fun w => log (I * (w - p n))) w :=
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).clog (ray_mem_slitPlane hw)
    simpa only [log_im] using ha.harmonicAt_im
  exact (hsum.add hr).sub (harmonicAt_const (x := w) (c := π / 2))

theorem harmonicAt_lineK (α β : ℝ) (hw : w ∉ cutSet p n) (him : -(p 0).im < w.im) :
    HarmonicAt (lineK α β p n) w := by
  have hc := sub_conj_mem_slitPlane (p := p) him
  have h1 : HarmonicAt (fun w => arg (w - conj (p 0))) w := by
    have ha : AnalyticAt ℂ (fun w => log (w - conj (p 0))) w :=
      (analyticAt_id.sub analyticAt_const).clog hc
    simpa only [log_im] using ha.harmonicAt_im
  have h2 : HarmonicAt (fun w => Real.log ‖w - conj (p 0)‖) w :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (slitPlane_ne_zero hc)
  have h3 : HarmonicAt (fun w => Real.log ‖w - p 0‖) w :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (ne_of_notMem_cutSet hw (Nat.zero_le n))
  exact ((h1.add (harmonicAt_lineArg hw)).const_smul (c := -α)).add
    ((h2.sub h3).const_smul (c := β))

/-! ### The direction of `w - p 0` -/

/-- `z / |z|`. -/
def unitOf (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem unitOf_mul (a b : ℂ) : unitOf (a * b) = unitOf a * unitOf b := by
  simp only [unitOf, norm_mul, ofReal_mul, div_mul_div_comm]

theorem unitOf_ne_zero {a : ℂ} (ha : a ≠ 0) : unitOf a ≠ 0 :=
  div_ne_zero ha (by exact_mod_cast (norm_pos_iff.2 ha).ne')

theorem exp_arg_mul_I' {a : ℂ} (ha : a ≠ 0) : exp (arg a * I) = unitOf a := by
  have h : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ha).ne'
  rw [unitOf, eq_div_iff h, mul_comm]
  exact norm_mul_exp_arg_mul_I a

theorem exp_lineArg (hw : ∀ k ≤ n, w - p k ≠ 0) : exp (lineArg p n w * I) = unitOf (w - p 0) := by
  have hsum : ∀ m ≤ n, exp ((∑ k ∈ Finset.range m, arg ((w - p k) / (w - p (k + 1))) : ℝ) * I)
      = unitOf (w - p 0) / unitOf (w - p m) := by
    intro m hm
    induction m with
    | zero => simp [div_self (unitOf_ne_zero (hw 0 (Nat.zero_le n)))]
    | succ m ih =>
      have hm' : m ≤ n := (Nat.le_succ m).trans hm
      rw [Finset.sum_range_succ, ofReal_add, add_mul, Complex.exp_add, ih hm',
        exp_arg_mul_I' (div_ne_zero (hw m hm') (hw _ hm))]
      have e : unitOf ((w - p m) / (w - p (m + 1))) = unitOf (w - p m) / unitOf (w - p (m + 1)) := by
        rw [eq_div_iff (unitOf_ne_zero (hw _ hm)), ← unitOf_mul, div_mul_cancel₀ _ (hw _ hm)]
      rw [e, div_mul_div_cancel₀ (unitOf_ne_zero (hw m hm'))]
  have hI : exp ((π / 2 : ℝ) * I) = I := by
    push_cast; exact exp_pi_div_two_mul_I
  have hIu : unitOf I = I := by simp [unitOf]
  rw [lineArg, ofReal_sub, ofReal_add, sub_mul, add_mul, Complex.exp_sub, Complex.exp_add,
    hsum n le_rfl, exp_arg_mul_I' (mul_ne_zero I_ne_zero (hw n le_rfl)), unitOf_mul, hIu, hI]
  have := unitOf_ne_zero (hw n le_rfl)
  field_simp

/-! ### The boundary values -/

theorem cutSet_subset_H (hp : ∀ k ≤ n, 0 < (p k).im) : ∀ w ∈ cutSet p n, 0 < w.im := by
  rintro w (h | ⟨s, hs, rfl⟩)
  · obtain ⟨k, hk, hw⟩ := mem_iUnion₂.1 h
    have hk' := Finset.mem_range.1 hk
    exact (convex_halfSpace_im_gt 0).segment_subset (hp k hk'.le)
      (hp (k + 1) (Nat.succ_le_of_lt hk')) hw
  · have : (0 : ℝ) ≤ s := hs
    have := hp n le_rfl
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith

theorem tendsto_arg_sub_div {ι : Type*} {l : Filter ι} {f : ι → ℂ} (hf : Tendsto f l (cocompact ℂ))
    (a b : ℂ) : Tendsto (fun x => arg ((f x - a) / (f x - b))) l (𝓝 0) := by
  have hn : Tendsto (fun x => ‖f x‖) l atTop := tendsto_norm_cocompact_atTop.comp hf
  have hne : ∀ᶠ x in l, f x ≠ 0 := by
    filter_upwards [hn.eventually_gt_atTop 0] with x hx
    exact norm_pos_iff.1 hx
  have hinv : Tendsto (fun x => (f x)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have h0 : ∀ c : ℂ, Tendsto (fun x => 1 - c * (f x)⁻¹) l (𝓝 1) := fun c => by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hinv.const_mul c)
  have h1 : Tendsto (fun x => (f x - a) / (f x - b)) l (𝓝 1) := by
    have := (h0 a).div (h0 b) one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [hne] with x hx
    simp only [Pi.div_apply]
    rw [← mul_div_mul_right _ _ hx]
    congr 1 <;> field_simp
  have := (continuousAt_arg (x := 1) (by simp [mem_slitPlane_iff])).tendsto.comp h1
  rwa [arg_one] at this

theorem tendsto_arg_ray {ι : Type*} {l : Filter ι} {f : ι → ℂ} (hre : Tendsto (fun x => (f x).re) l atTop)
    {M : ℝ} (him : ∀ᶠ x in l, |(f x).im| ≤ M) (a : ℂ) :
    Tendsto (fun x => arg (I * (f x - a))) l (𝓝 (π / 2)) := by
  set t : ι → ℝ := fun x => (f x - a).re with ht
  have htt : Tendsto t l atTop :=
    (tendsto_atTop_add_const_right l (-a.re) hre).congr fun x => by
      simp [ht, sub_eq_add_neg]
  have hq : Tendsto (fun x => (f x - a).im * (t x)⁻¹) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => (M + |a.im|) * (t x)⁻¹) ?_ ?_
    · filter_upwards [him, htt.eventually_gt_atTop 0] with x hx hx0
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hx0.le]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hx0.le)
      rw [Real.norm_eq_abs, sub_im]
      exact (abs_sub _ _).trans (by linarith)
    · simpa using (tendsto_inv_atTop_zero.comp htt).const_mul (M + |a.im|)
  have h1 : Tendsto (fun x => I - (((f x - a).im * (t x)⁻¹ : ℝ) : ℂ)) l (𝓝 I) := by
    simpa using (tendsto_const_nhds (x := I)).sub ((continuous_ofReal.tendsto 0).comp hq)
  have h2 := (continuousAt_arg (x := I) (by simp [mem_slitPlane_iff])).tendsto.comp h1
  rw [arg_I] at h2
  refine h2.congr' ?_
  filter_upwards [htt.eventually_gt_atTop 0] with x hx
  have hx' : (t x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have e : I * (f x - a) = (t x : ℂ) * (I - (((f x - a).im * (t x)⁻¹ : ℝ) : ℂ)) := by
    have h : f x - a = (t x : ℂ) + ((f x - a).im : ℂ) * I := (re_add_im _).symm
    conv_lhs => rw [h]
    push_cast
    field_simp
    linear_combination ((f x - a).im : ℂ) * I_sq
  simp only [Function.comp_apply]
  rw [e, arg_real_mul _ hx]

/-- The argument vanishes far to the right. -/
theorem tendsto_lineArg {ι : Type*} {l : Filter ι} {f : ι → ℂ} (hre : Tendsto (fun x => (f x).re) l atTop)
    {M : ℝ} (him : ∀ᶠ x in l, |(f x).im| ≤ M) (p : ℕ → ℂ) (n : ℕ) :
    Tendsto (fun x => lineArg p n (f x)) l (𝓝 0) := by
  have hf : Tendsto f l (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun x => re_le_norm (f x)) hre
  have hs := tendsto_finsetSum (Finset.range n)
    fun k (_ : k ∈ Finset.range n) => tendsto_arg_sub_div hf (p k) (p (k + 1))
  rw [Finset.sum_const_zero] at hs
  have h := (hs.add (tendsto_arg_ray hre him (p n))).sub_const (π / 2)
  rwa [zero_add, sub_self] at h

/-- The two angles cancel on the real line. -/
theorem arg_add_lineArg_ofReal (hp : ∀ k ≤ n, 0 < (p k).im) (x : ℝ) :
    arg ((x : ℂ) - conj (p 0)) + lineArg p n x = 0 := by
  set g : ℝ → ℝ := fun x => arg ((x : ℂ) - conj (p 0)) + lineArg p n x with hg
  have hout : ∀ x : ℝ, (x : ℂ) ∉ cutSet p n := fun x h => by
    have := cutSet_subset_H hp _ h; simp at this
  have him : ∀ x : ℝ, -(p 0).im < (x : ℂ).im := fun x => by
    have := hp 0 (Nat.zero_le n); simpa using this
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousAt (fun w => arg (w - conj (p 0)) + lineArg p n w) (x : ℂ) := by
      refine ContinuousAt.add ?_ ?_
      · exact (continuousAt_arg (sub_conj_mem_slitPlane (him x))).comp
          (f := fun w => w - conj (p 0)) (by fun_prop)
      · exact (harmonicAt_lineArg (hout x)).1.continuousAt
    exact h1.comp (f := fun x : ℝ => (x : ℂ)) continuous_ofReal.continuousAt
  have hexp : ∀ x : ℝ, exp (g x * I) = 1 := fun x => by
    have hne : (x : ℂ) - p 0 ≠ 0 := ne_of_notMem_cutSet (hout x) (Nat.zero_le n)
    have hne' : (x : ℂ) - conj (p 0) ≠ 0 := slitPlane_ne_zero (sub_conj_mem_slitPlane (him x))
    simp only [hg, ofReal_add]
    rw [add_mul, Complex.exp_add, exp_arg_mul_I' hne',
      exp_lineArg fun k hk => ne_of_notMem_cutSet (hout x) hk]
    have e : (x : ℂ) - conj (p 0) = conj ((x : ℂ) - p 0) := by rw [map_sub, conj_ofReal]
    have hn : (‖(x : ℂ) - p 0‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne).ne'
    rw [e, unitOf, unitOf, norm_conj, div_mul_div_comm, mul_comm (conj _), mul_conj,
      normSq_eq_norm_sq, ofReal_pow, sq, div_self (mul_ne_zero hn hn)]
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hre : Tendsto (fun x : ℝ => (x : ℂ).re) atTop atTop := tendsto_id
    have hc : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun x => re_le_norm (x : ℂ)) hre
    have h1 : Tendsto (fun x : ℝ => arg ((x : ℂ) - conj (p 0))) atTop (𝓝 0) := by
      have h := tendsto_arg_sub_div hc (conj (p 0)) (-0 : ℂ)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx' : (0 : ℝ) < x⁻¹ := inv_pos.2 hx
      rw [neg_zero, sub_zero, div_eq_inv_mul, ← ofReal_inv, arg_real_mul _ hx']
    have h2 := tendsto_lineArg hre (M := 0) (Eventually.of_forall fun x => by simp) p n
    simpa only [add_zero] using h1.add h2
  have hzero : g x = 0 := by
    have hint : ∀ y : ℝ, ∃ m : ℤ, g y = m * (2 * π) := fun y => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (hexp y)
      refine ⟨m, ?_⟩
      have := congrArg Complex.im hm
      simpa using this
    -- an integer valued continuous function which tends to `0` is `0`
    have hcos : ∀ y, g y ≠ π := fun y h => by
      obtain ⟨m, hm⟩ := hint y
      rw [h] at hm
      have : (2 * m : ℤ) = 1 := by
        have h2 : (2 * (m : ℝ)) = 1 := by
          have := Real.pi_pos
          nlinarith [mul_right_cancel₀ this.ne' (show (2 * (m : ℝ)) * π = 1 * π by linarith)]
        exact_mod_cast h2
      omega
    have hcos' : ∀ y, g y ≠ -π := fun y h => by
      obtain ⟨m, hm⟩ := hint y
      rw [h] at hm
      have : (2 * m : ℤ) = -1 := by
        have h2 : (2 * (m : ℝ)) = -1 :=
          mul_right_cancel₀ Real.pi_pos.ne' (show (2 * (m : ℝ)) * π = -1 * π by linarith)
        exact_mod_cast h2
      omega
    obtain ⟨y, hy⟩ := (hlim.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)).exists
    have hx : g x ∈ Ioo (-π) π := by
      constructor
      · by_contra h
        obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x, not_lt.1 h⟩ ⟨y, hy.1.le⟩
        exact hcos' c hc
      · by_contra h
        obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨y, hy.2.le⟩ ⟨x, not_lt.1 h⟩
        exact hcos c hc
    obtain ⟨m, hm⟩ := hint x
    have hm0 : m = 0 := by
      have hpi := Real.pi_pos
      rw [hm] at hx
      have h1 : (-1 : ℝ) < m := by
        by_contra h
        have : (m : ℝ) * (2 * π) ≤ -1 * (2 * π) :=
          mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
        linarith [hx.1]
      have h2 : (m : ℝ) < 1 := by
        by_contra h
        have : 1 * (2 * π) ≤ (m : ℝ) * (2 * π) :=
          mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
        linarith [hx.2]
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    rw [hm, hm0]; simp
  exact hzero

/-- The branch vanishes on the real line. -/
theorem lineK_ofReal (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) (x : ℝ) : lineK α β p n x = 0 := by
  have hnorm : ‖(x : ℂ) - conj (p 0)‖ = ‖(x : ℂ) - p 0‖ := by
    rw [show (x : ℂ) - conj (p 0) = conj ((x : ℂ) - p 0) by rw [map_sub, conj_ofReal], norm_conj]
  rw [lineK, arg_add_lineArg_ofReal hp, hnorm]; ring

/-! ### The odd extension and the cutoff -/

theorem contDiffAt_lineK (α β : ℝ) (hw : w ∉ cutSet p n) (him : -(p 0).im < w.im) :
    ContDiffAt ℝ ∞ (lineK α β p n) w := by
  have hc := sub_conj_mem_slitPlane (p := p) him
  have hlog : ∀ {g : ℂ → ℂ}, ContDiffAt ℝ ∞ g w → g w ∈ slitPlane →
      ContDiffAt ℝ ∞ (fun w => arg (g w)) w := fun {g} hg hs => by
    have h1 : ContDiffAt ℝ ∞ (fun w => log (g w)) w :=
      ((contDiffAt_log hs).restrict_scalars ℝ).comp w hg
    simpa only [Function.comp_def, imCLM_apply, log_im] using imCLM.contDiff.contDiffAt.comp w h1
  have hsub : ∀ a : ℂ, ContDiffAt ℝ ∞ (fun w : ℂ => w - a) w := fun a => by fun_prop
  refine ContDiffAt.add (contDiffAt_const.mul (ContDiffAt.add (hlog (hsub _) hc) ?_))
    (contDiffAt_const.mul (ContDiffAt.sub ?_ ?_))
  · refine ContDiffAt.sub (ContDiffAt.add (ContDiffAt.sum fun k hk => ?_)
      (hlog (contDiffAt_const.mul (hsub _)) (ray_mem_slitPlane hw))) contDiffAt_const
    have hk' := Finset.mem_range.1 hk
    exact hlog ((hsub _).mul ((hsub _).inv (ne_of_notMem_cutSet hw (Nat.succ_le_of_lt hk'))))
      (div_mem_slitPlane hw hk')
  · exact ((hsub _).norm ℝ (slitPlane_ne_zero hc)).log (norm_ne_zero_iff.2 (slitPlane_ne_zero hc))
  · have h := ne_of_notMem_cutSet hw (Nat.zero_le n)
    exact ((hsub _).norm ℝ h).log (norm_ne_zero_iff.2 h)

/-- `lineK` in the upper half plane, continued oddly to the lower one. -/
def oddK (α β : ℝ) (p : ℕ → ℂ) (n : ℕ) (w : ℂ) : ℝ :=
  if 0 ≤ w.im then lineK α β p n w else -lineK α β p n (conj w)

theorem oddK_conj (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) (w : ℂ) :
    oddK α β p n (conj w) = -oddK α β p n w := by
  rcases lt_trichotomy w.im 0 with h | h | h
  · rw [oddK, oddK, ite_eq_left (by rw [conj_im]; linarith), ite_eq_right (not_le.2 h), neg_neg]
  · have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [h])
    have h0 : oddK α β p n w = 0 := by
      rw [oddK, ite_eq_left h.ge, e, lineK_ofReal α β hp]
    rw [show conj w = w by rw [e, conj_ofReal], h0, neg_zero]
  · rw [oddK, oddK, ite_eq_right (by rw [conj_im]; linarith), ite_eq_left h.le, conj_conj]

/-- Near the real line the odd continuation is `lineK` itself. -/
theorem eventually_lineK_add_conj (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) (x : ℝ) :
    ∀ᶠ w in 𝓝 (x : ℂ), lineK α β p n w + lineK α β p n (conj w) = 0 := by
  have h0 := hp 0 (Nat.zero_le n)
  have hx : (x : ℂ) ∉ cutSet p n := fun h => by
    have := cutSet_subset_H hp _ h; simp at this
  set g : ℂ → ℝ := fun w => (arg (w - conj (p 0)) + lineArg p n w) +
    (arg (conj w - conj (p 0)) + lineArg p n (conj w)) with hg
  have hgx : ContinuousAt g x := by
    have h1 : ContinuousAt (fun w => arg (w - conj (p 0)) + lineArg p n w) (x : ℂ) := by
      refine ContinuousAt.add ?_ ?_
      · exact (continuousAt_arg (sub_conj_mem_slitPlane (by simpa using h0))).comp
          (f := fun w => w - conj (p 0)) (by fun_prop)
      · exact (harmonicAt_lineArg hx).1.continuousAt
    have h2 : ContinuousAt (fun w => arg (w - conj (p 0)) + lineArg p n w) (conj (x : ℂ)) := by
      rw [conj_ofReal]; exact h1
    exact h1.add (h2.comp (f := fun w : ℂ => conj w) continuous_conj.continuousAt)
  have hg0 : g x = 0 := by
    simp only [hg, conj_ofReal, arg_add_lineArg_ofReal hp, add_zero]
  have hsmall : ∀ᶠ w in 𝓝 (x : ℂ), g w ∈ Ioo (-(2 * π)) (2 * π) := by
    refine hgx.eventually_mem (Ioo_mem_nhds ?_ ?_) <;> rw [hg0] <;> linarith [Real.pi_pos]
  have hav : ∀ᶠ w in 𝓝 (x : ℂ), w ∉ cutSet p n :=
    isClosed_cutSet.isOpen_compl.mem_nhds hx
  have hav' : ∀ᶠ w in 𝓝 (x : ℂ), conj w ∉ cutSet p n := by
    have : Tendsto (fun w : ℂ => conj w) (𝓝 (x : ℂ)) (𝓝 x) := by
      simpa using continuous_conj.tendsto (x : ℂ)
    exact this.eventually hav
  have him : ∀ᶠ w in 𝓝 (x : ℂ), -(p 0).im < w.im ∧ w.im < (p 0).im :=
    (continuous_im.tendsto (x : ℂ)).eventually (Ioo_mem_nhds (by simpa using h0) (by simpa using h0))
  filter_upwards [hsmall, hav, hav', him] with w hs hw hw' hi
  have hne := ne_of_notMem_cutSet hw (Nat.zero_le n)
  have hne' := ne_of_notMem_cutSet hw' (Nat.zero_le n)
  have hc : w - conj (p 0) ≠ 0 := slitPlane_ne_zero (sub_conj_mem_slitPlane hi.1)
  have hc' : conj w - conj (p 0) ≠ 0 :=
    slitPlane_ne_zero (sub_conj_mem_slitPlane (by rw [conj_im]; linarith [hi.2]))
  have e1 : conj w - conj (p 0) = conj (w - p 0) := by rw [map_sub]
  have e2 : conj w - p 0 = conj (w - conj (p 0)) := by rw [map_sub, conj_conj]
  have hzero : g w = 0 := by
    have hexp : exp (g w * I) = 1 := by
      simp only [hg, ofReal_add, add_mul, Complex.exp_add]
      rw [exp_arg_mul_I' hc, exp_lineArg fun k hk => ne_of_notMem_cutSet hw hk, exp_arg_mul_I' hc',
        exp_lineArg fun k hk => ne_of_notMem_cutSet hw' hk, e1, e2]
      have key : ∀ a : ℂ, a ≠ 0 → unitOf a * unitOf (conj a) = 1 := fun a ha => by
        have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ha).ne'
        rw [unitOf, unitOf, norm_conj, div_mul_div_comm, mul_conj, normSq_eq_norm_sq, ofReal_pow,
          sq, div_self (mul_ne_zero hn hn)]
      have k1 := key (w - p 0) hne
      have k2 := key (w - conj (p 0)) hc
      linear_combination unitOf (w - conj (p 0)) * unitOf (conj (w - conj (p 0))) * k1 + k2
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
    have hm' : g w = m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hpi := Real.pi_pos
    rw [hm'] at hs
    have h1 : (-1 : ℝ) < m := by
      by_contra h
      have : (m : ℝ) * (2 * π) ≤ -1 * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith [hs.1]
    have h2 : (m : ℝ) < 1 := by
      by_contra h
      have : 1 * (2 * π) ≤ (m : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith [hs.2]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    have : m = 0 := by omega
    rw [hm', this]; simp
  have n1 : ‖conj w - conj (p 0)‖ = ‖w - p 0‖ := by rw [e1, norm_conj]
  have n2 : ‖conj w - p 0‖ = ‖w - conj (p 0)‖ := by rw [e2, norm_conj]
  simp only [lineK, n1, n2]
  simp only [hg] at hzero
  linear_combination -α * hzero

theorem eventually_oddK_eq (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) (x : ℝ) :
    oddK α β p n =ᶠ[𝓝 (x : ℂ)] lineK α β p n := by
  filter_upwards [eventually_lineK_add_conj α β hp x] with w hw
  rw [oddK]; split_ifs
  · rfl
  · linarith

theorem contDiffAt_oddK (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) (hw : w ∉ cutSet p n)
    (hw' : conj w ∉ cutSet p n) : ContDiffAt ℝ ∞ (oddK α β p n) w := by
  have h0 := hp 0 (Nat.zero_le n)
  rcases lt_trichotomy w.im 0 with h | h | h
  · have e : oddK α β p n =ᶠ[𝓝 w] fun v => -lineK α β p n (conj v) := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with v hv
      rw [oddK, ite_eq_right (not_le.2 hv)]
    have h1 : ContDiffAt ℝ ∞ (lineK α β p n) (conjCLE w) := by
      exact contDiffAt_lineK α β hw' (show -(p 0).im < (conj w).im by rw [conj_im]; linarith)
    exact ((h1.comp w conjCLE.contDiff.contDiffAt).neg).congr_of_eventuallyEq e
  · have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [h])
    refine (contDiffAt_lineK α β hw (by rw [h]; linarith)).congr_of_eventuallyEq ?_
    rw [e]; exact eventually_oddK_eq α β hp _
  · have e : oddK α β p n =ᶠ[𝓝 w] lineK α β p n := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with v hv
      rw [oddK, ite_eq_left (le_of_lt hv)]
    exact (contDiffAt_lineK α β hw (by linarith)).congr_of_eventuallyEq e

/-- A smooth compactly supported function, odd in the imaginary part, which is the branch near a
given compact set `C` of the closed half plane away from the cut. -/
theorem exists_cutK (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) {C : Set ℂ} (hC : IsCompact C)
    (hCH : ∀ w ∈ C, 0 ≤ w.im) (hCp : Disjoint C (cutSet p n)) :
    ∃ K : ℂ → ℝ, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧ (∀ w, K (conj w) = -K w) ∧
      ∀ w ∈ C, ∀ᶠ v in 𝓝 w, 0 ≤ v.im → K v = lineK α β p n v := by
  set D : Set ℂ := cutSet p n ∪ (fun w => conj w) ⁻¹' cutSet p n with hD
  have hDc : IsClosed D := isClosed_cutSet.union (isClosed_cutSet.preimage continuous_conj)
  set C' : Set ℂ := C ∪ (fun w => conj w) '' C with hC'
  have hC'c : IsCompact C' := hC.union (hC.image continuous_conj)
  have hC'D : Disjoint C' D := by
    refine disjoint_left.2 fun w hw hwD => ?_
    rcases hw with hw | ⟨v, hv, rfl⟩
    · rcases hwD with h | h
      · exact disjoint_left.1 hCp hw h
      · have := cutSet_subset_H hp _ h
        rw [conj_im] at this
        linarith [hCH w hw]
    · rcases hwD with h | h
      · have := cutSet_subset_H hp _ h
        rw [conj_im] at this
        linarith [hCH v hv]
      · rw [mem_preimage, conj_conj] at h
        exact disjoint_left.1 hCp hv h
  obtain ⟨R, hR⟩ := hC'c.isBounded.subset_ball (0 : ℂ)
  set U : Set ℂ := Dᶜ ∩ ball 0 R with hU
  have hUo : IsOpen U := hDc.isOpen_compl.inter isOpen_ball
  have hCU : C' ⊆ U := fun w hw => ⟨disjoint_left.1 hC'D hw, hR hw⟩
  obtain ⟨δ, hδ, hδU⟩ := hC'c.exists_cthickening_subset_open hUo hCU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓘(ℝ, ℂ))
    (n := (⊤ : ℕ∞)) (s := (thickening δ C')ᶜ) (t := cthickening (δ / 2) C')
    isOpen_thickening.isClosed_compl isClosed_cthickening (disjoint_compl_left_iff_subset.2
      (cthickening_subset_thickening' hδ (half_lt_self hδ) C'))
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hsupp : tsupport χ ⊆ cthickening δ C' := by
    refine closure_minimal (fun w hw => ?_) isClosed_cthickening
    by_contra h
    have hw' : w ∈ (thickening δ C')ᶜ := fun h' => h (thickening_subset_cthickening _ _ h')
    exact hw (hχ0.self_of_nhdsSet w hw')
  have hsuppU : tsupport χ ⊆ U := hsupp.trans hδU
  set c : ℂ → ℝ := fun w => χ w * χ (conj w) with hc
  have hcs : ContDiff ℝ ∞ c := hχs.mul (hχs.comp conjCLE.contDiff)
  refine ⟨fun w => c w * oddK α β p n w, ?_, ?_, fun w => ?_, fun w hw => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport χ ∧ conj w ∈ tsupport χ
    · have h1 := (hsuppU hw.1).1
      have h2 := (hsuppU hw.2).1
      exact hcs.contDiffAt.mul (contDiffAt_oddK α β hp (fun h => h1 (Or.inl h))
        (fun h => h1 (Or.inr h)))
    · have h : (fun v => c v * oddK α β p n v) =ᶠ[𝓝 w] fun _ => 0 := by
        rcases not_and_or.1 hw with hw | hw
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with v hv
          simp [hc, hv]
        · have := (continuous_conj.tendsto w).eventually (notMem_tsupport_iff_eventuallyEq.1 hw)
          filter_upwards [this] with v hv
          have hv' : χ (conj v) = 0 := hv
          simp [hc, hv']
      exact contDiffAt_const.congr_of_eventuallyEq h
  · have hK : HasCompactSupport χ :=
      (hC'c.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
    exact (hK.mul_right (f' := fun w => χ (conj w))).mul_right
  · have e : c (conj w) = c w := by simp only [hc, conj_conj, mul_comm]
    simp only [e, oddK_conj α β hp, mul_neg]
  · have h : C' ⊆ thickening (δ / 2) C' := self_subset_thickening (half_pos hδ) C'
    have h1 : ∀ᶠ v in 𝓝 w, χ v = 1 := by
      filter_upwards [isOpen_thickening.mem_nhds (h (Or.inl hw))] with v hv
      exact hχ1.self_of_nhdsSet v (thickening_subset_cthickening _ _ hv)
    have h2 : ∀ᶠ v in 𝓝 w, χ (conj v) = 1 := by
      refine (continuous_conj.tendsto w).eventually (p := fun u => χ u = 1) ?_
      filter_upwards [isOpen_thickening.mem_nhds (h (Or.inr ⟨w, hw, rfl⟩))] with v hv
      exact hχ1.self_of_nhdsSet v (thickening_subset_cthickening _ _ hv)
    filter_upwards [h1, h2] with v hv1 hv2 hv
    simp only [hc, hv1, hv2, one_mul, mul_one, oddK, ite_eq_left hv]

end IGBlueprint.PrintedIV
