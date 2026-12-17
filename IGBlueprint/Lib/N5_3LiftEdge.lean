import IGBlueprint.Lib.N5_3LiftBase

/-! Principal values of the normalized secant lift at the end and at ordered boundary points.
From a point of the unit circle every other point of the closed disk is strictly in its inward
half-plane. A single continuous argument on that half-plane determines all the forward
secants from the boundary point. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N5_3LiftEdge

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase

/-- A point of the closed unit disk other than `1` has real part strictly below one. -/
theorem re_lt_one_of_ne {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) : z.re < 1 := by
  have hle : z.re ≤ 1 := (le_trans (le_abs_self _) (Complex.abs_re_le_norm z)).trans hz
  refine lt_of_le_of_ne hle fun he => hne ?_
  have hs : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply, he] at hs
  have him : z.im = 0 := by nlinarith
  exact Complex.ext (by simpa using he) (by simpa using him)

/-- Two arguments of the same point that differ by less than one turn coincide. -/
theorem eq_of_argOf_of_abs_sub_lt {z : ℂ} {a b : ℝ} (ha : ArgOf a z) (hb : ArgOf b z)
    (h : |a - b| < 2 * π) : a = b := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha.1
  have he : exp ((a : ℂ) * I) = exp ((b : ℂ) * I) := mul_left_cancel₀ hn (ha.2.symm.trans hb.2)
  obtain ⟨n, hn'⟩ := exp_eq_exp_iff_exists_int.1 he
  have hi := congrArg Complex.im hn'
  simp at hi
  have hd : a - b = (n : ℝ) * (2 * π) := by linarith
  rw [hd, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at h
  have habs : |(n : ℝ)| < 1 := by
    by_contra hn
    exact (not_lt_of_ge (by nlinarith [Real.pi_pos, le_of_not_gt hn] : 2 * π ≤ |(n : ℝ)| * (2 * π))) h
  have hn0 : n = 0 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 habs
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  simp [hn0] at hd
  exact sub_eq_zero.1 hd

/-- The normalized lift of a forward secant to the terminal endpoint `1` is principal. -/
theorem principal_to_end {γ : ℝ → ℂ} {a : ℝ × ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (h₀ : γ 0 = -1) (h₁ : γ 1 = 1)
    (hd : ∀ t ∈ Icc 0 1, ‖γ t‖ ≤ 1) (ha : ContinuousOn a orderedTriangle)
    (ha' : ∀ p ∈ orderedTriangle, ArgOf (a p) (secant γ p)) (ha₀ : a (0, 1) = 0) :
    ∀ s ∈ Ico (0 : ℝ) 1, a (s, 1) = arg (1 - γ s) := by
  have htri (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : (s, (1 : ℝ)) ∈ orderedTriangle :=
    ⟨hs.1, hs.2, le_rfl⟩
  have hpos (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : 0 < (1 - γ s).re := by
    have hne : γ s ≠ 1 := fun he => hs.2.ne (hi (Ico_subset_Icc_self hs)
      ⟨zero_le_one, le_rfl⟩ (he.trans h₁.symm))
    have h := re_lt_one_of_ne (hd s (Ico_subset_Icc_self hs)) hne
    simp only [sub_re, one_re]
    linarith
  have hc : ContinuousOn (fun s : ℝ => 1 - γ s) (Ico 0 1) :=
    (continuousOn_const.sub hγ).mono Ico_subset_Icc_self
  have hp : ContinuousOn (fun s : ℝ => arg (1 - γ s)) (Ico 0 1) :=
    continuousOn_arg.comp hc fun s hs => mem_slitPlane_iff.2 (Or.inl (hpos s hs))
  have hl : ContinuousOn (fun s : ℝ => a (s, 1)) (Ico 0 1) :=
    ha.comp (continuous_id.prodMk continuous_const).continuousOn htri
  refine arg_lifts_eqOn isPreconnected_Ico (f := fun s => 1 - γ s) hl hp ?_ ?_ (z₀ := 0) ⟨le_rfl, zero_lt_one⟩ ?_
  · intro s hs
    simpa only [secant, h₁] using ha' (s, 1) (htri s hs)
  · intro s hs
    exact argOf_arg fun h => (hpos s hs).ne' (by simp [h])
  · rw [ha₀, h₀]
    exact (arg_eq_zero_of_pos (by norm_num) (by norm_num)).symm

/-- Forward secants from the initial endpoint `-1` also have principal argument. -/
theorem principal_from_start {γ : ℝ → ℂ} {a : ℝ × ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (h₀ : γ 0 = -1) (h₁ : γ 1 = 1)
    (hd : ∀ t ∈ Icc 0 1, ‖γ t‖ ≤ 1) (ha : ContinuousOn a orderedTriangle)
    (ha' : ∀ p ∈ orderedTriangle, ArgOf (a p) (secant γ p)) (ha₀ : a (0, 1) = 0) :
    ∀ t ∈ Ioc (0 : ℝ) 1, a (0, t) = arg (γ t + 1) := by
  have htri (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ((0 : ℝ), t) ∈ orderedTriangle :=
    ⟨le_rfl, ht.1, ht.2⟩
  have hpos (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < (γ t + 1).re := by
    have hne : -γ t ≠ 1 := fun he => ht.1.ne' (hi (Ioc_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩
      (by rw [h₀]; exact neg_eq_iff_eq_neg.1 he))
    have h := re_lt_one_of_ne (by simpa using hd t (Ioc_subset_Icc_self ht) : ‖-γ t‖ ≤ 1) hne
    simp only [neg_re] at h
    simp only [add_re, one_re]
    linarith
  have hc : ContinuousOn (fun t : ℝ => γ t + 1) (Ioc 0 1) :=
    (hγ.add continuousOn_const).mono Ioc_subset_Icc_self
  have hp : ContinuousOn (fun t : ℝ => arg (γ t + 1)) (Ioc 0 1) :=
    continuousOn_arg.comp hc fun t ht => mem_slitPlane_iff.2 (Or.inl (hpos t ht))
  have hl : ContinuousOn (fun t : ℝ => a (0, t)) (Ioc 0 1) :=
    ha.comp (continuous_const.prodMk continuous_id).continuousOn htri
  refine arg_lifts_eqOn isPreconnected_Ioc (f := fun t => γ t + 1) hl hp ?_ ?_ (z₀ := 1) ⟨zero_lt_one, le_rfl⟩ ?_
  · intro t ht
    simpa only [secant, h₀, sub_neg_eq_add] using ha' (0, t) (htri t ht)
  · intro t ht
    exact argOf_arg fun h => (hpos t ht).ne' (by simp [h])
  · rw [ha₀, h₁]
    exact (arg_eq_zero_of_pos (by norm_num) (by norm_num)).symm

/-- From a point `x` on the unit circle, each other point of the closed disk lies strictly in
the inward half-plane, expressed in the rotated coordinate `-conj x * (y - x)`. -/
theorem rotated_secant_re_pos {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (hne : y ≠ x) :
    0 < (-conj x * (y - x)).re := by
  have hx0 : x ≠ 0 := fun he => by simp [he] at hx
  have hconj : conj x * x = 1 := by rw [mul_comm, mul_conj', hx]; norm_num
  have hn : ‖conj x * y‖ ≤ 1 := by rw [norm_mul, norm_conj, hx, one_mul]; exact hy
  have hne' : conj x * y ≠ 1 := fun he => hne (mul_left_cancel₀ (by simpa using hx0) (he.trans hconj.symm))
  have h := re_lt_one_of_ne hn hne'
  rw [mul_sub, neg_mul, neg_mul, hconj, sub_neg_eq_add, add_re, neg_re, one_re]
  linarith

/-- For a boundary point of the unit disk the forward secant lift is principal at every later
point having strictly larger real part. In particular this covers ordered common visits to one
of the boundary semicircles. -/
theorem principal_from_boundary {γ : ℝ → ℂ} {a : ℝ × ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (h₀ : γ 0 = -1) (h₁ : γ 1 = 1)
    (hd : ∀ t ∈ Icc 0 1, ‖γ t‖ ≤ 1) (ha : ContinuousOn a orderedTriangle)
    (ha' : ∀ p ∈ orderedTriangle, ArgOf (a p) (secant γ p)) (ha₀ : a (0, 1) = 0)
    {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ioc s 1) (hsbd : ‖γ s‖ = 1)
    (hrew : (γ s).re < (γ t).re) : a (s, t) = arg (γ t - γ s) := by
  let r := -conj (γ s)
  have hr : r ≠ 0 := by
    have h : γ s ≠ 0 := fun he => by simp [he] at hsbd
    simp [r, h]
  have hT (u : ℝ) (hu : u ∈ Ioc s 1) : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1.le, hu.2⟩
  have htri (u : ℝ) (hu : u ∈ Ioc s 1) : (s, u) ∈ orderedTriangle := ⟨hs.1, hu.1, hu.2⟩
  have hne (u : ℝ) (hu : u ∈ Ioc s 1) : γ u - γ s ≠ 0 := fun he =>
    hu.1.ne ((hi (hT u hu) (Ico_subset_Icc_self hs) (sub_eq_zero.1 he)).symm)
  have hp (u : ℝ) (hu : u ∈ Ioc s 1) : 0 < (r * (γ u - γ s)).re :=
    rotated_secant_re_pos hsbd (hd u (hT u hu)) (sub_ne_zero.1 (hne u hu))
  let b : ℝ → ℝ := fun u => arg (r * (γ u - γ s)) - arg r
  have hb : ContinuousOn b (Ioc s 1) :=
    (continuousOn_arg.comp (continuousOn_const.mul ((hγ.mono hT).sub continuousOn_const))
      (fun u hu => mem_slitPlane_iff.2 (Or.inl (hp u hu)))).sub continuousOn_const
  have hb' (u : ℝ) (hu : u ∈ Ioc s 1) : ArgOf (b u) (γ u - γ s) := by
    have h := argOf_div (mul_ne_zero hr (hne u hu)) hr
    rwa [mul_div_cancel_left₀ _ hr] at h
  let d := a (s, 1) - b 1
  have hpin : Circle.exp d = 1 := by
    change Circle.exp (a (s, 1) - b 1) = 1
    rw [Circle.exp_sub, exp_eq_unit (ha' (s, 1) (htri 1 ⟨hs.2, le_rfl⟩)),
      exp_eq_unit (hb' 1 ⟨hs.2, le_rfl⟩)]
    exact div_self' _
  have he : EqOn (fun u => a (s, u)) (fun u => b u + d) (Ioc s 1) := by
    refine arg_lifts_eqOn isPreconnected_Ioc (f := fun u => γ u - γ s) (ha.comp (continuous_const.prodMk continuous_id).continuousOn htri)
      (hb.add continuousOn_const) (fun u hu => ha' (s, u) (htri u hu)) ?_
      (z₀ := 1) ⟨hs.2, le_rfl⟩ ?_
    · intro u hu
      apply argOf_of_exp_eq_unit (hne u hu)
      rw [Circle.exp_add, hpin, mul_one, exp_eq_unit (hb' u hu)]
    · dsimp [d]; ring
  have hdiff : a (s, t) - a (s, 1) = arg (r * (γ t - γ s)) - arg (r * (γ 1 - γ s)) := by
    have h : a (s, t) = b t + d := he ht
    rw [h]; unfold b d; ring
  have hA (u : ℝ) (hu : u ∈ Ioc s 1) : |arg (r * (γ u - γ s))| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (hp u hu))
  have hdiff' : |a (s, t) - a (s, 1)| < π := by
    rw [hdiff]
    have h1 := hA t ht
    have h2 := hA 1 ⟨hs.2, le_rfl⟩
    exact (abs_sub _ _).trans_lt (by linarith)
  have harg : |arg (γ t - γ s)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (by
    simpa only [sub_re] using sub_pos.2 hrew))
  have hend := principal_to_end hγ hi h₀ h₁ hd ha ha' ha₀ s hs
  have hend' : |a (s, 1)| < π / 2 := by
    rw [hend]
    refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    simp only [sub_re, one_re]
    exact sub_pos.2 (re_lt_one_of_ne (hd s (Ico_subset_Icc_self hs)) (fun e => hs.2.ne
      (hi (Ico_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ (e.trans h₁.symm))))
  apply eq_of_argOf_of_abs_sub_lt (ha' (s,t) (htri t ht)) (argOf_arg (hne t ht))
  calc |a (s, t) - arg (γ t - γ s)| ≤ |a (s, t) - a (s, 1)| + |a (s, 1) - arg (γ t - γ s)| :=
        abs_sub_le _ _ _
    _ ≤ |a (s, t) - a (s, 1)| + (|a (s, 1)| + |arg (γ t - γ s)|) := by gcongr; exact abs_sub _ _
    _ < 2 * π := by linarith

end IGBlueprint.Lib.N5_3LiftEdge
