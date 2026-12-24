import IGBlueprint.Lib.N11_4TrimLine

/-!
# Node 11.4: the order of the line under an injective map of the half plane

For the word of the alternative chord the radius of the path's chord has to go on increasing across the places where the two boundaries are not
the same (`TrimSideAt`), where `bdry_line` says nothing.  An injective continuous map of the half plane into itself keeps the order of the line
between four boundary points at which it has real limits.  It rests on the crossing of two paths in the closed half plane.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric Complex
open IGBlueprint IGBlueprint.Lib
open scoped Real

/-- A logarithm of `G` moves as the principal logarithm of a turn of `G` which stays off the negative axis. -/
theorem log_move {L G : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (hL : ContinuousOn L (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, exp (L s) = G s) (hs : ∀ s ∈ Icc (0 : ℝ) 1, c * G s ∈ slitPlane) :
    L 1 - L 0 = log (c * G 1) - log (c * G 0) := by
  set h : ℝ → ℂ := fun s => L s - log (c * G s) with hh
  have hcont : ContinuousOn h (Icc 0 1) := hL.sub ((continuousOn_const.mul hG).clog hs)
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hexp : ∀ s ∈ Icc (0 : ℝ) 1, exp (h s) = c⁻¹ := fun s m => by
    have g0 : G s ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero (hs s m))
    rw [hh]
    simp only [exp_sub, he s m, exp_log (slitPlane_ne_zero (hs s m))]
    field_simp
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, h s = h 0 + n * (2 * π * I) := fun s m =>
    exp_eq_exp_iff_exists_int.1 ((hexp s m).trans (hexp 0 z0).symm)
  have key : h 1 = h 0 := by
    obtain ⟨n, hn⟩ := hint 1 o1
    rcases eq_or_ne n 0 with h0 | h0
    · rw [hn, h0]; simp
    exfalso
    set k : ℝ → ℝ := fun s => ((h s - h 0).im) / (2 * π) with hk
    have kc : ContinuousOn k (Icc 0 1) := (continuous_im.comp_continuousOn (hcont.sub continuousOn_const)).div_const _
    have kv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, h s = h 0 + m * (2 * π * I) → k s = m := fun s _ m e => by
      have : (h s - h 0).im = m * (2 * π) := by
        rw [e, add_sub_cancel_left]; simp
      rw [hk]; simp only [this]
      field_simp
    have k0 : k 0 = 0 := by simp [hk]
    have k1 : k 1 = n := kv 1 o1 n hn
    have half : ∃ s ∈ Icc (0 : ℝ) 1, k s = 1 / 2 ∨ k s = -(1 / 2) := by
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        obtain ⟨s, m, e⟩ := intermediate_value_Icc' zero_le_one kc
          (show -(1 / 2 : ℝ) ∈ Icc (k 1) (k 0) from ⟨by rw [k1]; linarith, by rw [k0]; norm_num⟩)
        exact ⟨s, m, Or.inr e⟩
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        obtain ⟨s, m, e⟩ := intermediate_value_Icc zero_le_one kc
          (show (1 / 2 : ℝ) ∈ Icc (k 0) (k 1) from ⟨by rw [k0]; norm_num, by rw [k1]; linarith⟩)
        exact ⟨s, m, Or.inl e⟩
    obtain ⟨s, m, e⟩ := half
    obtain ⟨j, hj⟩ := hint s m
    rw [kv s m j hj] at e
    have h2 : (2 * j : ℤ) = 1 ∨ (2 * j : ℤ) = -1 := by
      rcases e with e | e
      · exact Or.inl (by exact_mod_cast (show (2 * j : ℝ) = 1 by rw [e]; norm_num))
      · exact Or.inr (by exact_mod_cast (show (2 * j : ℝ) = -1 by rw [e]; norm_num))
    omega
  have := key
  simp only [hh] at this
  linear_combination this

theorem arg_I_mul_sub {a R : ℝ} (hR : 0 < R) : (log (I * ((a : ℂ) - R * I))).im = Real.arctan (a / R) := by
  have e : I * ((a : ℂ) - R * I) = (R : ℂ) + a * I := by
    linear_combination (-(R : ℂ)) * I_mul_I
  rw [e, log_im, arg_of_re_nonneg (by simp [hR.le]), Real.arctan_eq_arcsin]
  congr 1
  have h1 : ‖(R : ℂ) + a * I‖ = R * Real.sqrt (1 + (a / R) ^ 2) := by
    rw [norm_add_mul_I]
    have : R ^ 2 + a ^ 2 = R ^ 2 * (1 + (a / R) ^ 2) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have h2 : ((R : ℂ) + a * I).im = a := by simp
  rw [h1, h2, div_div]

/-- **Two paths in the closed half plane whose ends on the line alternate meet.**  The second one goes up to `R i`, above the first. -/
theorem half_cross {γ δ : ℝ → ℂ} {x y z R : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) (δim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (δ t).im)
    (g0 : γ 0 = x) (g1 : γ 1 = y) (d0 : δ 0 = z) (d1 : δ 1 = R * I) (hR : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).im < R)
    (h1 : x < z) (h2 : z < y) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  by_contra hne
  push Not at hne
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have R0 : 0 < R := by
    have := hR 0 z0
    rw [g0] at this; simpa using this
  set P : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) with hP
  have Pm : ∀ s, P s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have Pid : ∀ s ∈ Icc (0 : ℝ) 1, P s = s := fun s m => by rw [hP]; simp only [projIcc_of_mem _ m]
  have Pc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have F0 : ∀ p : ℝ × ℝ, γ (P p.1) - δ (P p.2) ≠ 0 := fun p => sub_ne_zero.2 (hne _ (Pm _) _ (Pm _))
  have Fc : Continuous fun p : ℝ × ℝ => γ (P p.1) - δ (P p.2) :=
    (hγ.comp_continuous (Pc.comp continuous_fst) fun p => Pm _).sub (hδ.comp_continuous (Pc.comp continuous_snd) fun p => Pm _)
  -- a logarithm on the whole plane
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p : ℝ × ℝ => (⟨_, F0 p⟩ : {z : ℂ // z ≠ 0}), Fc.subtype_mk _⟩ (0, 0) (log (γ (P 0) - δ (P 0)))
    (Subtype.ext (exp_log (F0 (0, 0))))
  have eL : ∀ p : ℝ × ℝ, exp (L p) = γ (P p.1) - δ (P p.2) := fun p => congrArg Subtype.val (congrFun hL p)
  have slit : ∀ {c w : ℂ}, w ≠ 0 → (c = -I ∧ 0 ≤ w.im) ∨ (c = I ∧ w.im ≤ 0) → c * w ∈ slitPlane := by
    intro c w w0 h
    have key : 0 ≤ (c * w).re ∧ ((c * w).re = 0 → (c * w).im ≠ 0) := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have r : (-I * w).re = w.im := by simp
        have i : (-I * w).im = -w.re := by simp
        refine ⟨r ▸ h, fun k k' => w0 (Complex.ext ?_ (r ▸ k))⟩
        rw [i] at k'; simpa using k'
      · have r : (I * w).re = -w.im := by simp
        have i : (I * w).im = w.re := by simp
        refine ⟨by rw [r]; linarith, fun k k' => w0 (Complex.ext (i ▸ k') ?_)⟩
        rw [r] at k; simpa using k
    rcases key.1.lt_or_eq with k | k
    · exact Or.inl k
    · exact Or.inr (key.2 k.symm)
  -- the four sides
  have side : ∀ (q : ℝ → ℝ × ℝ) (c : ℂ), Continuous q → (c = -I ∨ c = I) →
      (∀ s ∈ Icc (0 : ℝ) 1, (c = -I ∧ 0 ≤ (γ (P (q s).1) - δ (P (q s).2)).im) ∨ (c = I ∧ (γ (P (q s).1) - δ (P (q s).2)).im ≤ 0)) →
      L (q 1) - L (q 0) = log (c * (γ (P (q 1).1) - δ (P (q 1).2))) - log (c * (γ (P (q 0).1) - δ (P (q 0).2))) := by
    intro q c hq hc h
    refine log_move (L := fun s => L (q s)) (G := fun s => γ (P (q s).1) - δ (P (q s).2)) (c := c) ?_
      (L.continuous.comp hq).continuousOn (Fc.comp hq).continuousOn (fun s _ => eL (q s)) (fun s m => slit (F0 _) (h s m))
    rcases hc with rfl | rfl
    · exact neg_ne_zero.2 I_ne_zero
    · exact I_ne_zero
  have bottom := side (fun s => (s, 0)) (-I) (by fun_prop) (Or.inl rfl) fun s m => Or.inl ⟨rfl, by
    simp only [Pid s m, Pid 0 z0, d0, sub_im, ofReal_im, sub_zero]; exact γim s m⟩
  have right := side (fun t => (1, t)) I (by fun_prop) (Or.inr rfl) fun t m => Or.inr ⟨rfl, by
    simp only [Pid t m, Pid 1 o1, g1, sub_im, ofReal_im, zero_sub]; linarith [δim t m]⟩
  have top := side (fun s => (s, 1)) I (by fun_prop) (Or.inr rfl) fun s m => Or.inr ⟨rfl, by
    have e : ((R : ℂ) * I).im = R := by simp
    simp only [Pid s m, Pid 1 o1, d1, sub_im, e]; linarith [hR s m]⟩
  have left := side (fun t => (0, t)) I (by fun_prop) (Or.inr rfl) fun t m => Or.inr ⟨rfl, by
    simp only [Pid t m, Pid 0 z0, g0, sub_im, ofReal_im, zero_sub]; linarith [δim t m]⟩
  simp only [Pid 0 z0, Pid 1 o1, g0, g1, d0, d1] at bottom right top left
  have total := congrArg Complex.im (show (L (1, 0) - L (0, 0)) + (L (1, 1) - L (1, 0)) - (L (1, 1) - L (0, 1)) - (L (0, 1) - L (0, 0)) = 0 by ring)
  rw [bottom, right, top, left] at total
  simp only [sub_im, add_im, zero_im, arg_I_mul_sub R0] at total
  -- the arguments at the corners on the line
  have yz : (0 : ℝ) < y - z := by linarith
  have xz : x - z < 0 := by linarith
  have a1 : (log (-I * ((y : ℂ) - z))).im = -(π / 2) := by
    have e : -I * ((y : ℂ) - z) = ((y - z : ℝ) : ℂ) * -I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ yz, arg_neg_I]
  have a2 : (log (-I * ((x : ℂ) - z))).im = π / 2 := by
    have e : -I * ((x : ℂ) - z) = ((z - x : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ (by linarith), arg_I]
  have a3 : (log (I * ((y : ℂ) - z))).im = π / 2 := by
    have e : I * ((y : ℂ) - z) = ((y - z : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ yz, arg_I]
  have a4 : (log (I * ((x : ℂ) - z))).im = -(π / 2) := by
    have e : I * ((x : ℂ) - z) = ((z - x : ℝ) : ℂ) * -I := by push_cast; ring
    rw [e, log_im, arg_real_mul _ (by linarith), arg_neg_I]
  rw [a1, a2, a3, a4] at total
  linarith [Real.pi_pos]

/-- The same when the second path goes to infinity instead. -/
theorem half_cross_ray {γ δ : ℝ → ℂ} {x y z : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Ico 0 1))
    (γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) (δim : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (δ t).im)
    (g0 : γ 0 = x) (g1 : γ 1 = y) (d0 : δ 0 = z) (hinf : Tendsto (fun t => ‖δ t‖) (𝓝[<] (1 : ℝ)) atTop)
    (h1 : x < z) (h2 : z < y) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, γ s = δ t := by
  by_contra hne
  push Not at hne
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  obtain ⟨T, hTn, hT⟩ := ((hinf.eventually_gt_atTop (max B 0)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  set e : ℂ := δ T with he
  have eH : 0 < e.im := δim T hT
  set R : ℝ := ‖e‖ with hR
  have R0 : 0 < R := lt_of_le_of_lt (le_max_right B 0) hTn
  set θ : ℝ → ℝ := fun σ => arg e + σ * (π / 2 - arg e) with hθ
  set q : ℝ → ℂ := fun σ => (R : ℂ) * exp ((θ σ : ℂ) * I) with hq
  have θm : ∀ σ ∈ Icc (0 : ℝ) 1, θ σ ∈ Ioo 0 π := fun σ m => by
    have a1 : 0 < arg e := by
      refine (arg_nonneg_iff.2 eH.le).lt_of_ne fun k => ?_
      exact eH.ne' (arg_eq_zero_iff.1 k.symm).2
    have a2 : arg e < π := arg_lt_pi_iff.2 (Or.inr eH.ne')
    have e1 : θ σ = (1 - σ) * arg e + σ * (π / 2) := by rw [hθ]; ring
    have := Real.pi_pos
    constructor <;> rw [e1]
    · rcases m.2.lt_or_eq with k | k
      · nlinarith [mul_pos (sub_pos.2 k) a1, mul_nonneg m.1 (show 0 ≤ π / 2 by linarith)]
      · rw [k]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left a2.le (sub_nonneg.2 m.2), m.1]
  have qn : ∀ σ, ‖q σ‖ = R := fun σ => by
    rw [hq]; simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg R0.le]
  have qim : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < (q σ).im := fun σ m => by
    have : (q σ).im = R * Real.sin (θ σ) := by
      rw [hq]; simp only [im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [this]; exact mul_pos R0 (Real.sin_pos_of_pos_of_lt_pi (θm σ m).1 (θm σ m).2)
  have q0 : q 0 = e := by
    have : θ 0 = arg e := by simp [hθ]
    rw [hq]; simp only [this, hR]; exact norm_mul_exp_arg_mul_I e
  have q1 : q 1 = R * I := by
    have : θ 1 = π / 2 := by rw [hθ]; ring
    rw [hq]; simp only [this]; rw [show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring, exp_pi_div_two_mul_I]
  have qc : Continuous q := by rw [hq, hθ]; fun_prop
  -- glued
  set δ' : ℝ → ℂ := fun τ => if τ ≤ 1 / 2 then δ (2 * T * τ) else q (2 * τ - 1) with hδ'
  have in0 : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), 2 * T * τ ∈ Ico (0 : ℝ) 1 := fun τ m =>
    ⟨mul_nonneg (mul_nonneg zero_le_two hT.1.le) m.1, by nlinarith [mul_le_mul_of_nonneg_left m.2 (mul_nonneg zero_le_two hT.1.le), hT.2]⟩
  have δc : ContinuousOn δ' (Icc 0 1) := by
    have e1 : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hδ.comp (continuousOn_const.mul continuousOn_id) fun τ m => in0 τ m).congr fun τ m => if_pos m.2
    · refine (qc.comp (by fun_prop : Continuous fun τ : ℝ => 2 * τ - 1)).continuousOn.congr fun τ m => ?_
      rcases m.1.lt_or_eq with k | k
      · exact if_neg (not_le.2 k)
      · subst k
        have a : (2 * T * (1 / 2) : ℝ) = T := by ring
        have b : (2 * (1 / 2) - 1 : ℝ) = 0 := by norm_num
        simp only [hδ', le_refl, if_true, Function.comp_apply, b, q0]; rw [a]
  have δ0 : δ' 0 = z := by
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hδ', if_pos this, mul_zero, d0]
  have δ1 : δ' 1 = R * I := by
    have a : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have b : (2 * 1 - 1 : ℝ) = 1 := by norm_num
    simp only [hδ', if_neg a, b, q1]
  have δpts : ∀ τ ∈ Icc (0 : ℝ) 1, (∃ t ∈ Ico (0 : ℝ) 1, δ' τ = δ t) ∨ (‖δ' τ‖ = R ∧ 0 < (δ' τ).im) := fun τ m => by
    by_cases k : τ ≤ 1 / 2
    · exact Or.inl ⟨_, in0 τ ⟨m.1, k⟩, if_pos k⟩
    · have m' : 2 * τ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 k], by linarith [m.2]⟩
      have : δ' τ = q (2 * τ - 1) := if_neg k
      exact Or.inr ⟨by rw [this, qn], by rw [this]; exact qim _ m'⟩
  have δim' : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (δ' τ).im := fun τ m => by
    rcases δpts τ m with ⟨t, mt, a⟩ | ⟨-, a⟩
    · rw [a]
      rcases mt.1.lt_or_eq with k | k
      · exact (δim t ⟨k, mt.2⟩).le
      · rw [← k, d0]; simp
    · exact a.le
  have γlt : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < R := fun s m => lt_of_le_of_lt ((hB s m).trans (le_max_left B 0)) hTn
  obtain ⟨s, ms, τ, mτ, hsτ⟩ := half_cross hγ δc γim δim' g0 g1 δ0 δ1
    (fun s m => lt_of_le_of_lt ((le_abs_self _).trans (abs_im_le_norm _)) (γlt s m)) h1 h2
  rcases δpts τ mτ with ⟨t, mt, a⟩ | ⟨a, -⟩
  · exact hne s ms t mt (hsτ.trans a)
  · have := γlt s ms
    rw [hsτ, a] at this; exact lt_irrefl _ this

/-- **Two paths in the closed half plane with alternating ends on the line meet.** -/
theorem half_cross_four {γ δ : ℝ → ℂ} {x y z w : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) (δim : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (δ t).im)
    (g0 : γ 0 = x) (g1 : γ 1 = y) (d0 : δ 0 = z) (d1 : δ 1 = w) (h1 : x < z) (h2 : z < y) (h3 : y < w) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  by_contra hne
  push Not at hne
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- send `w` to infinity
  set G : ℂ → ℂ := fun ζ => -(ζ - w)⁻¹ with hG
  have γne : ∀ s ∈ Icc (0 : ℝ) 1, γ s - w ≠ 0 := fun s m => sub_ne_zero.2 (d1 ▸ hne s m 1 o1)
  have δne : ∀ t ∈ Ico (0 : ℝ) 1, δ t - w ≠ 0 := fun t m => sub_ne_zero.2 fun k => by
    rcases m.1.lt_or_eq with a | a
    · have := δim t ⟨a, m.2⟩
      rw [k] at this; simp at this
    · rw [← a, d0] at k
      exact (h2.trans h3).ne (ofReal_injective k)
  have Gim : ∀ ζ : ℂ, (G ζ).im = ζ.im / normSq (ζ - w) := fun ζ => by
    simp only [hG, neg_im, inv_im, sub_im, ofReal_im, sub_zero, neg_div, neg_neg]
  have Greal : ∀ a : ℝ, G a = ((-(a - w)⁻¹ : ℝ) : ℂ) := fun a => by simp [hG]
  have Gmono : ∀ {a b : ℝ}, a < b → b < w → -(a - w)⁻¹ < -(b - w)⁻¹ := fun {a b} ab bw => by
    have a1 : (w - a)⁻¹ < (w - b)⁻¹ := inv_strictAnti₀ (sub_pos.2 bw) (by linarith)
    have e : ∀ c : ℝ, -(c - w)⁻¹ = (w - c)⁻¹ := fun c => by rw [← inv_neg, neg_sub]
    rw [e, e]; exact a1
  have Gγc : ContinuousOn (fun s => G (γ s)) (Icc 0 1) := ((hγ.sub continuousOn_const).inv₀ γne).neg
  have Gδc : ContinuousOn (fun t => G (δ t)) (Ico 0 1) := (((hδ.mono Ico_subset_Icc_self).sub continuousOn_const).inv₀ δne).neg
  have far : Tendsto (fun t => ‖G (δ t)‖) (𝓝[<] (1 : ℝ)) atTop := by
    have e : (fun t => ‖G (δ t)‖) = fun t => ‖δ t - w‖⁻¹ := funext fun t => by simp [hG]
    rw [e]
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have c1 : Tendsto δ (𝓝[<] (1 : ℝ)) (𝓝 (δ 1)) :=
        (hδ 1 o1).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
      have := (c1.sub_const (w : ℂ)).norm
      rwa [d1, sub_self, norm_zero] at this
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t m
      exact norm_pos_iff.2 (δne t (Ioo_subset_Ico_self m))
  obtain ⟨s, ms, t, mt, e⟩ := half_cross_ray (x := -(x - w)⁻¹) (y := -(y - w)⁻¹) (z := -(z - w)⁻¹) Gγc Gδc
    (fun s m => by rw [Gim]; exact div_nonneg (γim s m) (normSq_nonneg _))
    (fun t m => by rw [Gim]; exact div_pos (δim t m) (normSq_pos.2 (δne t (Ioo_subset_Ico_self m))))
    (by rw [g0, Greal]) (by rw [g1, Greal]) (by rw [d0, Greal]) far (Gmono h1 (h2.trans h3)) (Gmono h2 h3)
  have e' : γ s - w = δ t - w := inv_injective (neg_injective e)
  exact hne s ms t (Ico_subset_Icc_self mt) (sub_left_inj.1 e')

/-- The half circle from `a` to `b`. -/
def halfArc (a b s : ℝ) : ℂ := ((a + b) / 2 : ℝ) - ((b - a) / 2 : ℝ) * exp (-(π * s : ℝ) * I)

theorem halfArc_norm {a b : ℝ} (h : a ≤ b) (s : ℝ) : ‖halfArc a b s - ((a + b) / 2 : ℝ)‖ = (b - a) / 2 := by
  have h1 : (0 : ℝ) ≤ (b - a) / 2 := by linarith
  have h2 : ‖exp (-(π * s : ℝ) * I)‖ = 1 := by
    rw [← ofReal_neg]; exact norm_exp_ofReal_mul_I _
  rw [halfArc, sub_sub_cancel_left, norm_neg, norm_mul, h2, mul_one, norm_real, Real.norm_of_nonneg h1]

theorem halfArc_im (a b s : ℝ) : (halfArc a b s).im = (b - a) / 2 * Real.sin (π * s) := by
  rw [halfArc, ← ofReal_neg, sub_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
  ring

theorem halfArc_zero (a b : ℝ) : halfArc a b 0 = a := by
  simp only [halfArc, mul_zero, ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one]
  push_cast; ring

theorem halfArc_one (a b : ℝ) : halfArc a b 1 = b := by
  have : exp (-(π * 1 : ℝ) * I) = -1 := by
    rw [mul_one, neg_mul, exp_neg, exp_pi_mul_I]; norm_num
  rw [halfArc, this]
  push_cast; ring

/-- The image of the half circle, with the limits at its ends. -/
theorem arc_image {F : ℂ → ℂ} (hc : ContinuousOn F H) (hm : MapsTo F H H) {a b ya yb : ℝ} (ab : a < b)
    (ha : Tendsto F (𝓝[H] (a : ℂ)) (𝓝 (ya : ℂ))) (hb : Tendsto F (𝓝[H] (b : ℂ)) (𝓝 (yb : ℂ))) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = ya ∧ γ 1 = yb ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, halfArc a b s ∈ H ∧ γ s = F (halfArc a b s) := by
  have wc : Continuous (halfArc a b) := by
    unfold halfArc; fun_prop
  have wH : ∀ s ∈ Ioo (0 : ℝ) 1, halfArc a b s ∈ H := fun s m => by
    show 0 < (halfArc a b s).im
    rw [halfArc_im]
    exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos m.1) (by nlinarith [Real.pi_pos, m.2]))
  set γ : ℝ → ℂ := fun s => if s = 0 then (ya : ℂ) else if s = 1 then (yb : ℂ) else F (halfArc a b s) with hγ
  have γ0 : γ 0 = ya := by simp [hγ]
  have γ1 : γ 1 = yb := by simp [hγ]
  have γin : ∀ s ∈ Ioo (0 : ℝ) 1, γ s = F (halfArc a b s) := fun s m => by simp [hγ, m.1.ne', m.2.ne]
  have cases01 : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun s m => by
    rcases m.1.lt_or_eq with p | p
    · rcases m.2.lt_or_eq with q | q
      exacts [Or.inr (Or.inr ⟨p, q⟩), Or.inr (Or.inl q)]
    exact Or.inl p.symm
  refine ⟨γ, ?_, γ0, γ1, fun s m => ?_, fun s m => ⟨wH s m, γin s m⟩⟩
  · have ends : ∀ (e t y : ℝ), halfArc a b e = t → γ e = y → Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ)) →
        (∀ᶠ s in 𝓝[Icc (0 : ℝ) 1 \ {e}] e, s ∈ Ioo (0 : ℝ) 1) → ContinuousWithinAt γ (Icc 0 1) e := by
      intro e t y we ge hF hin
      rw [← continuousWithinAt_sdiff_self]
      show Tendsto γ (𝓝[Icc (0 : ℝ) 1 \ {e}] e) (𝓝 (γ e))
      rw [ge]
      have : Tendsto (halfArc a b) (𝓝[Icc (0 : ℝ) 1 \ {e}] e) (𝓝[H] (t : ℂ)) := tendsto_nhdsWithin_iff.2
        ⟨we ▸ wc.continuousWithinAt, hin.mono fun s m => wH s m⟩
      exact (hF.comp this).congr' (hin.mono fun s m => (γin s m).symm)
    intro s m
    rcases cases01 s m with rfl | rfl | m'
    · refine ends 0 a ya (halfArc_zero a b) γ0 ha ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with s p q
      exact ⟨p.1.1.lt_of_ne fun k => p.2 k.symm, q⟩
    · refine ends 1 b yb (halfArc_one a b) γ1 hb ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with s p q
      exact ⟨q, p.1.2.lt_of_ne fun k => p.2 k⟩
    · have : ContinuousAt (fun s => F (halfArc a b s)) s := (hc.continuousAt (N1_1.isOpen_H.mem_nhds (wH s m'))).comp wc.continuousAt
      exact (this.congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds m') fun u hu => (γin u hu).symm)).continuousWithinAt
  · rcases cases01 s m with rfl | rfl | m'
    · rw [γ0]; simp
    · rw [γ1]; simp
    · rw [γin s m']
      exact le_of_lt (hm (wH s m'))

/-- **The order of the line is kept**: `a` and `b` are two reference points on the left. -/
theorem line_order {F : ℂ → ℂ} (hc : ContinuousOn F H) (hi : InjOn F H) (hm : MapsTo F H H)
    {a b t1 t2 ya yb y1 y2 : ℝ} (hab : a < b) (hb1 : b < t1) (t12 : t1 < t2)
    (ha : Tendsto F (𝓝[H] (a : ℂ)) (𝓝 (ya : ℂ))) (hb : Tendsto F (𝓝[H] (b : ℂ)) (𝓝 (yb : ℂ)))
    (h1 : Tendsto F (𝓝[H] (t1 : ℂ)) (𝓝 (y1 : ℂ))) (h2 : Tendsto F (𝓝[H] (t2 : ℂ)) (𝓝 (y2 : ℂ)))
    (yab : ya < yb) (yb2 : yb < y2) : y1 ≤ y2 ∨ y1 ≤ yb := by
  by_contra hlt
  rw [not_or, not_le, not_le] at hlt
  obtain ⟨γ, γc, γ0, γ1, γim, γin⟩ := arc_image hc hm (hab.trans (hb1.trans t12)) ha h2
  obtain ⟨δ, δc, δ0, δ1, -, δin⟩ := arc_image hc hm hb1 hb h1
  obtain ⟨s, ms, t, mt, e⟩ := half_cross_four γc δc γim (fun t m => by rw [(δin t m).2]; exact hm (δin t m).1) γ0 γ1 δ0 δ1 yab yb2 hlt.1
  have real_ne : ∀ {r : ℝ} {z : ℂ}, z ∈ H → z ≠ (r : ℂ) := fun {r z} h k => by
    have : 0 < z.im := h
    rw [k] at this; simp at this
  have cases01 : ∀ s ∈ Icc (0 : ℝ) 1, (s = 0 ∨ s = 1) ∨ s ∈ Ioo (0 : ℝ) 1 := fun s m => by
    rcases m.1.lt_or_eq with p | p
    · rcases m.2.lt_or_eq with q | q
      exacts [Or.inr ⟨p, q⟩, Or.inl (Or.inr q)]
    exact Or.inl (Or.inl p.symm)
  rcases cases01 s ms with me | ms' <;> rcases cases01 t mt with te | mt'
  · have nb : yb ≠ y1 := (yb2.trans hlt.1).ne
    rcases me with rfl | rfl <;> rcases te with rfl | rfl
    · rw [γ0, δ0] at e; exact yab.ne (ofReal_injective e)
    · rw [γ0, δ1] at e; exact (yab.trans (yb2.trans hlt.1)).ne (ofReal_injective e)
    · rw [γ1, δ0] at e; exact yb2.ne' (ofReal_injective e)
    · rw [γ1, δ1] at e; exact hlt.1.ne (ofReal_injective e)
  · rw [(δin t mt').2] at e
    rcases me with rfl | rfl
    · rw [γ0] at e; exact real_ne (hm (δin t mt').1) e.symm
    · rw [γ1] at e; exact real_ne (hm (δin t mt').1) e.symm
  · rw [(γin s ms').2] at e
    rcases te with rfl | rfl
    · rw [δ0] at e; exact real_ne (hm (γin s ms').1) e
    · rw [δ1] at e; exact real_ne (hm (γin s ms').1) e
  · rw [(γin s ms').2, (δin t mt').2] at e
    have same := hi (γin s ms').1 (δin t mt').1 e
    -- the inner half circle is strictly inside the outer one
    have n1 := halfArc_norm (hab.trans (hb1.trans t12)).le s
    have n2 := halfArc_norm hb1.le t
    rw [same] at n1
    have tri := norm_add_le (halfArc b t1 t - ((b + t1) / 2 : ℝ)) (((b + t1) / 2 - (a + t2) / 2 : ℝ) : ℂ)
    have e2 : halfArc b t1 t - ((b + t1) / 2 : ℝ) + (((b + t1) / 2 - (a + t2) / 2 : ℝ) : ℂ) =
        halfArc b t1 t - ((a + t2) / 2 : ℝ) := by push_cast; ring
    rw [e2, n1, n2, norm_real, Real.norm_eq_abs] at tri
    have : |(b + t1) / 2 - (a + t2) / 2| < (t2 - a) / 2 - (t1 - b) / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

end IGBlueprint.Lib.N11_4
