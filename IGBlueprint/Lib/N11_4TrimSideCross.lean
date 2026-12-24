import IGBlueprint.Lib.N11_4TrimOrder

/-!
# Node 11.4: a crossing with a sign in the closed half plane

One path joins two points of the line, a second one goes from a point of the line to infinity, and they meet exactly once.  If there they
meet like the two images of a holomorphic map along a horizontal and a vertical segment, then the first path starts on the left of the foot
of the second and ends on its right.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric Complex
open IGBlueprint IGBlueprint.Lib
open scoped Real

theorem so_log_im {a b : ℝ} (ha : 0 < a) : (log ((a : ℂ) + b * I)).im = Real.arctan (b / a) := by
  have e : I * ((b : ℂ) - a * I) = (a : ℂ) + b * I := by
    linear_combination (-(a : ℂ)) * I_mul_I
  rw [← e, arg_I_mul_sub ha]

theorem so_atan_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Real.arctan (u / v) + Real.arctan (v / u) = π / 2 := by
  have := Real.arctan_inv_of_pos (div_pos hu hv)
  rw [inv_div] at this
  rw [this]; ring

/-- The sign of a real number, read on the two quarter turns of it. -/
theorem so_turns {r : ℝ} (hr : r ≠ 0) :
    (0 < r ∧ (log (-I * (r : ℂ))).im - (log (I * (r : ℂ))).im = -π) ∨
      (r < 0 ∧ (log (-I * (r : ℂ))).im - (log (I * (r : ℂ))).im = π) := by
  rcases lt_or_gt_of_ne hr with h | h
  · refine Or.inr ⟨h, ?_⟩
    have e1 : -I * (r : ℂ) = ((-r : ℝ) : ℂ) * I := by push_cast; ring
    have e2 : I * (r : ℂ) = ((-r : ℝ) : ℂ) * -I := by push_cast; ring
    rw [e1, e2, log_im, log_im, arg_real_mul _ (neg_pos.2 h), arg_real_mul _ (neg_pos.2 h), arg_I, arg_neg_I]
    ring
  · refine Or.inl ⟨h, ?_⟩
    have e1 : -I * (r : ℂ) = (r : ℂ) * -I := by ring
    have e2 : I * (r : ℂ) = (r : ℂ) * I := by ring
    rw [e1, e2, log_im, log_im, arg_real_mul _ h, arg_real_mul _ h, arg_I, arg_neg_I]
    ring

/-- **The crossing with its sign**, on the square: the difference of the two paths is `a s - b t I` up to a factor without zero. -/
theorem so_square {Γ Δ : ℝ → ℂ} {K : ℝ → ℝ → ℂ} {a b : ℝ → ℝ} {x y z R : ℝ}
    (Γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (Γ s).im) (Δim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (Δ t).im)
    (g0 : Γ 0 = x) (g1 : Γ 1 = y) (d0 : Δ 0 = z) (d1 : Δ 1 = R * I) (hR : ∀ s ∈ Icc (0 : ℝ) 1, (Γ s).im < R)
    (Kc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (K0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, K s t ≠ 0)
    (ac : ContinuousOn a (Icc 0 1)) (bc : ContinuousOn b (Icc 0 1)) (a0 : a 0 < 0) (a1 : 0 < a 1) (b0 : b 0 < 0) (b1 : 0 < b 1)
    (eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ s - Δ t = K s t * ((a s : ℂ) - b t * I)) :
    x < z ∧ z < y := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have R0 : 0 < R := by
    have := hR 0 z0
    rw [g0] at this; simpa using this
  set P : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) with hP
  have Pm : ∀ s, P s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have Pid : ∀ s ∈ Icc (0 : ℝ) 1, P s = s := fun s m => by rw [hP]; simp only [projIcc_of_mem _ m]
  have Pc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  set M : ℝ × ℝ → ℂ := fun p => (a (P p.1) : ℂ) - b (P p.2) * I with hM
  set G : ℝ × ℝ → ℂ := fun p => K (P p.1) (P p.2) with hG
  have G0 : ∀ p, G p ≠ 0 := fun p => K0 _ (Pm _) _ (Pm _)
  have Gc : Continuous G := Kc.comp_continuous (f := fun p : ℝ × ℝ => (P p.1, P p.2))
    ((Pc.comp continuous_fst).prodMk (Pc.comp continuous_snd)) fun p => ⟨Pm _, Pm _⟩
  have Mc : Continuous M := by
    have ca : Continuous fun s => a (P s) := ac.comp_continuous Pc Pm
    have cb : Continuous fun s => b (P s) := bc.comp_continuous Pc Pm
    exact (continuous_ofReal.comp (ca.comp continuous_fst)).sub ((continuous_ofReal.comp (cb.comp continuous_snd)).mul continuous_const)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p : ℝ × ℝ => (⟨_, G0 p⟩ : {z : ℂ // z ≠ 0}), Gc.subtype_mk _⟩ (0, 0) (log (G (0, 0)))
    (Subtype.ext (exp_log (G0 (0, 0))))
  have eL : ∀ p : ℝ × ℝ, exp (L p) = G p := fun p => congrArg Subtype.val (congrFun hL p)
  have eF : ∀ p : ℝ × ℝ, Γ (P p.1) - Δ (P p.2) = G p * M p := fun p => eq _ (Pm _) _ (Pm _)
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
  have side : ∀ (q : ℝ → ℝ × ℝ) (c c' : ℂ), Continuous q → (c = -I ∨ c = I) →
      (∀ s ∈ Icc (0 : ℝ) 1, (c = -I ∧ 0 ≤ (Γ (P (q s).1) - Δ (P (q s).2)).im) ∨ (c = I ∧ (Γ (P (q s).1) - Δ (P (q s).2)).im ≤ 0)) →
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < (c' * M (q s)).re) →
      L (q 1) - L (q 0) + (log (c' * M (q 1)) - log (c' * M (q 0))) =
        log (c * (Γ (P (q 1).1) - Δ (P (q 1).2))) - log (c * (Γ (P (q 0).1) - Δ (P (q 0).2))) := by
    intro q c c' hq hc h hpos
    have c'0 : c' ≠ 0 := fun k => by
      have := hpos 0 z0
      rw [k] at this; simp at this
    have c0 : c ≠ 0 := by
      rcases hc with rfl | rfl
      · exact neg_ne_zero.2 I_ne_zero
      · exact I_ne_zero
    have sl : ∀ s ∈ Icc (0 : ℝ) 1, c' * M (q s) ∈ slitPlane := fun s m => Or.inl (hpos s m)
    have F0 : ∀ s ∈ Icc (0 : ℝ) 1, Γ (P (q s).1) - Δ (P (q s).2) ≠ 0 := fun s m => by
      rw [eF]
      exact mul_ne_zero (G0 _) (right_ne_zero_of_mul (slitPlane_ne_zero (sl s m)))
    have lc : ContinuousOn (fun s => L (q s) + (log (c' * M (q s)) - log c')) (Icc 0 1) :=
      (L.continuous.comp hq).continuousOn.add
        (((continuousOn_const.mul (Mc.comp hq).continuousOn).clog sl).sub continuousOn_const)
    have Fc : ContinuousOn (fun s => G (q s) * M (q s)) (Icc 0 1) := ((Gc.comp hq).mul (Mc.comp hq)).continuousOn
    have key := log_move (L := fun s => L (q s) + (log (c' * M (q s)) - log c'))
      (G := fun s => G (q s) * M (q s)) (c := c) c0 lc Fc
      (fun s m => by
        rw [exp_add, exp_sub, eL, exp_log (slitPlane_ne_zero (sl s m)), exp_log c'0]
        field_simp)
      (fun s m => by rw [← eF]; exact slit (F0 s m) (h s m))
    rw [← eF, ← eF] at key
    linear_combination key
  have bottom := side (fun s => (s, 0)) (-I) (-I) (by fun_prop) (Or.inl rfl)
    (fun s m => Or.inl ⟨rfl, by simp only [Pid s m, Pid 0 z0, d0, sub_im, ofReal_im, sub_zero]; exact Γim s m⟩)
    (fun s _ => by
      have : (-I * M (s, 0)).re = -b 0 := by simp [hM, Pid 0 z0]
      rw [this]; linarith)
  have right := side (fun t => (1, t)) I 1 (by fun_prop) (Or.inr rfl)
    (fun t m => Or.inr ⟨rfl, by simp only [Pid t m, Pid 1 o1, g1, sub_im, ofReal_im, zero_sub]; linarith [Δim t m]⟩)
    (fun t _ => by
      have : (1 * M (1, t)).re = a 1 := by simp [hM, Pid 1 o1]
      rw [this]; exact a1)
  have top := side (fun s => (s, 1)) I I (by fun_prop) (Or.inr rfl)
    (fun s m => Or.inr ⟨rfl, by
      have e : ((R : ℂ) * I).im = R := by simp
      simp only [Pid s m, Pid 1 o1, d1, sub_im, e]; linarith [hR s m]⟩)
    (fun s _ => by
      have : (I * M (s, 1)).re = b 1 := by simp [hM, Pid 1 o1]
      rw [this]; exact b1)
  have left := side (fun t => (0, t)) I (-1) (by fun_prop) (Or.inr rfl)
    (fun t m => Or.inr ⟨rfl, by simp only [Pid t m, Pid 0 z0, g0, sub_im, ofReal_im, zero_sub]; linarith [Δim t m]⟩)
    (fun t _ => by
      have : (-1 * M (0, t)).re = -a 0 := by simp [hM, Pid 0 z0]
      rw [this]; linarith)
  have F00 : (x : ℂ) - z ≠ 0 := by
    have h := eq 0 z0 0 z0
    rw [g0, d0] at h
    rw [h]
    refine mul_ne_zero (K0 0 z0 0 z0) fun k => ?_
    have := congrArg Complex.re k
    simp at this
    exact a0.ne this
  have F10 : (y : ℂ) - z ≠ 0 := by
    have h := eq 1 o1 0 z0
    rw [g1, d0] at h
    rw [h]
    refine mul_ne_zero (K0 1 o1 0 z0) fun k => ?_
    have := congrArg Complex.re k
    simp at this
    exact a1.ne' this
  have xz : x - z ≠ 0 := fun k => F00 (by rw [← ofReal_sub, k, ofReal_zero])
  have yz : y - z ≠ 0 := fun k => F10 (by rw [← ofReal_sub, k, ofReal_zero])
  -- the values at the corners
  have m00 : M (0, 0) = (a 0 : ℂ) - b 0 * I := by simp only [hM, Pid 0 z0]
  have m10 : M (1, 0) = (a 1 : ℂ) - b 0 * I := by simp only [hM, Pid 0 z0, Pid 1 o1]
  have m01 : M (0, 1) = (a 0 : ℂ) - b 1 * I := by simp only [hM, Pid 0 z0, Pid 1 o1]
  have m11 : M (1, 1) = (a 1 : ℂ) - b 1 * I := by simp only [hM, Pid 1 o1]
  have b00 : -I * M (0, 0) = ((-b 0 : ℝ) : ℂ) + ((-a 0 : ℝ) : ℂ) * I := by
    rw [m00]; push_cast; linear_combination (b 0 : ℂ) * I_mul_I
  have b10 : -I * M (1, 0) = ((-b 0 : ℝ) : ℂ) + ((-a 1 : ℝ) : ℂ) * I := by
    rw [m10]; push_cast; linear_combination (b 0 : ℂ) * I_mul_I
  have r10 : 1 * M (1, 0) = ((a 1 : ℝ) : ℂ) + ((-b 0 : ℝ) : ℂ) * I := by
    rw [m10]; push_cast; ring
  have r11 : 1 * M (1, 1) = ((a 1 : ℝ) : ℂ) + ((-b 1 : ℝ) : ℂ) * I := by
    rw [m11]; push_cast; ring
  have t01 : I * M (0, 1) = ((b 1 : ℝ) : ℂ) + ((a 0 : ℝ) : ℂ) * I := by
    rw [m01]; linear_combination (-(b 1 : ℂ)) * I_mul_I
  have t11 : I * M (1, 1) = ((b 1 : ℝ) : ℂ) + ((a 1 : ℝ) : ℂ) * I := by
    rw [m11]; linear_combination (-(b 1 : ℂ)) * I_mul_I
  have l00 : -1 * M (0, 0) = ((-a 0 : ℝ) : ℂ) + ((b 0 : ℝ) : ℂ) * I := by
    rw [m00]; push_cast; ring
  have l01 : -1 * M (0, 1) = ((-a 0 : ℝ) : ℂ) + ((b 1 : ℝ) : ℂ) * I := by
    rw [m01]; push_cast; ring
  have na : 0 < -a 0 := by linarith
  have nb : 0 < -b 0 := by linarith
  simp only [Pid 0 z0, Pid 1 o1, g0, g1, d0, d1, b00, b10, r10, r11, t01, t11, l00, l01] at bottom right top left
  have total := congrArg Complex.im
    (show (L (1, 0) - L (0, 0)) + (L (1, 1) - L (1, 0)) - (L (1, 1) - L (0, 1)) - (L (0, 1) - L (0, 0)) = 0 by ring)
  rw [eq_sub_of_add_eq bottom, eq_sub_of_add_eq right, eq_sub_of_add_eq top, eq_sub_of_add_eq left] at total
  simp only [sub_im, add_im, zero_im, arg_I_mul_sub R0, so_log_im na, so_log_im nb, so_log_im a1, so_log_im b1] at total
  have n1 : -a 1 / -b 0 = -(a 1 / -b 0) := by rw [neg_div]
  have n2 : -b 1 / a 1 = -(b 1 / a 1) := by rw [neg_div]
  have n3 : a 0 / b 1 = -(-a 0 / b 1) := by rw [neg_div, neg_neg]
  have n4 : b 0 / -a 0 = -(-b 0 / -a 0) := by rw [neg_div (-a 0) (b 0), neg_neg]
  rw [n1, n2, n3, n4] at total
  simp only [Real.arctan_neg] at total
  have p1 := so_atan_pair a1 nb
  have p2 := so_atan_pair na nb
  have p3 := so_atan_pair b1 a1
  have p4 := so_atan_pair na b1
  have pp := Real.pi_pos
  rcases so_turns xz with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;> rcases so_turns yz with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;>
    rw [ofReal_sub] at ex ey
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨by linarith, by linarith⟩
  · exfalso; linarith

/-- The same when the second path goes to infinity instead. -/
theorem so_ray {γ δ : ℝ → ℂ} {K : ℝ → ℝ → ℂ} {a b : ℝ → ℝ} {x y z : ℝ}
    (γc : ContinuousOn γ (Icc 0 1)) (γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) (δim : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (δ t).im)
    (g0 : γ 0 = x) (g1 : γ 1 = y) (d0 : δ 0 = z) (hinf : Tendsto (fun t => ‖δ t‖) (𝓝[<] (1 : ℝ)) atTop)
    (Kc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc 0 1 ×ˢ Ico 0 1))
    (K0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, K s t ≠ 0)
    (ac : ContinuousOn a (Icc 0 1)) (bc : ContinuousOn b (Ico 0 1)) (a0 : a 0 < 0) (a1 : 0 < a 1) (b0 : b 0 < 0)
    (bpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < b t)
    (eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, γ s - δ t = K s t * ((a s : ℂ) - b t * I)) :
    x < z ∧ z < y := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn γc
  obtain ⟨T, ⟨hTn, hTb⟩, hT⟩ :=
    (((hinf.eventually_gt_atTop (max B 0)).and bpos).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have TI : T ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hT
  set e : ℂ := δ T with he
  have eH : 0 ≤ e.im := δim T TI
  set R : ℝ := ‖e‖ with hR
  have R0 : 0 < R := lt_of_le_of_lt (le_max_right B 0) hTn
  set θ : ℝ → ℝ := fun σ => arg e + σ * (π / 2 - arg e) with hθ
  set q : ℝ → ℂ := fun σ => (R : ℂ) * exp ((θ σ : ℂ) * I) with hq
  have θm : ∀ σ ∈ Icc (0 : ℝ) 1, θ σ ∈ Icc 0 π := fun σ m => by
    have h1 : 0 ≤ arg e := arg_nonneg_iff.2 eH
    have h2 : arg e ≤ π := arg_le_pi e
    have e1 : θ σ = (1 - σ) * arg e + σ * (π / 2) := by rw [hθ]; ring
    have := Real.pi_pos
    constructor <;> rw [e1]
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 m.2) h1) (mul_nonneg m.1 (by linarith))
    · nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 m.2), m.1]
  have qn : ∀ σ, ‖q σ‖ = R := fun σ => by
    rw [hq]; simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg R0.le]
  have qim : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ (q σ).im := fun σ m => by
    have : (q σ).im = R * Real.sin (θ σ) := by
      rw [hq]; simp only [im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [this]; exact mul_nonneg R0.le (Real.sin_nonneg_of_nonneg_of_le_pi (θm σ m).1 (θm σ m).2)
  have q0 : q 0 = e := by
    have : θ 0 = arg e := by simp [hθ]
    rw [hq]; simp only [this, hR]; exact norm_mul_exp_arg_mul_I e
  have q1 : q 1 = R * I := by
    have : θ 1 = π / 2 := by rw [hθ]; ring
    rw [hq]; simp only [this]; rw [show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring, exp_pi_div_two_mul_I]
  have qc : Continuous q := by rw [hq, hθ]; fun_prop
  have γlt : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < R := fun s m => lt_of_le_of_lt ((hB s m).trans (le_max_left B 0)) hTn
  set δ' : ℝ → ℂ := fun τ => if τ ≤ 1 / 2 then δ (2 * T * τ) else q (2 * τ - 1) with hδ'
  set b' : ℝ → ℝ := fun τ => if τ ≤ 1 / 2 then b (2 * T * τ) else b T with hb'
  set K' : ℝ → ℝ → ℂ := fun s τ => if τ ≤ 1 / 2 then K s (2 * T * τ) else (γ s - q (2 * τ - 1)) / ((a s : ℂ) - b T * I) with hK'
  have in0 : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), 2 * T * τ ∈ Ico (0 : ℝ) 1 := fun τ m =>
    ⟨mul_nonneg (mul_nonneg zero_le_two hT.1.le) m.1, by
      nlinarith [mul_le_mul_of_nonneg_left m.2 (mul_nonneg zero_le_two hT.1.le), hT.2]⟩
  have half : (2 * T * (1 / 2) : ℝ) = T := by ring
  have zero' : (2 * (1 / 2) - 1 : ℝ) = 0 := by norm_num
  have den : ∀ s : ℝ, (a s : ℂ) - b T * I ≠ 0 := fun s k => by
    have := congrArg Complex.im k
    simp at this
    exact hTb.ne' this
  have num : ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ, γ s - q σ ≠ 0 := fun s m σ k => by
    have := γlt s m
    rw [sub_eq_zero.1 k, qn] at this
    exact lt_irrefl _ this
  have low : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ 1 / 2 → τ ∈ Icc (0 : ℝ) (1 / 2) := fun τ m k => ⟨m.1, k⟩
  have high : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ τ ≤ 1 / 2 → 2 * τ - 1 ∈ Icc (0 : ℝ) 1 := fun τ m k =>
    ⟨by linarith [not_le.1 k], by linarith [m.2]⟩
  have split : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  -- the glued factor is continuous
  have K'c : ContinuousOn (fun p : ℝ × ℝ => K' p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have e1 : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc 0 (1 / 2) ∪ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2) 1 := by
      rw [← prod_union, ← split]
    rw [e1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · have cm : ContinuousOn (fun p : ℝ × ℝ => (p.1, 2 * T * p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc 0 (1 / 2)) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, 2 * T * p.2)).continuousOn
      refine (Kc.comp cm fun p m => ⟨m.1, in0 _ m.2⟩).congr fun p m => ?_
      simp only [hK', if_pos m.2.2, Function.comp_apply]
    · have c1 : ContinuousOn (fun p : ℝ × ℝ => γ p.1 - q (2 * p.2 - 1)) (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2) 1) :=
        (γc.comp continuousOn_fst fun p m => m.1).sub (qc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * p.2 - 1)).continuousOn
      have c2 : ContinuousOn (fun p : ℝ × ℝ => (a p.1 : ℂ) - b T * I) (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2) 1) :=
        (continuous_ofReal.comp_continuousOn (ac.comp continuousOn_fst fun p m => m.1)).sub continuousOn_const
      refine (c1.div c2 fun p _ => den _).congr fun p m => ?_
      rcases m.2.1.lt_or_eq with k | k
      · simp only [hK', if_neg (not_le.2 k), Pi.div_apply]
      · have h := eq p.1 m.1 T TI
        rw [← he, ← q0] at h
        simp only [hK', ← k, le_refl, if_true, half, zero', Pi.div_apply]
        rw [h, mul_div_cancel_right₀ _ (den _)]
  have b'c : ContinuousOn b' (Icc 0 1) := by
    rw [split]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have cm : ContinuousOn (fun τ : ℝ => 2 * T * τ) (Icc 0 (1 / 2)) := (by fun_prop : Continuous fun τ : ℝ => 2 * T * τ).continuousOn
      refine (bc.comp cm fun τ m => in0 τ m).congr fun τ m => ?_
      simp only [hb', if_pos m.2, Function.comp_apply]
    · refine (continuousOn_const (c := b T)).congr fun τ m => ?_
      rcases m.1.lt_or_eq with k | k
      · simp only [hb', if_neg (not_le.2 k)]
      · simp only [hb', ← k, le_refl, if_true, half]
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
  have one' : (2 * 1 - 1 : ℝ) = 1 := by norm_num
  have δ'0 : δ' 0 = z := by simp only [hδ', if_pos h0, mul_zero, d0]
  have δ'1 : δ' 1 = R * I := by simp only [hδ', if_neg h1, one', q1]
  refine so_square (Γ := γ) (Δ := δ') (K := K') (a := a) (b := b') (R := R) γim ?_ g0 g1 δ'0 δ'1
    (fun s m => lt_of_le_of_lt ((le_abs_self _).trans (abs_im_le_norm _)) (γlt s m)) K'c ?_ ac b'c a0 a1 ?_ ?_ ?_
  · intro τ m
    by_cases k : τ ≤ 1 / 2
    · simp only [hδ', if_pos k]; exact δim _ (in0 τ (low τ m k))
    · simp only [hδ', if_neg k]; exact qim _ (high τ m k)
  · intro s ms τ m
    by_cases k : τ ≤ 1 / 2
    · simp only [hK', if_pos k]; exact K0 s ms _ (in0 τ (low τ m k))
    · simp only [hK', if_neg k]; exact div_ne_zero (num s ms _) (den _)
  · simp only [hb', if_pos h0, mul_zero]; exact b0
  · simp only [hb', if_neg h1]; exact hTb
  · intro s ms τ m
    by_cases k : τ ≤ 1 / 2
    · simp only [hδ', hK', hb', if_pos k]; exact eq s ms _ (in0 τ (low τ m k))
    · simp only [hδ', hK', hb', if_neg k]
      rw [div_mul_cancel₀ _ (den _)]

/-- **Two paths meeting once, as the images of two crossing segments under a holomorphic map.** -/
theorem so_cross {γ δ : ℝ → ℂ} {x y z s0 t0 k1 k2 : ℝ} {G : ℂ → ℂ} {D ξ : ℂ}
    (γc : ContinuousOn γ (Icc 0 1)) (δc : ContinuousOn δ (Ico 0 1))
    (γim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im) (δim : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (δ t).im)
    (g0 : γ 0 = x) (g1 : γ 1 = y) (d0 : δ 0 = z) (hinf : Tendsto (fun t => ‖δ t‖) (𝓝[<] (1 : ℝ)) atTop)
    (s0m : s0 ∈ Ioo (0 : ℝ) 1) (t0m : t0 ∈ Ioo (0 : ℝ) 1)
    (meet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, γ s = δ t → s = s0 ∧ t = t0)
    (k1p : 0 < k1) (k2p : 0 < k2) (hG : HasStrictDerivAt G D ξ) (D0 : D ≠ 0)
    (loc : ∀ᶠ p : ℝ × ℝ in 𝓝 (s0, t0),
      γ p.1 - δ p.2 = G (ξ + ((k1 * (p.1 - s0) : ℝ) : ℂ)) - G (ξ + ((k2 * (p.2 - t0) : ℝ) : ℂ) * I)) :
    x < z ∧ z < y := by
  set a : ℝ → ℝ := fun s => k1 * (s - s0) with ha
  set b : ℝ → ℝ := fun t => k2 * (t - t0) with hb
  set M : ℝ × ℝ → ℂ := fun p => (a p.1 : ℂ) - b p.2 * I with hM
  set K : ℝ → ℝ → ℂ := fun s t => if (s, t) = (s0, t0) then D else (γ s - δ t) / M (s, t) with hK
  have M0 : ∀ p : ℝ × ℝ, M p = 0 → p = (s0, t0) := fun p k => by
    have r := congrArg Complex.re k
    have i := congrArg Complex.im k
    simp [hM, ha, hb] at r i
    refine Prod.ext ?_ ?_
    · rcases r with r | r
      · exact absurd r k1p.ne'
      · exact sub_eq_zero.1 r
    · rcases i with i | i
      · exact absurd i k2p.ne'
      · exact sub_eq_zero.1 i
  have Ms : M (s0, t0) = 0 := by simp [hM, ha, hb]
  have Mc : Continuous M := by
    rw [hM, ha, hb]; fun_prop
  have Kv : ∀ s t : ℝ, (s, t) ≠ (s0, t0) → K s t = (γ s - δ t) / M (s, t) := fun s t h => by simp only [hK, if_neg h]
  have eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, γ s - δ t = K s t * ((a s : ℂ) - b t * I) := by
    intro s ms t mt
    by_cases h : (s, t) = (s0, t0)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have h0 := loc.self_of_nhds
      have z1 : a s = 0 := by simp [ha]
      have z2 : b t = 0 := by simp [hb]
      simp only [sub_self, mul_zero, ofReal_zero, add_zero, zero_mul] at h0
      rw [h0, z1, z2]; simp
    · rw [Kv s t h]
      exact (div_mul_cancel₀ _ fun k => h (M0 _ k)).symm
  have K0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, K s t ≠ 0 := by
    intro s ms t mt
    by_cases h : (s, t) = (s0, t0)
    · simp only [hK, if_pos h]; exact D0
    · rw [Kv s t h]
      refine div_ne_zero (sub_ne_zero.2 fun k => h ?_) fun k => h (M0 _ k)
      obtain ⟨u, v⟩ := meet s ms t mt k
      rw [u, v]
  -- continuity at the meeting point
  have at0 : ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2) (s0, t0) := by
    rw [continuousAt_iff_punctured_nhds]
    have v0 : K s0 t0 = D := by simp only [hK, if_true]
    show Tendsto (fun p : ℝ × ℝ => K p.1 p.2) (𝓝[≠] (s0, t0)) (𝓝 (K s0 t0))
    rw [v0]
    set g : ℝ × ℝ → ℂ × ℂ := fun p => (ξ + ((a p.1 : ℝ) : ℂ), ξ + ((b p.2 : ℝ) : ℂ) * I) with hg
    have gc : Continuous g := by
      rw [hg, ha, hb]; fun_prop
    have g0' : g (s0, t0) = (ξ, ξ) := by simp [hg, ha, hb]
    have gt : Tendsto g (𝓝[≠] (s0, t0)) (𝓝 (ξ, ξ)) := g0' ▸ (gc.tendsto _).mono_left nhdsWithin_le_nhds
    have o := (hG.hasStrictFDerivAt.isLittleO).comp_tendsto gt
    have dg : ∀ p : ℝ × ℝ, (g p).1 - (g p).2 = M p := fun p => by simp only [hg, hM]; ring
    have o' := o.tendsto_div_nhds_zero
    have key : Tendsto (fun p : ℝ × ℝ => K p.1 p.2 - D) (𝓝[≠] (s0, t0)) (𝓝 0) := by
      refine o'.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds loc] with p hp hl
      have m0 : M p ≠ 0 := fun k => hp (M0 _ k)
      simp only [Function.comp_apply, dg, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [Kv p.1 p.2 hp, hl]
      show (G (ξ + ((a p.1 : ℝ) : ℂ)) - G (ξ + ((b p.2 : ℝ) : ℂ) * I) - M p * D) / M p =
        (G (ξ + ((a p.1 : ℝ) : ℂ)) - G (ξ + ((b p.2 : ℝ) : ℂ) * I)) / M p - D
      rw [sub_div, mul_div_cancel_left₀ _ m0]
    have := key.add_const D
    simpa using this
  have Kc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc 0 1 ×ˢ Ico 0 1) := by
    intro p mp
    by_cases h : p = (s0, t0)
    · rw [h]; exact at0.continuousWithinAt
    have ne : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1] p, q ≠ (s0, t0) :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
    have c1 : ContinuousWithinAt (fun q : ℝ × ℝ => (γ q.1 - δ q.2) / M q) (Icc 0 1 ×ˢ Ico 0 1) p :=
      (((γc.comp continuousOn_fst fun q m => m.1).sub (δc.comp continuousOn_snd fun q m => m.2)) p mp).div
        Mc.continuousWithinAt fun k => h (M0 _ k)
    refine c1.congr_of_eventuallyEq (ne.mono fun q hq => Kv q.1 q.2 hq) (Kv p.1 p.2 h)
  have t0n : t0 < 1 := t0m.2
  refine so_ray (K := K) (a := a) (b := b) γc γim δim g0 g1 d0 hinf Kc K0 (by rw [ha]; fun_prop) (by rw [hb]; fun_prop)
    (mul_neg_of_pos_of_neg k1p (by linarith [s0m.1])) (mul_pos k1p (by linarith [s0m.2]))
    (mul_neg_of_pos_of_neg k2p (by linarith [t0m.1])) ?_ eq
  filter_upwards [Ioo_mem_nhdsLT t0n] with t m
  exact mul_pos k2p (by linarith [m.1])

end IGBlueprint.Lib.N11_4
