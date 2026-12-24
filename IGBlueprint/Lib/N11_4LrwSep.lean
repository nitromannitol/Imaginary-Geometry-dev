import IGBlueprint.Lib.N11_4LrwSlt

/-!
# Node 11.4, the short curve at a label: the two walls are apart

`sep`: a curve of the closed half plane across the ring `r ≤ |z| ≤ R` meets every curve of the slit ring from below the right wall to below the left wall.
Proof: the square root `lift` maps the slit plane to the upper half plane, and there it is `N10_8Fin.cross_far`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib

/-- The square root from the plane without the lower half of the imaginary axis to the upper half plane. -/
def lift (z : ℂ) : ℂ := Complex.I * Complex.exp (Complex.log (z * -Complex.I) / 2)

theorem lift_sq {z : ℂ} (hz : z ≠ 0) : -Complex.I * (lift z) ^ 2 = z := by
  have h1 : Complex.exp (Complex.log (z * -Complex.I) / 2) ^ 2 = z * -Complex.I := by
    rw [← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (Complex.log (z * -Complex.I) / 2) = Complex.log (z * -Complex.I) := by push_cast; ring
    rw [this, Complex.exp_log (mul_ne_zero hz (neg_ne_zero.2 Complex.I_ne_zero))]
  rw [lift, mul_pow, h1]
  linear_combination (z * Complex.I ^ 2 - z) * Complex.I_sq

theorem lift_norm {z : ℂ} (hz : z ≠ 0) : ‖lift z‖ ^ 2 = ‖z‖ := by
  have := congrArg norm (lift_sq hz)
  rwa [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow] at this

theorem lift_im {z : ℂ} (hz : 0 < z.im ∨ z.re ≠ 0) : 0 < (lift z).im := by
  have h := Complex.mem_slitPlane_iff_arg.1 (slit_iff.2 hz)
  have h1 := Complex.neg_pi_lt_arg (z * -Complex.I)
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi (z * -Complex.I)) h.1
  have e : (Complex.log (z * -Complex.I) / 2).im = (z * -Complex.I).arg / 2 := by
    rw [← Complex.log_im, show Complex.log (z * -Complex.I) / 2 = Complex.log (z * -Complex.I) / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  rw [lift, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul, Complex.exp_re, e]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem lift_cont {X : Type} [TopologicalSpace X] {f : X → ℂ} {S : Set X} (hf : ContinuousOn f S) (h : ∀ x ∈ S, 0 < (f x).im ∨ (f x).re ≠ 0) :
    ContinuousOn (fun x => lift (f x)) S := by
  have h1 : ContinuousOn (fun x => Complex.log (f x * -Complex.I)) S :=
    (hf.mul continuousOn_const).clog fun x hx => slit_iff.2 (h x hx)
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (h1.div_const 2))

/-- The arc from the root of a point below a wall to the real line. -/
theorem wall_arc (s : Side) {z : ℂ} (h1 : z.im < 0) (h2 : 0 < s.sign * z.re) :
    ∃ A : Set ℂ, IsCompact A ∧ IsPreconnected A ∧ lift z ∈ A ∧ ((s.sign * ‖lift z‖ : ℝ) : ℂ) ∈ A ∧
      ∀ w ∈ A, 0 ≤ w.im ∧ ‖w‖ = ‖lift z‖ ∧ (-Complex.I * w ^ 2).im < 0 := by
  have z0 : z ≠ 0 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have up : 0 < (lift z).im := lift_im (Or.inr fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2)
  set v := lift z with hv
  set ρ := ‖v‖ with hρ
  have ρ0 : 0 < ρ := norm_pos_iff.2 fun h => by rw [h] at up; exact lt_irrefl _ up
  set α := v.arg with hα
  have pol : (ρ : ℂ) * Complex.exp (α * Complex.I) = v := Complex.norm_mul_exp_arg_mul_I v
  have sq : ∀ β : ℝ, -Complex.I * ((ρ : ℂ) * Complex.exp (β * Complex.I)) ^ 2 = ⟨ρ ^ 2 * Real.sin (2 * β), -(ρ ^ 2 * Real.cos (2 * β))⟩ := by
    intro β
    have e1 : Complex.exp (β * Complex.I) ^ 2 = Complex.exp ((2 * β : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im] <;> ring
  have hz := lift_sq z0
  rw [← hv, ← pol, sq α] at hz
  have c0 : 0 < Real.cos (2 * α) := by
    have := congrArg Complex.im hz
    change -(ρ ^ 2 * Real.cos (2 * α)) = z.im at this
    exact pos_of_mul_pos_right (by linarith : 0 < ρ ^ 2 * Real.cos (2 * α)) (sq_nonneg ρ)
  have s0 : 0 < s.sign * Real.sin (2 * α) := by
    have := congrArg Complex.re hz
    change ρ ^ 2 * Real.sin (2 * α) = z.re at this
    rw [← this] at h2
    exact pos_of_mul_pos_right (by linarith : 0 < ρ ^ 2 * (s.sign * Real.sin (2 * α))) (sq_nonneg ρ)
  have α1 : 0 < α := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 up.le) fun h => ?_
    exact up.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have α2 : α ≤ Real.pi := Complex.arg_le_pi v
  obtain ⟨S, cS, kS, aS, bS, hS⟩ : ∃ S : Set ℝ, IsCompact S ∧ IsPreconnected S ∧ α ∈ S ∧
      (∃ β ∈ S, Real.cos β = s.sign ∧ Real.sin β = 0) ∧ ∀ β ∈ S, 0 ≤ Real.sin β ∧ 0 < Real.cos (2 * β) := by
    cases s
    · have h3 : Real.pi / 2 < α := by
        by_contra hn
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * α) (by linarith) (by linarith)
        simp only [Side.sign] at s0; linarith
      refine ⟨Icc α Real.pi, isCompact_Icc, isPreconnected_Icc, ⟨le_rfl, α2⟩, ⟨Real.pi, ⟨α2, le_rfl⟩, by simp [Side.sign], Real.sin_pi⟩, fun β hβ => ?_⟩
      refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hβ.1]) hβ.2, c0.trans_le ?_⟩
      rw [← Real.cos_two_pi_sub (2 * α), ← Real.cos_two_pi_sub (2 * β)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hβ.2]) (by linarith) (by linarith [hβ.1])
    · have h3 : α < Real.pi / 2 := by
        by_contra hn
        have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * α - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at h4
        simp only [Side.sign] at s0; linarith
      refine ⟨Icc 0 α, isCompact_Icc, isPreconnected_Icc, ⟨α1.le, le_rfl⟩, ⟨0, ⟨le_rfl, α1.le⟩, by simp [Side.sign], Real.sin_zero⟩, fun β hβ => ?_⟩
      refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [hβ.2]), c0.trans_le ?_⟩
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hβ.1]) (by linarith) (by linarith [hβ.2])
  have cf : Continuous fun β : ℝ => (ρ : ℂ) * Complex.exp (β * Complex.I) := by fun_prop
  refine ⟨_, cS.image cf, kS.image _ cf.continuousOn, ⟨α, aS, pol⟩, ?_, ?_⟩
  · obtain ⟨β, hβ, e1, e2⟩ := bS
    refine ⟨β, hβ, ?_⟩
    change (ρ : ℂ) * Complex.exp (β * Complex.I) = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, e1, e2]
    push_cast; ring
  · rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨h3, h4⟩ := hS β hβ
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ ((ρ : ℂ) * Complex.exp (β * Complex.I)).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg ρ0.le h3
    · change ‖(ρ : ℂ) * Complex.exp (β * Complex.I)‖ = ρ
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ρ0.le]
    · change (-Complex.I * ((ρ : ℂ) * Complex.exp (β * Complex.I)) ^ 2).im < 0
      rw [sq β]
      change -(ρ ^ 2 * Real.cos (2 * β)) < 0
      have := mul_pos (pow_pos ρ0 2) h4
      linarith

/-- **A curve of the closed half plane across the ring separates the two sides below the walls.** -/
theorem sep {r R : ℝ} (hr : 0 < r) {m : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (cm : ContinuousOn m (Icc a b)) (hm : ∀ t ∈ Icc a b, 0 ≤ (m t).im ∧ r ≤ ‖m t‖)
    (ma : ‖m a‖ ≤ r) (mb : R ≤ ‖m b‖) {g : ℝ → ℂ} (cg : ContinuousOn g (Icc 0 1)) (hg : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ dom r R)
    (g0 : g 0 ∈ lowq .right r R) (g1 : g 1 ∈ lowq .left r R) : ∃ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc a b, g u = m t := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Ia : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have Ib : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have n0 : ∀ {z : ℂ}, r ≤ ‖z‖ → z ≠ 0 := fun h => norm_pos_iff.1 (hr.trans_le h)
  have slt : ∀ t ∈ Icc a b, 0 < (m t).im ∨ (m t).re ≠ 0 := fun t ht => by
    by_contra hn
    push Not at hn
    exact n0 (hm t ht).2 (Complex.ext hn.2 (le_antisymm hn.1 (hm t ht).1))
  -- the obstacle
  obtain ⟨AR, cAR, kAR, aAR, bAR, hAR⟩ := wall_arc .right g0.2.2.1 g0.2.2.2
  obtain ⟨AL, cAL, kAL, aAL, bAL, hAL⟩ := wall_arc .left g1.2.2.1 g1.2.2.2
  have cG := lift_cont cg fun u hu => (hg u hu).2.2
  set G : Set ℂ := (fun u => lift (g u)) '' Icc 0 1 with hG
  set J : Set ℂ := (G ∪ AR) ∪ AL with hJ
  have pos : ∀ {z : ℂ}, z ∈ dom r R → 0 < ‖lift z‖ := fun {z} hz => by
    have := lift_im hz.2.2
    exact norm_pos_iff.2 fun h => by rw [h] at this; exact lt_irrefl _ this
  have cJ : IsCompact J := ((isCompact_Icc.image_of_continuousOn cG).union cAR).union cAL
  have kJ : IsPreconnected J :=
    ((isPreconnected_Icc.image _ cG).union _ (mem_image_of_mem _ I0) aAR kAR).union _ (Or.inl (mem_image_of_mem _ I1)) aAL kAL
  have iJ : ∀ w ∈ J, 0 ≤ w.im := by
    rintro w ((⟨u, hu, rfl⟩ | hw) | hw)
    exacts [(lift_im (hg u hu).2.2).le, (hAR w hw).1, (hAL w hw).1]
  -- what the points of `J` are
  have jJ : ∀ w ∈ J, r < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 < R ∧ ((∃ u ∈ Icc (0 : ℝ) 1, g u = -Complex.I * w ^ 2) ∨ (-Complex.I * w ^ 2).im < 0) := by
    rintro w ((⟨u, hu, rfl⟩ | hw) | hw)
    · have h0 := n0 (hg u hu).1.le
      refine ⟨?_, ?_, Or.inl ⟨u, hu, (lift_sq h0).symm⟩⟩ <;> simp only [lift_norm h0]
      exacts [(hg u hu).1, (hg u hu).2.1]
    · obtain ⟨-, h2, h3⟩ := hAR w hw
      rw [h2, lift_norm (n0 g0.1.le)]
      exact ⟨g0.1, g0.2.1, Or.inr h3⟩
    · obtain ⟨-, h2, h3⟩ := hAL w hw
      rw [h2, lift_norm (n0 g1.1.le)]
      exact ⟨g1.1, g1.2.1, Or.inr h3⟩
  -- the connected set across
  set B : Set ℂ := closedBall 0 (Real.sqrt r) ∩ {w | 0 ≤ w.im} with hB
  set M : Set ℂ := (fun t => lift (m t)) '' Icc a b with hM
  set v := lift (m b) with hv
  set T : Set ℂ := (fun x : ℝ => (x : ℂ) * v) '' Ici 1 with hT
  have cM := lift_cont cm slt
  have kB : IsPreconnected B := ((convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)).isPreconnected
  have aB : lift (m a) ∈ B := by
    refine ⟨mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), (lift_im (slt a Ia)).le⟩
    rw [lift_norm (n0 (hm a Ia).2)]; exact ma
  have kT : IsPreconnected T := isPreconnected_Ici.image _ (by fun_prop : Continuous fun x : ℝ => (x : ℂ) * v).continuousOn
  have bT : v ∈ T := ⟨1, le_refl (1 : ℝ), by simp⟩
  have aM : lift (m a) ∈ M := ⟨a, Ia, rfl⟩
  have bM : v ∈ M := ⟨b, Ib, rfl⟩
  have x1 : ∀ y : ℝ, 1 ≤ y → (y : ℂ) * v ∈ T := fun y hy => ⟨y, hy, rfl⟩
  have kK : IsPreconnected ((B ∪ M) ∪ T) :=
    (kB.union _ aB aM (isPreconnected_Icc.image (fun t => lift (m t)) cM)).union v (Or.inr bM) bT kT
  have vim : 0 < v.im := lift_im (slt b Ib)
  have vn : 0 < ‖v‖ := norm_pos_iff.2 fun h => by rw [h] at vim; exact lt_irrefl _ vim
  have iK : ∀ w ∈ (B ∪ M) ∪ T, 0 ≤ w.im := by
    rintro w ((hw | ⟨t, ht, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact hw.2
    · exact (lift_im (slt t ht)).le
    · have hx' : (1 : ℝ) ≤ x := hx
      change 0 ≤ ((x : ℂ) * v).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (by linarith) vim.le
  obtain ⟨X, hX⟩ := cJ.isBounded.exists_norm_le
  set x : ℝ := max 1 ((X + 1) / ‖v‖) with hx
  have far : ∀ w ∈ J, ‖w‖ < ‖(x : ℂ) * v‖ := fun w hw => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    have h1 : (X + 1) / ‖v‖ * ‖v‖ ≤ x * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) vn.le
    rw [div_mul_cancel₀ _ vn.ne'] at h1
    linarith [hX w hw]
  obtain ⟨w, hwK, hwJ⟩ := N10_8Fin.cross_far cJ kJ iJ (xL := Side.left.sign * ‖lift (g 1)‖) (xR := Side.right.sign * ‖lift (g 0)‖)
    (by have := pos (lowq_dom _ _ _ g1); simp only [Side.sign]; linarith) (by have := pos (lowq_dom _ _ _ g0); simp only [Side.sign]; linarith)
    (Or.inr bAL) (Or.inl (Or.inr bAR)) kK iK (Or.inl (Or.inl ⟨mem_closedBall_self (Real.sqrt_nonneg _), le_refl (0 : ℝ)⟩))
    (b := (x : ℂ) * v) (Or.inr (x1 x (le_max_left _ _))) far
  obtain ⟨j1, j2, j3⟩ := jJ w hwJ
  rcases hwK with (hw | ⟨t, ht, rfl⟩) | ⟨y, hy, rfl⟩
  · have h1 := mem_closedBall_zero_iff.1 hw.1
    have h2 : ‖w‖ ^ 2 ≤ Real.sqrt r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Real.sq_sqrt hr.le] at h2
    exact absurd j1 (not_lt.2 h2)
  · have h1 := lift_sq (n0 (hm t ht).2)
    simp only [h1] at j3
    rcases j3 with ⟨u, hu, e⟩ | h2
    · exact ⟨u, hu, t, ht, e⟩
    · exact absurd h2 (not_lt.2 (hm t ht).1)
  · have hy' : (1 : ℝ) ≤ y := hy
    have h1 : ‖v‖ ^ 2 = ‖m b‖ := lift_norm (n0 (hm b Ib).2)
    have h2 : ‖v‖ ≤ ‖(y : ℂ) * v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact le_mul_of_one_le_left (norm_nonneg _) hy'
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    exact absurd j2 (not_lt.2 (by linarith))

end IGBlueprint.Lib.N11_4Lrw
