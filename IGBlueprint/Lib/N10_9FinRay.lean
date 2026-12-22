import IGBlueprint.Lib.N10_9FinTy

/-!
# Node 10.9: the flat shield

A simple chord with the trace of the wall ray near an end has there no near loops and no returns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono low_exch high_exch)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Distances along a ray -/

theorem sdist_ray (σ : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    sdist (realPt (σ.sign * a)) (realPt (σ.sign * b)) = 2 * Real.arctan b - 2 * Real.arctan a := by
  rw [← N1_2.sdist_axis_pt ha hab, CurveBorel.sdist_eq, CurveBorel.sdist_eq]
  congr 2
  have hs : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
  have n1 : ∀ x : ℝ, ‖((σ.sign * x : ℝ) : ℂ)‖ = ‖(x : ℂ) * Complex.I‖ := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have n2 : ‖((σ.sign * a : ℝ) : ℂ) - ((σ.sign * b : ℝ) : ℂ)‖ = ‖(a : ℂ) * Complex.I - (b : ℂ) * Complex.I‖ := by
    rw [← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← mul_sub, n1]
  show ‖((σ.sign * a : ℝ) : ℂ) - ((σ.sign * b : ℝ) : ℂ)‖ /
      (√(1 + ‖((σ.sign * a : ℝ) : ℂ)‖ ^ 2) * √(1 + ‖((σ.sign * b : ℝ) : ℂ)‖ ^ 2)) =
    ‖(a : ℂ) * Complex.I - (b : ℂ) * Complex.I‖ /
      (√(1 + ‖(a : ℂ) * Complex.I‖ ^ 2) * √(1 + ‖(b : ℂ) * Complex.I‖ ^ 2))
  rw [n1, n1, n2]

theorem dist_ray (σ : Side) {a b a' b' : ℝ} (ha' : 0 ≤ a') (h1 : a' ≤ a) (h2 : a ≤ b) (h3 : b ≤ b') :
    dist (realPt (σ.sign * a)) (realPt (σ.sign * b)) ≤ dist (realPt (σ.sign * a')) (realPt (σ.sign * b')) := by
  have key : ∀ x y : Sph, dist x y = 2 * Real.sin (sdist x y / 2) := fun x y => by
    rw [CurveBorel.sph_dist, CurveBorel.sdist_eq, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [CurveBorel.sarg_nonneg x y]) (CurveBorel.sarg_le_one x y)]
  rw [key, key, sdist_ray σ (ha'.trans h1) h2, sdist_ray σ ha' (h1.trans (h2.trans h3))]
  have m := Real.arctan_strictMono.monotone
  have hb := Real.arctan_lt_pi_div_two b'
  have h0 := Real.arctan_nonneg.2 ha'
  have m1 := m h1
  have m2 := m h2
  have m3 := m h3
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := (2 * Real.arctan b - 2 * Real.arctan a) / 2)
    (y := (2 * Real.arctan b' - 2 * Real.arctan a') / 2) (by linarith) (by linarith) (by linarith)
  linarith

theorem dl_real (h x : ℝ) : dl h (realPt x) = realPt (Real.exp (-h) * x) := by
  show pt (((Real.exp (-h) : ℝ) : ℂ) * (x : ℂ)) = pt ((Real.exp (-h) * x : ℝ) : ℂ)
  push_cast; rfl

/-! ### The patterns of the ray -/

theorem ray_occ {σ : Side} {O : Set Tr} (hO : ∀ x ∈ O, x.2.2 ≠ pole) (h : Occ (alongRay σ).rep O) :
    ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
      (realPt (σ.sign * a), realPt (σ.sign * b), realPt (σ.sign * c)) ∈ O := by
  rw [N14_1.alongRay_eq, occ_raw] at h
  obtain ⟨s, u, t, h1, h2, h3⟩ := h
  have e : ∀ x : I, (N1_1.rawOf (N14_1.continuousOn_rayFun σ)) x = N14_1.rayFun σ x := fun x => rfl
  rw [e, e, e] at h3
  have ht : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun h4 => hO _ h3 ?_
    show N14_1.rayFun σ t = pole
    rw [h4]; simp [N14_1.rayFun]
  have hu : (u : ℝ) < 1 := lt_of_le_of_lt h2 ht
  have hs : (s : ℝ) < 1 := lt_of_le_of_lt h1 hu
  rw [N14_1.rayFun_lt σ hs, N14_1.rayFun_lt σ hu, N14_1.rayFun_lt σ ht, mul_div_assoc, mul_div_assoc,
    mul_div_assoc] at h3
  refine ⟨_, _, _, div_nonneg s.2.1 (by linarith), ?_, ?_, h3⟩
  · exact div_le_div₀ u.2.1 h1 (by linarith) (by linarith [show (s : ℝ) ≤ u from h1])
  · exact div_le_div₀ t.2.1 h2 (by linarith) (by linarith [show (u : ℝ) ≤ t from h2])

theorem abs_sm (σ : Side) (a : ℝ) : |σ.sign * a| = |a| := by cases σ <;> simp [Side.sign]

theorem ray_no_rt (σ : Side) (ℓ : ℝ) {g : ℝ} (hg : 0 ≤ g) : ¬ Occ (alongRay σ).rep (Rt ℓ g) := by
  intro h
  obtain ⟨a, b, c, h0, h1, h2, h3, h4⟩ := ray_occ (fun x hx hp => by
    rcases hx.2 with h1 | h1
    · rw [hp] at h1; exact OnePoint.coe_ne_infty _ h1.symm
    · exact h1.1 hp) h
  have hac := h1.trans h2
  have n0 : ∀ x : ℝ, realPt (σ.sign * x) = pt 0 → x = 0 := fun x hx => by
    have h5 : σ.sign * x = 0 := Complex.ofReal_injective (OnePoint.coe_injective hx)
    exact (mul_eq_zero.1 h5).resolve_left (N7_3Fin.sign_ne σ)
  have ha : a ≠ 0 := by
    rintro rfl
    rcases h3 with h5 | h5
    · exact OnePoint.coe_ne_infty _ h5
    · exact h5.1 (by rw [mul_zero]; exact N7_3Fin.realPt_zero)
  have ha' : 0 < a := lt_of_le_of_ne h0 (Ne.symm ha)
  have l1 : ℓ + g < level (realPt (σ.sign * a)) := by
    rcases h3 with h5 | h5
    · exact absurd h5 (OnePoint.coe_ne_infty _)
    · exact h5.2
  have l2 : level (realPt (σ.sign * c)) < ℓ - g := by
    rcases h4 with h5 | h5
    · exact absurd (n0 c h5) (by linarith)
    · exact h5.2
  have el : ∀ x : ℝ, 0 < x → level (realPt (σ.sign * x)) = Real.log x := fun x hx => by
    show Real.log ‖((σ.sign * x : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sm, abs_of_pos hx]
  rw [el a ha'] at l1
  rw [el c (by linarith)] at l2
  have := Real.log_le_log ha' hac
  linarith

theorem ray_no_lp (σ : Side) (A A' h : ℝ) {ρ : ℕ → ℝ} (hρ : ∀ n : ℕ, ρ n ≤ 1 / ((n : ℝ) + 1)) :
    ¬ Occ (alongRay σ).rep (sh h (LpP A A' ρ)) := by
  intro ho
  obtain ⟨a, b, c, h0, h1, h2, h3⟩ := ray_occ (fun x hx => (not_ends hx.2.1).2) ho
  obtain ⟨-, -, -, n, h4, h5⟩ := h3
  have hr := hρ n
  have he := (Real.exp_pos (-h)).le
  simp only [dl_real, mul_left_comm (Real.exp (-h)) σ.sign] at h4 h5
  have m0 : 0 ≤ Real.exp (-h) * a := mul_nonneg he h0
  have m1 := mul_le_mul_of_nonneg_left h1 he
  have m2 := mul_le_mul_of_nonneg_left h2 he
  rcases h5 with h5 | h5
  · have := dist_ray σ m0 le_rfl m1 m2; linarith
  · rw [dist_comm] at h5
    have := dist_ray σ m0 m1 m2 le_rfl; linarith

/-! ### Chords that end in the wall -/

section
variable {σ : Side} {e : End} {S' : Curve} {d : ℝ}

theorem flat_occ (h1 : halfChord S') (h2 : S'.Simple)
    (ht : S'.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d) {O : Set Tr}
    (hO : ∀ x ∈ O, x.1 ∈ e.near (d + 1) ∧ x.2.1 ∈ e.near (d + 1) ∧ x.2.2 ∈ e.near (d + 1)) (ho : Occ S'.rep O) :
    Occ (alongRay σ).rep O := by
  have hs := sign_sq e (d + 1)
  refine end_order e h1 h2 (N7_3Fin.alongRay_simple σ) ?_ (d := d) ?_ (ℓ := e.sign * (d + 1)) le_rfl
    (by rw [hs]; linarith) (ray_no_rt σ _ le_rfl) (by rw [hs, add_zero]; exact hO) ho
  · cases e
    · exact N14_1.alongRay_start σ
    · exact N14_1.alongRay_finish σ
  · rw [ht, closure_ray, rim_trace]

theorem flat_no_lp (h1 : halfChord S') (h2 : S'.Simple)
    (ht : S'.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d) {A A' h : ℝ} (hA : A ≤ A') (hh : d + 1 + A' ≤ e.sign * h)
    {ρ : ℕ → ℝ} (hρ : ∀ n : ℕ, ρ n ≤ 1 / ((n : ℝ) + 1)) : ¬ Occ S'.rep (sh h (LpP A A' ρ)) := fun ho =>
  ray_no_lp σ A A' h hρ (flat_occ h1 h2 ht (fun _ hx => ⟨near_wd hh (wd_mono hA hx.1), near_wd hh hx.2.2.1,
    near_wd hh (wd_mono hA hx.2.1)⟩) ho)

theorem rw_near {ℓ g h B : ℝ} (hB : |ℓ| + g + 1 ≤ B) (hh : d + B ≤ e.sign * h) : ∀ x ∈ Rw (h + ℓ) g 1,
    x.1 ∈ e.near d ∧ x.2.1 ∈ e.near d ∧ x.2.2 ∈ e.near d := by
  have hl := abs_le.1 (le_refl |ℓ|)
  have key : ∀ p, high (h + ℓ - g - 1) p ∧ low (h + ℓ + g + 1) p → p ∈ e.near d := fun p hp =>
    near_wd hh (mem_wd_dl.2 ⟨high_mono (by linarith) hp.1, low_mono (by linarith) hp.2⟩)
  exact fun x hx => ⟨key _ hx.2.1, key _ hx.2.2.1, key _ hx.2.2.2⟩

theorem flat_no_rt (h1 : halfChord S') (h2 : S'.Simple)
    (ht : S'.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d) {ℓ g h B : ℝ} (hg : 0 ≤ g) (hB : |ℓ| + g + 1 ≤ B)
    (hh : d + 1 + B ≤ e.sign * h) : ¬ Occ S'.rep (Rw (h + ℓ) g 1) := fun ho => by
  obtain ⟨s, u, t, a, b, c⟩ := flat_occ h1 h2 ht (rw_near hB hh) ho
  exact ray_no_rt σ _ hg ⟨s, u, t, a, b, c.1⟩

theorem flat_wall (ht : S'.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d) {A h : ℝ}
    (hh : d + A ≤ e.sign * h) {K : Set Sph} (hK : ∀ p ∈ K, p ∈ Wd A ∧ p ∉ closure σ.physicalRay) :
    ¬ Occ S'.rep (sh h (OnP K)) := by
  rintro ⟨s, u, t, _, _, h1⟩
  obtain ⟨h2, h3⟩ := hK _ h1.1
  exact h3 (dl_ray.2 (ht.subset ⟨⟨_, s.2, N17_2Chart.run_coe _ _⟩, near_wd hh h2⟩).1)

end

end IGBlueprint.Lib.N10_9Fin
