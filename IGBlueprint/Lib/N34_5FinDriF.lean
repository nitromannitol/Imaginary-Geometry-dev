import IGBlueprint.Lib.N34_5FinDriE

/-!
# Node 34.5, `DriveStep`: the radial equation

`Grow.inc`: the increment of `r ↦ Ph F r T z` near each level. `Grow.deriv`: this function solves the radial equation with the
driving point `ω`. `exists_angle`: a continuous path in the circle has a continuous angle. `driveStep_of`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {ι : Type} {U : ℝ → Window} {F : ℝ → SphereMap} {s : ι → ℝ} {W : ι → ℂ} {ω : ℝ → ℂ} {T : ℝ} {z : ℂ}

theorem fld_cont {w : ℂ} (hw : ‖w‖ = 1) : ContinuousOn (fld' w) D := by
  have h1 : ∀ z ∈ D, w - z ≠ 0 := fun z hz => (ne_sub hw hz).2
  exact continuousOn_id.mul ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id) h1)

theorem Grow.step_le (G : Grow U F s W) (hz : z ∈ D) {c c' : ℝ} (h : c < c') (hT : c' ≤ T) (h1 : 6 * (c' - c) ≤ 1 - ‖z‖) :
    ‖Ph F c T z - Ph F c' T z‖ ≤ 12 / (1 - ‖z‖) * (c' - c) := by
  have hz1 := mem_D.1 hz
  obtain ⟨m1, m2⟩ := G.mem hT hz
  have h3 : 0 < 1 - ‖z‖ := by linarith
  have h4 : (c' - c) * (6 / (1 - ‖Ph F c' T z‖)) ≤ (c' - c) * (6 / (1 - ‖z‖)) := by gcongr
  have h5 : (c' - c) * (6 / (1 - ‖z‖)) ≤ 1 := by rw [← mul_div_assoc, div_le_one h3]; linarith
  have h6 := (G.tr h).1.sub_le (by linarith) m1 (h4.trans h5)
  rw [G.comp h.le hT hz]
  refine h6.trans ((mul_le_mul_of_nonneg_left h4 zero_le_two).trans (le_of_eq (by ring)))

theorem Grow.cont (G : Grow U F s W) (hz : z ∈ D) : ContinuousOn (fun r => Ph F r T z) (Iic T) := by
  have hz1 := mem_D.1 hz
  have h3 : 0 < 1 - ‖z‖ := by linarith
  have key : ∀ r ≤ T, ∀ r' ≤ T, 6 * |r - r'| ≤ 1 - ‖z‖ → ‖Ph F r T z - Ph F r' T z‖ ≤ 12 / (1 - ‖z‖) * |r - r'| := by
    intro r hr r' hr' h
    rcases lt_trichotomy r r' with h1 | rfl | h1
    · rw [abs_of_neg (by linarith), neg_sub] at h ⊢; exact G.step_le hz h1 hr' h
    · simp
    · rw [abs_of_pos (by linarith)] at h ⊢; rw [norm_sub_rev]; exact G.step_le hz h1 hr h
  intro r₀ hr₀
  refine Metric.continuousWithinAt_iff.2 fun e he => ⟨min ((1 - ‖z‖) / 6) (e * (1 - ‖z‖) / 12), lt_min (by positivity) (by positivity),
    fun {r} hr h => ?_⟩
  rw [Real.dist_eq] at h
  have h1 := h.trans_le (min_le_left _ _)
  have h2 := h.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  refine (key r hr r₀ hr₀ (by linarith)).trans_lt ?_
  calc 12 / (1 - ‖z‖) * |r - r₀| < 12 / (1 - ‖z‖) * (e * (1 - ‖z‖) / 12) := by gcongr
    _ = e := by field_simp

/-- **The increment near a level.** -/
theorem Grow.inc (G : Grow U F s W) (DM : DiamStep) (h1 : ∀ a, ‖ω a‖ = 1)
    (hl : ∀ a, ∀ η > 0, ∃ δ > 0, ∀ i, |s i - a| < δ → ‖W i - ω a‖ ≤ η) (a : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0,
    ∀ T z, z ∈ D → ∀ c c', c < c' → c' ≤ T → |c - a| < δ → |c' - a| < δ → 6 * (c' - c) ≤ 1 - ‖z‖ →
      ‖Ph F c T z - Ph F c' T z + ((c' - c : ℝ) : ℂ) * fld' (ω a) (Ph F c' T z)‖ ≤ (c' - c) * (η / (1 - ‖z‖) ^ 2) := by
  obtain ⟨δ₁, hδ₁, hM⟩ := G.marks DM a (η := η / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hL⟩ := hl a (η / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun T z hz c c' hcc hT hc hc' h6 => ?_⟩
  have hz1 := mem_D.1 hz
  have h3 : 0 < 1 - ‖z‖ := by linarith
  -- the marks
  have key : ∀ i j, s i < s j → s j ≤ T → |s i - a| < min δ₁ δ₂ → |s j - a| < min δ₁ δ₂ → 6 * (s j - s i) ≤ 1 - ‖z‖ →
      ‖Ph F (s i) T z - Ph F (s j) T z + ((s j - s i : ℝ) : ℂ) * fld' (ω a) (Ph F (s j) T z)‖ ≤ (s j - s i) * (η / (1 - ‖z‖) ^ 2) := by
    intro i j hij hj hi hj' h7
    obtain ⟨m1, m2⟩ := G.mem hj hz
    have h8 := G.comp hij.le hj hz
    generalize Ph F (s j) T z = x at m1 m2 h8 ⊢
    rw [h8]
    have a1 := hM i j hij (hi.trans_le (min_le_left _ _)) (hj'.trans_le (min_le_left _ _)) x m1 (by linarith)
    have a2 := fld_close (h1 a) (G.norm i) m1
    have a3 := hL i (hi.trans_le (min_le_right _ _))
    have p : 0 < s j - s i := by linarith
    have a4 : (s j - s i) * (η / 3 / (1 - ‖x‖) ^ 2) ≤ (s j - s i) * (η / 3 / (1 - ‖z‖) ^ 2) := by gcongr
    have a5 : 2 * ‖ω a - W i‖ / (1 - ‖x‖) ^ 2 ≤ 2 * (η / 3) / (1 - ‖z‖) ^ 2 := by
      rw [norm_sub_rev]; gcongr
    rw [show Ph F (s i) (s j) x - x + ((s j - s i : ℝ) : ℂ) * fld' (ω a) x = (Ph F (s i) (s j) x - x + ((s j - s i : ℝ) : ℂ) * fld' (W i) x) +
      ((s j - s i : ℝ) : ℂ) * (fld' (ω a) x - fld' (W i) x) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (a1.trans a4) (?_ : _ ≤ (s j - s i) * (2 * (η / 3) / (1 - ‖z‖) ^ 2))).trans
      (le_of_eq (by ring)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le]
    exact mul_le_mul_of_nonneg_left (a2.trans a5) p.le
  -- all levels
  by_contra hcon
  push Not at hcon
  have hy := G.cont (T := T) hz
  have hm : MapsTo (fun r => Ph F r T z) (Iic T) D := fun r hr => (G.mem hr hz).1
  have hH : ContinuousOn (fun p : ℝ × ℝ => ‖Ph F p.1 T z - Ph F p.2 T z + ((p.2 - p.1 : ℝ) : ℂ) * fld' (ω a) (Ph F p.2 T z)‖ -
      (p.2 - p.1) * (η / (1 - ‖z‖) ^ 2)) (Iic T ×ˢ Iic T) := by
    have b1 : ContinuousOn (fun p : ℝ × ℝ => Ph F p.1 T z) (Iic T ×ˢ Iic T) := hy.comp continuousOn_fst fun p hp => hp.1
    have b2 : ContinuousOn (fun p : ℝ × ℝ => Ph F p.2 T z) (Iic T ×ˢ Iic T) := hy.comp continuousOn_snd fun p hp => hp.2
    have b3 : ContinuousOn (fun p : ℝ × ℝ => fld' (ω a) (Ph F p.2 T z)) (Iic T ×ˢ Iic T) :=
      (fld_cont (h1 a)).comp b2 fun p hp => hm hp.2
    have b4 : ContinuousOn (fun p : ℝ × ℝ => ((p.2 - p.1 : ℝ) : ℂ)) (Iic T ×ˢ Iic T) := by fun_prop
    exact ((b1.sub b2).add (b4.mul b3)).norm.sub (by fun_prop)
  have hw := hH (c, c') ⟨hcc.le.trans hT, hT⟩
  obtain ⟨e, he, h7⟩ := Metric.mem_nhdsWithin_iff.1 (hw.eventually (lt_mem_nhds (sub_pos.2 hcon)))
  obtain ⟨e', he'⟩ : ∃ e', e' = min e ((c' - c) / 2) := ⟨_, rfl⟩
  have e0 : 0 < e' := by rw [he']; exact lt_min he (by linarith)
  have e1 : e' ≤ e := he' ▸ min_le_left _ _
  have e2 : e' ≤ (c' - c) / 2 := he' ▸ min_le_right _ _
  obtain ⟨i, hi⟩ := G.dense.exists_mem_open (isOpen_Ioo (a := c) (b := c + e')) ⟨c + e' / 2, by constructor <;> linarith⟩
  obtain ⟨j, hj⟩ := G.dense.exists_mem_open (isOpen_Ioo (a := c' - e') (b := c')) ⟨c' - e' / 2, by constructor <;> linarith⟩
  have i1 := hi.1
  have i2 := hi.2
  have j1 := hj.1
  have j2 := hj.2
  have hc1 := abs_lt.1 hc
  have hc2 := abs_lt.1 hc'
  have b1 : ((s i, s j) : ℝ × ℝ) ∈ ball ((c, c') : ℝ × ℝ) e := by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · show |s i - c| < e
      rw [abs_lt]; constructor <;> linarith
    · show |s j - c'| < e
      rw [abs_lt]; constructor <;> linarith
  have b2 : ((s i, s j) : ℝ × ℝ) ∈ Iic T ×ˢ Iic T := ⟨by show s i ≤ T; linarith, by show s j ≤ T; linarith⟩
  have h8 : 0 < ‖Ph F (s i) T z - Ph F (s j) T z + ((s j - s i : ℝ) : ℂ) * fld' (ω a) (Ph F (s j) T z)‖ -
      (s j - s i) * (η / (1 - ‖z‖) ^ 2) := h7 ⟨b1, b2⟩
  have h9 := key i j (by linarith) (by linarith) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by linarith)
  have h8 := sub_pos.1 h8
  exact absurd h9 (not_le.2 h8)

/-- **The radial equation.** -/
theorem Grow.deriv (G : Grow U F s W) (DM : DiamStep) (h1 : ∀ a, ‖ω a‖ = 1)
    (hl : ∀ a, ∀ η > 0, ∃ δ > 0, ∀ i, |s i - a| < δ → ‖W i - ω a‖ ≤ η) (hz : z ∈ D) {r₀ : ℝ} (hr₀ : r₀ ≤ T) :
    HasDerivWithinAt (fun r => Ph F r T z) (fld' (ω r₀) (Ph F r₀ T z)) (Iic T) r₀ := by
  have hz1 := mem_D.1 hz
  have h3 : 0 < 1 - ‖z‖ := by linarith
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨δ, hδ, h2⟩ := G.inc DM h1 hl r₀ (η := e / 2 * (1 - ‖z‖) ^ 2) (by positivity)
  have hc : ContinuousWithinAt (fun r => fld' (ω r₀) (Ph F r T z)) (Iic T) r₀ :=
    ((fld_cont (h1 r₀)).comp (G.cont hz) fun r hr => (G.mem hr hz).1) r₀ hr₀
  have hq : e / 2 * (1 - ‖z‖) ^ 2 / (1 - ‖z‖) ^ 2 = e / 2 := by field_simp
  filter_upwards [hc (ball_mem_nhds _ (half_pos he)), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r₀ hδ),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r₀ (show 0 < (1 - ‖z‖) / 6 by positivity))] with r a1 a2 a3 a4
  have a1 : ‖fld' (ω r₀) (Ph F r T z) - fld' (ω r₀) (Ph F r₀ T z)‖ < e / 2 := by rwa [mem_preimage, mem_ball, dist_eq_norm] at a1
  rw [mem_ball, Real.dist_eq] at a3 a4
  have a0 : |r₀ - r₀| < δ := by rwa [sub_self, abs_zero]
  rw [Complex.real_smul]
  rcases lt_trichotomy r r₀ with h | rfl | h
  · have h4 := h2 T z hz r r₀ h hr₀ a3 a0 (by rw [abs_of_neg (by linarith)] at a4; linarith)
    rw [hq] at h4
    rw [show Ph F r T z - Ph F r₀ T z - ((r - r₀ : ℝ) : ℂ) * fld' (ω r₀) (Ph F r₀ T z) =
      Ph F r T z - Ph F r₀ T z + ((r₀ - r : ℝ) : ℂ) * fld' (ω r₀) (Ph F r₀ T z) by push_cast; ring, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    nlinarith
  · simp
  · have h4 := h2 T z hz r₀ r h a2 a0 a3 (by rw [abs_of_pos (by linarith)] at a4; linarith)
    rw [hq] at h4
    rw [show Ph F r T z - Ph F r₀ T z - ((r - r₀ : ℝ) : ℂ) * fld' (ω r₀) (Ph F r₀ T z) =
      -(Ph F r₀ T z - Ph F r T z + ((r - r₀ : ℝ) : ℂ) * fld' (ω r₀) (Ph F r T z)) +
      ((r - r₀ : ℝ) : ℂ) * (fld' (ω r₀) (Ph F r T z) - fld' (ω r₀) (Ph F r₀ T z)) by ring, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith

/-- A continuous path in the circle has a continuous angle, with the initial angle in `[0, 2π)`. -/
theorem exists_angle (hc : Continuous ω) (h1 : ∀ a, ‖ω a‖ = 1) : ∃ w : ℝ → ℝ, Continuous w ∧ w 0 ∈ Ico 0 fullTurn ∧
    ∀ a, cis (w a) = ω a := by
  let f : C(ℝ, Circle) := ⟨fun a => ⟨ω a, mem_sphere_zero_iff_norm.2 (h1 a)⟩, hc.subtype_mk _⟩
  obtain ⟨e₀, he₀, h2⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg (f 0))
  rw [Circle.exp_arg] at h2
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 e₀ h2.symm
  refine ⟨w, w.continuous, ?_, fun a => ?_⟩
  · rw [hw0]; exact he₀
  · have h3 := congrArg (fun x : Circle => (x : ℂ)) (congrFun hw a)
    simp only [Function.comp_apply, Circle.coe_exp] at h3
    exact h3

theorem radField_eq {x : ℝ} {y : ℂ} : y * radQ (y * cis (-x)) = fld' (cis x) y := by
  have h1 : cis x * cis (-x) = 1 := by rw [cis_mul_cis, add_neg_cancel]; unfold cis; simp
  have h2 : cis x ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  unfold radQ fld'
  congr 1
  rw [← mul_div_mul_left (1 + y * cis (-x)) (1 - y * cis (-x)) h2]
  congr 1
  · linear_combination y * h1
  · linear_combination -y * h1

/-- **The driving function**, from the lemma on length and area. -/
theorem driveStep_of (DM : DiamStep) : DriveStep := by
  intro ι U F s W h1 h2 h3 h4 h5
  have G : Grow U F s W := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨ω, o1, o2, o3, o4⟩ := G.lim DM
  obtain ⟨w, w1, w2, w3⟩ := exists_angle o1 o2
  refine ⟨w, w1, w2, fun i => (w3 _).trans (o3 i), fun a a' h z hz => ?_⟩
  have hT : (((a' - a).toNNReal : ℝ≥0) : ℝ) = a' - a := Real.coe_toNNReal _ (by linarith)
  rw [G.val h.le hz]
  congr 1
  have hs : SolOn (fun t : ℝ≥0 => w (a + t)) 0 (((a' - a).toNNReal : ℝ≥0) : ℝ) (fun r => Ph F (a + r) a' z) := by
    rw [hT]
    intro r hr
    have hr' : a + r ≤ a' := by linarith [hr.2]
    refine ⟨(G.mem hr' hz).1, ?_⟩
    have d1 := G.deriv DM o2 o4 hz hr'
    have d2 : HasDerivWithinAt (fun r : ℝ => a + r) 1 (Icc 0 (a' - a)) r := ((hasDerivAt_id r).const_add a).hasDerivWithinAt
    have d3 := d1.scomp r d2 fun q hq => by show a + q ≤ a'; linarith [hq.2]
    rw [one_smul] at d3
    refine d3.congr_deriv ?_
    show fld' _ _ = Ph F (a + r) a' z * radQ (Ph F (a + r) a' z * cis (-w (a + (r.toNNReal : ℝ))))
    rw [Real.coe_toNNReal _ hr.1, radField_eq, w3]
  have h6 := radialInv_eq_of_solOn (W := fun t : ℝ≥0 => w (a + t)) (T := (a' - a).toNNReal) (by fun_prop) hz hs (by
    show Ph F (a + _) a' z = z
    rw [hT, add_sub_cancel, G.self _ hz])
  rw [h6, add_zero]

end IGBlueprint.Lib.N34_5Fin
