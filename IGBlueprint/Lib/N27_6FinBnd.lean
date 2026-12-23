import IGBlueprint.Lib.N27_6FinRte

/-!
# Node 27.6: the bound of the final mean near the landing

`bounded`: part 5. The distance of a point of the sector to the ray is at least a power of its height in the chart (`koe`), so a
bound of the mean by an arbitrarily small power of this distance gives the bound by `C / √(Im z)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint

theorem quarter_le {l : ℝ} : 1 + |l| ≤ 4 * Real.exp ((1 + |l|) / 4) := by
  have := Real.add_one_le_exp ((1 + |l|) / 4); linarith

theorem quarter_sqrt {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    Real.exp ((1 + |Real.log y|) / 4) ≤ Real.exp (1 / 4) / Real.sqrt y := by
  have h1 := Real.log_nonpos hy.le hy1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, ← Real.exp_sub, Real.exp_le_exp, abs_of_nonpos h1]
  linarith

/-- The arithmetic of the exponents. -/
theorem pow_bound {A B C D t w b : ℝ} (hA : 0 < A) (hB : 0 < B) (hw : 0 ≤ w) (hwb : w ≤ Real.exp (B * t)) (ht : 1 ≤ t)
    {k : ℕ} (hk : 1 ≤ k) (hkA : 8 * (A + B + 1) ≤ k) (hD : D = Real.exp (-(A * t)))
    (hb : |b| ^ (2 * k) ≤ C * (D⁻¹) ^ 4 * (1 + w) ^ 4) : |b| ≤ (|C| + 1) * Real.exp (t / 4) := by
  have h0 : 1 ≤ Real.exp (B * t) := Real.one_le_exp (by positivity)
  have h1 : D⁻¹ = Real.exp (A * t) := by rw [hD, ← Real.exp_neg, neg_neg]
  have h2 : (1 + w) ^ 4 ≤ (Real.exp (B * t + t)) ^ 4 := by
    refine pow_le_pow_left₀ (by linarith) ?_ 4
    rw [Real.exp_add]
    have : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    nlinarith
  have h3 : |b| ^ (2 * k) ≤ (|C| + 1) * Real.exp (4 * (A + B + 1) * t) := by
    refine hb.trans ?_
    rw [h1]
    calc C * Real.exp (A * t) ^ 4 * (1 + w) ^ 4 ≤ (|C| + 1) * Real.exp (A * t) ^ 4 * (Real.exp (B * t + t)) ^ 4 := by
          gcongr; linarith [le_abs_self C]
      _ = _ := by rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h4 : (|C| + 1) * Real.exp (4 * (A + B + 1) * t) ≤ ((|C| + 1) * Real.exp (t / 4)) ^ (2 * k) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h5 : |C| + 1 ≤ (|C| + 1) ^ (2 * k) := le_self_pow₀ (by linarith [abs_nonneg C]) (by omega)
    have h6 : 4 * (A + B + 1) * t ≤ ((2 * k : ℕ) : ℝ) * (t / 4) := by push_cast; nlinarith
    exact mul_le_mul h5 (Real.exp_le_exp.2 h6) (Real.exp_pos _).le (by positivity)
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) (h3.trans h4)

/-- The mean of the collar is bounded near an inner point of the bank. -/
theorem bank_bound {W : WallCollar} {p : Seed} {U : Window} {m : ℂ → ℝ} (hW : W.good p U m) {x : ℝ} (hx : x ∈ Ioo (-W.r) W.r) :
    ∃ M ε : ℝ, 0 < ε ∧ ∀ z ∈ halfDisk W.r, ‖z - x‖ < ε → |m (W.f z) + W.correction p z| ≤ M := by
  obtain ⟨u, hu, he, -⟩ := hW.2.2.2.2.2.2
  have h1 : ContinuousAt u (x : ℂ) :=
    (hu x (by rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hx)).1.continuousAt
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (h1.eventually (Metric.ball_mem_nhds (u x) one_pos))
  refine ⟨|u x| + 1 + |W.value|, ε, hε, fun z hz hd => ?_⟩
  have h3 := h2 (mem_ball_iff_norm.2 hd)
  have h4 := he hz
  have h5 : dist (u z) (u x) < 1 := h3
  rw [Real.dist_eq] at h5
  have h6 : m (W.f z) + W.correction p z = u z + W.value := by rw [h4]; ring
  rw [h6]
  have h7 := abs_add_le (u z) W.value
  have h8 := abs_sub_abs_le_abs_sub (u z) (u x)
  linarith

/-- **Part 5.** -/
theorem bounded : Bounded := by
  intro p U m W γ μ V g hp hq hU hW hN hnp hP F j x hl e d hd S α hS
  have hx : x ∈ Ioo (-W.r) W.r := hl.1
  have hS' := hS
  obtain ⟨hr, hα, hT, hSi, hSc, hS0, hSd, hSm, -⟩ := hS'
  have hR0 : 0 < S.r := by linarith
  have hOo : IsOpen (halfDisk S.r) := (halfDisk_simply hR0).1
  have hfd : DifferentiableOn ℂ (W.f ∘ S.f) (halfDisk S.r) := hW.1.2.1.comp hSd hSm
  have hSi' : InjOn S.f (halfDisk S.r) := hSi.mono subset_closure
  have hfi : InjOn (W.f ∘ S.f) (halfDisk S.r) := hW.1.2.2.1.comp hSi' hSm
  have hfm : MapsTo (W.f ∘ S.f) (halfDisk S.r) (points V) := F.maps hW hS
  have hβ : Lift (halfDisk S.r) (W.f ∘ S.f) fun z => W.arg (S.f z) + α z :=
    N14_1.lift_comp_on hOo (halfDisk_simply hW.1.1).1 hW.1.2.1 hSd hSm hW.2.1 hα.1
  obtain ⟨A, hA, hA'⟩ := koe hR0 hfd hfi hβ
  obtain ⟨A₂, hA₂, hA₂'⟩ := koe hR0 hSd hSi' hα.1
  obtain ⟨B, hB, hB'⟩ := koe_norm hR0 hfd hfi
  obtain ⟨M, ε, hε, hM⟩ := bank_bound hW hx
  have hlim := sector_lim hS (t := 0) (by rw [abs_zero]; exact hR0)
  rw [Complex.ofReal_zero, hS0] at hlim
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 ((hlim.mono_right nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨k, hk⟩ := exists_nat_ge (8 * (A + B + 1))
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  obtain ⟨C, hC⟩ := F.grow k
  refine ⟨(M + (|C| + 1) + |p.σ| * (A₂ * 4)) * Real.exp (1 / 4), min δ (min (S.r / 4) 1), lt_min hδ (lt_min (by linarith) one_pos), fun z hz => ?_⟩
  have hzi : 0 < z.im := hz.1
  have hz4 : z ∈ halfDisk (S.r / 4) := ⟨hz.1, ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.2⟩
  have hzS : z ∈ halfDisk S.r := ⟨hz.1, ball_subset_ball (by linarith) hz4.2⟩
  have hz1 : z.im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans
      ((mem_ball_zero_iff.1 hz.2).le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set t := 1 + |Real.log z.im| with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [abs_nonneg (Real.log z.im)]
  have b1 := hM (S.f z) (hSm hzS) (by
    have := hδ' ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩
    exact mem_ball_iff_norm.1 this)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans b1
  have b2 : |g (W.f (S.f z)) - m (W.f (S.f z))| ≤ (|C| + 1) * Real.exp (t / 4) := by
    refine pow_bound hA hB (norm_nonneg (W.f (S.f z))) (hB' z hz4) ht1 hk1 hk rfl (hC _ _ (Real.exp_pos _) ?_ ?_)
    · exact Real.exp_le_one_iff.2 (by have := mul_pos hA (by linarith : 0 < t); linarith)
    · exact ((hA' z hz4).2).trans (image_subset_iff.2 hfm)
  have b3 := (hA₂' z hz4).1
  have b4 : t ≤ 4 * Real.exp (t / 4) := quarter_le
  have b5 : 1 ≤ Real.exp (t / 4) := Real.one_le_exp (by linarith)
  have b6 : Real.exp (t / 4) ≤ Real.exp (1 / 4) / Real.sqrt z.im := quarter_sqrt hzi hz1
  have b7 : secMean p W S α g z = (g (W.f (S.f z)) - m (W.f (S.f z))) + (m (W.f (S.f z)) + W.correction p (S.f z)) - p.σ * α z := by
    unfold secMean; ring
  have b8 : |p.σ * α z| ≤ |p.σ| * (A₂ * 4) * Real.exp (t / 4) := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (b3.trans ?_) (abs_nonneg _)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b4 hA₂.le
  have b9 : |secMean p W S α g z| ≤ (M + (|C| + 1) + |p.σ| * (A₂ * 4)) * Real.exp (t / 4) := by
    rw [b7]
    have c1 := abs_sub (g (W.f (S.f z)) - m (W.f (S.f z)) + (m (W.f (S.f z)) + W.correction p (S.f z))) (p.σ * α z)
    have c2 := abs_add_le (g (W.f (S.f z)) - m (W.f (S.f z))) (m (W.f (S.f z)) + W.correction p (S.f z))
    have c3 := le_mul_of_one_le_right hM0 b5
    rw [add_mul, add_mul]
    linarith
  refine b9.trans ((mul_le_mul_of_nonneg_left b6 (by positivity)).trans_eq ?_)
  ring

end IGBlueprint.Lib.N27_6Fin
