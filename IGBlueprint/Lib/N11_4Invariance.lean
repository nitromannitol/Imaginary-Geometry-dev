import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Tubes

/-!
# Node 11.4: invariance of domain in the plane

A continuous injective map of a closed disc into the plane sends the disc to a neighbourhood of
the image of its centre; hence the same for the chart of a box, which is only continuous and
injective.  The proof is the usual one: a loop which misses a point near the image of the centre
would have a periodic logarithm, and the loop of differences at opposite points, which is odd and
homotopic to it, has none.
-/

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4F

/-- Two continuous logarithms of one function differ by a constant. -/
theorem sub_const_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g h : X → ℂ}
    (hg : Continuous g) (hh : Continuous h) (x₀ : X) {a : ℂ}
    (e : ∀ x, exp (g x) = a * exp (h x)) (x : X) : g x - h x = g x₀ - h x₀ := by
  have ha : a = exp (g x₀ - h x₀) := by
    rw [exp_sub, e x₀, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have h1 : (fun y => g y - h y) = fun _ => g x₀ - h x₀ := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hg.sub hh) continuous_const ?_ x₀ rfl
    funext y
    apply Subtype.ext
    show exp (g y - h y) = exp (g x₀ - h x₀)
    rw [exp_sub, e y, mul_div_cancel_right₀ _ (exp_ne_zero _), ha]
  exact congrFun h1 x

/-- A continuous function on the plane of two real variables, without zeros, has a logarithm. -/
theorem exists_log {A : ℝ × ℝ → ℂ} (hA : Continuous A) (h0 : ∀ p, A p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p, exp (L p) = A p := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨A p, h0 p⟩, hA.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0)
    (log (A (0, 0))) (Subtype.ext (exp_log (h0 _)))
  exact ⟨F, F.continuous, fun p => congrArg Subtype.val (congrFun hF p)⟩

/-- **Invariance of domain**, for a closed disc. -/
theorem mem_nhds_image_of_injOn {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn f (closedBall c ρ)) (hi : InjOn f (closedBall c ρ)) :
    f '' closedBall c ρ ∈ 𝓝 (f c) := by
  set e : ℝ → ℂ := fun θ => exp (θ * I) with he
  have hec : Continuous e := by fun_prop
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => norm_exp_ofReal_mul_I θ
  have he2 : ∀ θ, e (θ + 2 * Real.pi) = e θ := by
    intro θ
    simp only [he]
    rw [show (((θ + 2 * Real.pi : ℝ)) : ℂ) * I = θ * I + 2 * Real.pi * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  have he1 : ∀ θ, e (θ + Real.pi) = -e θ := by
    intro θ
    simp only [he]
    rw [show (((θ + Real.pi : ℝ)) : ℂ) * I = θ * I + Real.pi * I by push_cast; ring,
      exp_add, exp_pi_mul_I, mul_neg_one]
  have hmem : ∀ (s : ℝ) θ, |s| ≤ 1 → c + (ρ * s : ℝ) * e θ ∈ closedBall c ρ := by
    intro s θ hs
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hen, mul_one, norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le hs
  -- the distance from the image of the centre to the image of the circle
  have hcc : c ∈ closedBall c ρ := mem_closedBall_self hρ.le
  have hcirc : Continuous fun θ => f (c + (ρ : ℂ) * e θ) := by
    refine hc.comp_continuous (by fun_prop) fun θ => ?_
    simpa using hmem 1 θ (by simp)
  have hne : ∀ θ, c + (ρ : ℂ) * e θ ≠ c := by
    intro θ h
    have : (ρ : ℂ) * e θ = 0 := by simpa using h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hρ.ne' (by exact_mod_cast h1)
    · exact exp_ne_zero _ h1
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ θ, d ≤ ‖f (c + (ρ : ℂ) * e θ) - f c‖ := by
    have hK : IsCompact ((fun z => ‖f z - f c‖) '' sphere c ρ) :=
      (isCompact_sphere c ρ).image_of_continuousOn
        ((hc.mono sphere_subset_closedBall).sub continuousOn_const).norm
    have hsph : ∀ θ, c + (ρ : ℂ) * e θ ∈ sphere c ρ := by
      intro θ
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, hen, mul_one, norm_real,
        Real.norm_of_nonneg hρ.le]
    obtain ⟨m, hm⟩ := hK.exists_isLeast ⟨_, mem_image_of_mem _ (hsph 0)⟩
    obtain ⟨z, hz, hzm⟩ := hm.1
    have hzm' : ‖f z - f c‖ = m := hzm
    refine ⟨m, ?_, fun θ => hm.2 (mem_image_of_mem _ (hsph θ))⟩
    rw [← hzm', gt_iff_lt, norm_pos_iff, sub_ne_zero]
    intro h
    have : z = c := hi (sphere_subset_closedBall hz) hcc h
    rw [this, mem_sphere, dist_self] at hz
    exact hρ.ne hz
  refine mem_of_superset (ball_mem_nhds (f c) (half_pos hd0)) fun w hw => ?_
  by_contra hwn
  rw [mem_ball, dist_eq_norm] at hw
  -- the loop round `w` and its homotopy to a constant
  set cl : ℝ → ℝ := fun t => max 0 (min t 1) with hcl
  have hclc : Continuous cl := by fun_prop
  have hcl01 : ∀ t, 0 ≤ cl t ∧ cl t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclabs : ∀ t, |cl t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hcl01 t).1]; exact (hcl01 t).2
  have hcl0 : cl 0 = 0 := by simp [hcl]
  have hcl1 : cl 1 = 1 := by simp [hcl]
  have hAc : Continuous fun p : ℝ × ℝ => f (c + (ρ * cl p.1 : ℝ) * e p.2) - w := by
    refine (hc.comp_continuous (by fun_prop) fun p => hmem _ _ (hclabs _)).sub continuous_const
  obtain ⟨L, hLc, hL⟩ := exists_log hAc fun p h =>
    hwn ⟨_, hmem _ p.2 (hclabs p.1), sub_eq_zero.1 h⟩
  have hLper : ∀ θ, L (1, θ + 2 * Real.pi) = L (1, θ) := by
    intro θ
    have key := sub_const_of_exp_eq (g := fun p : ℝ × ℝ => L (p.1, p.2 + 2 * Real.pi)) (h := L)
      (by fun_prop) hLc (0, θ) (a := 1) (fun p => by rw [one_mul, hL, hL, he2])
    have h0 : L (0, θ + 2 * Real.pi) = L (0, θ) := by
      have := sub_const_of_exp_eq (g := fun t : ℝ => L (0, t)) (h := fun _ : ℝ => L (0, θ))
        (by fun_prop) continuous_const θ (a := 1)
        (fun t => by rw [one_mul, hL, hL]; simp [hcl0]) (θ + 2 * Real.pi)
      simpa [sub_eq_zero] using this
    have h1 := key (1, θ)
    simp only [h0, sub_self] at h1
    exact sub_eq_zero.1 h1
  -- the odd loop
  set s : ℝ → ℝ := fun t => (1 + cl t)⁻¹ with hs
  have hsc : Continuous s :=
    (continuous_const.add hclc).inv₀ fun t => by
      have := (hcl01 t).1
      exact ne_of_gt (show (0:ℝ) < 1 + cl t by linarith)
  have hs01 : ∀ t, |s t| ≤ 1 := by
    intro t
    have h0 := (hcl01 t).1
    have h1 : 0 ≤ s t := inv_nonneg.2 (by linarith)
    rw [abs_of_nonneg h1]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hs01' : ∀ t, |-(cl t * s t)| ≤ 1 := by
    intro t
    rw [abs_neg, abs_mul]
    exact mul_le_one₀ (hclabs t) (abs_nonneg _) (hs01 t)
  have hHc : Continuous fun p : ℝ × ℝ => f (c + (ρ * s p.1 : ℝ) * e p.2) -
      f (c + (ρ * -(cl p.1 * s p.1) : ℝ) * e p.2) :=
    (hc.comp_continuous (by fun_prop) fun p => hmem _ _ (hs01 _)).sub
      (hc.comp_continuous (by fun_prop) fun p => hmem _ _ (hs01' _))
  obtain ⟨M, hMc, hM⟩ := exists_log hHc fun p h => by
    have h1 := hi (hmem _ p.2 (hs01 p.1)) (hmem _ p.2 (hs01' p.1)) (sub_eq_zero.1 h)
    have h2 := mul_right_cancel₀ (exp_ne_zero (p.2 * I)) (add_left_cancel h1)
    have h3 : ρ * s p.1 = ρ * -(cl p.1 * s p.1) := by exact_mod_cast h2
    have h4 := mul_left_cancel₀ hρ.ne' h3
    have h5 : 0 < s p.1 := by
      have := (hcl01 p.1).1
      positivity
    nlinarith [(hcl01 p.1).1]
  -- at the start it is the loop round `w`, up to a factor near `1`
  set q : ℝ → ℂ := fun θ => (f (c + (ρ : ℂ) * e θ) - f c) / (f (c + (ρ : ℂ) * e θ) - w) with hq
  have hfw : ∀ θ, d / 2 < ‖f (c + (ρ : ℂ) * e θ) - w‖ := by
    intro θ
    have h := norm_sub_norm_le (f (c + (ρ : ℂ) * e θ) - f c) (w - f c)
    rw [sub_sub_sub_cancel_right] at h
    linarith [hd θ]
  have hfw0 : ∀ θ, f (c + (ρ : ℂ) * e θ) - w ≠ 0 := fun θ =>
    norm_pos_iff.1 (lt_trans (half_pos hd0) (hfw θ))
  have hqs : ∀ θ, q θ ∈ slitPlane := by
    intro θ
    have h1 : q θ = 1 + (w - f c) / (f (c + (ρ : ℂ) * e θ) - w) := by
      have := hfw0 θ
      simp only [hq]
      field_simp
      ring
    have h2 : ‖(w - f c) / (f (c + (ρ : ℂ) * e θ) - w)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hfw0 θ))]
      exact lt_trans hw (hfw θ)
    refine Or.inl ?_
    rw [h1, add_re, one_re]
    have := (abs_le.1 (abs_re_le_norm ((w - f c) / (f (c + (ρ : ℂ) * e θ) - w)))).1
    linarith
  have hqc : Continuous fun θ => log (q θ) :=
    ((hcirc.sub continuous_const).div (hcirc.sub continuous_const) hfw0).clog hqs
  have hM0 : M (0, 2 * Real.pi) - M (0, 0) = 0 := by
    have hs0 : s 0 = 1 := by simp [hs, hcl0]
    have h := sub_const_of_exp_eq (g := fun θ => M (0, θ)) (h := fun θ => L (1, θ) + log (q θ))
      (by fun_prop) ((hLc.comp (by fun_prop)).add hqc) 0 (a := 1) (fun θ => by
        rw [one_mul, exp_add, hL, exp_log (slitPlane_ne_zero (hqs θ)), hM]
        simp only [hcl0, hcl1, hs0, hq, mul_one, mul_zero, zero_mul, neg_zero, ofReal_zero,
          add_zero]
        rw [mul_div_cancel₀ _ (hfw0 θ)]) (2 * Real.pi)
    have hq2 : q (2 * Real.pi) = q 0 := by
      have := he2 0
      rw [zero_add] at this
      simp only [hq, this]
    have hL2 := hLper 0
    rw [zero_add] at hL2
    simp only [hq2, hL2] at h
    linear_combination h
  have hMper : M (1, 2 * Real.pi) - M (1, 0) = 0 := by
    have h := sub_const_of_exp_eq (g := fun p : ℝ × ℝ => M (p.1, p.2 + 2 * Real.pi)) (h := M)
      (by fun_prop) hMc (0, 0) (a := 1) (fun p => by rw [one_mul, hM, hM]; simp only [he2]) (1, 0)
    simp only [zero_add] at h
    rw [h, hM0]
  have hodd : ∀ θ, exp (M (1, θ + Real.pi)) = -1 * exp (M (1, θ)) := by
    intro θ
    have hs1 : s 1 = 1 / 2 := by norm_num [hs, hcl1]
    rw [hM, hM]
    simp only [hcl1, hs1, he1, one_mul, ofReal_mul, ofReal_neg, neg_mul, mul_neg, neg_neg]
    ring
  have h1 := sub_const_of_exp_eq (g := fun θ => M (1, θ + Real.pi)) (h := fun θ => M (1, θ))
    (by fun_prop) (by fun_prop) 0 (a := -1) hodd Real.pi
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h1
  have h2 : M (1, Real.pi) = M (1, 0) := by
    linear_combination (-(1 : ℂ) / 2) * h1 + (1 / 2 : ℂ) * hMper
  have h3 := hodd 0
  rw [zero_add, h2] at h3
  have h4 : (2 : ℂ) * exp (M (1, 0)) = 0 := by linear_combination h3
  exact exp_ne_zero _ ((mul_eq_zero.1 h4).resolve_left two_ne_zero)

/-- The chart of a box sends a neighbourhood of an inner point of its frame to a neighbourhood. -/
theorem box_mem_nhds {B : EndBox} (hB : B.valid) {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : closedBall z ρ ⊆ EndBox.frame) : B.F '' closedBall z ρ ∈ 𝓝 (B.F z) := by
  have hpt : ∀ u ∈ closedBall z ρ, pt (Function.invFun pt (B.F u)) = B.F u := by
    intro u hu
    obtain ⟨v, -, hv⟩ := hB.2.2 (mem_image_of_mem B.F (hz hu))
    exact Function.invFun_eq ⟨v, hv⟩
  set g : ℂ → ℂ := fun u => Function.invFun pt (B.F u) with hg
  have hgc : ContinuousOn g (closedBall z ρ) := by
    rw [N11_1FinGeo.pt_open.isInducing.continuousOn_iff]
    exact ((hB.1.mono hz).congr fun u hu => hpt u hu)
  have hgi : InjOn g (closedBall z ρ) := by
    intro u hu v hv h
    refine hB.2.1 (hz hu) (hz hv) ?_
    rw [← hpt u hu, ← hpt v hv]
    exact congrArg pt h
  have h := N11_1FinGeo.pt_open.isOpenMap.image_mem_nhds (mem_nhds_image_of_injOn hρ hgc hgi)
  rw [hpt z (mem_closedBall_self hρ.le), image_image] at h
  exact mem_of_superset h (image_subset_iff.2 fun u hu => ⟨u, hu, (hpt u hu).symm⟩)

end Lib.N11_4F
end IGBlueprint
