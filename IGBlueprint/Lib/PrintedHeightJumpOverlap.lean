import IGBlueprint.Lib.PrintedHeightJumpHalf

/-! Two images of half disks with the same image of the diameter overlap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

lemma turn_reparam {p q : ℝ → ℂ} {h : ℝ → ℝ} {z : ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, p t ≠ z) (hc : ContinuousOn h (Icc 0 1))
    (hm : MapsTo h (Icc 0 1) (Icc 0 1)) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (he : EqOn q (p ∘ h) (Icc 0 1)) : turn q z = turn p z := by
  obtain ⟨θ, hθ, ha, he'⟩ := exists_turn hp hz
  refine turn_eq ⟨θ ∘ h, hθ.comp hc hm, fun t ht => ?_, ?_⟩
  · rw [he ht]; exact ha _ (hm ht)
  · simp only [Function.comp, h0, h1]; exact he'

lemma turn_rev {p : ℝ → ℂ} {z : ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, p t ≠ z) : turn (fun t => p (1 - t)) z = -turn p z := by
  obtain ⟨θ, hθ, ha, he⟩ := exists_turn hp hz
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine turn_eq ⟨fun t => θ (1 - t), hθ.comp (by fun_prop) hm, fun t ht => ha _ (hm ht), ?_⟩
  simp only [sub_self, sub_zero]; linarith

/-- If the diameter of the second half disk runs through the image of the diameter of the first,
with the same ends, then the two open images meet. -/
theorem overlap {c1 r1 c2 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) {f1 f2 : ℂ → ℂ}
    (c1' : ContinuousOn f1 (kd c1 r1)) (i1 : InjOn f1 (kd c1 r1))
    (d1 : DifferentiableOn ℂ f1 (hd c1 r1)) (c2' : ContinuousOn f2 (kd c2 r2))
    (i2 : InjOn f2 (kd c2 r2)) (d2 : DifferentiableOn ℂ f2 (hd c2 r2)) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1)) (hm : MapsTo h (Icc 0 1) (Icc 0 1)) (h0 : h 0 = 0)
    (h1 : h 1 = 1) (he : ∀ t ∈ Icc (0:ℝ) 1, f2 (diam c2 r2 t) = f1 (diam c1 r1 (h t))) :
    ∃ w ∈ hd c1 r1, f1 w ∈ f2 '' hd c2 r2 := by
  by_contra hno
  push Not at hno
  set F : Flattening := ⟨Homeomorph.refl ℂ, fun _ _ => 0⟩ with hF
  have hL : PairLift univ F.F F.L := by
    refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
    have : (F.F w - F.F z) / (w - z) = 1 := by
      show (w - z) / (w - z) = 1
      exact div_self (sub_ne_zero.2 hzw.symm)
    rw [this]
    exact ⟨one_ne_zero, by simp [cis, hF]⟩
  have W1 := wind_image hr1 F hL c1' i1 d1
  have W2 := wind_image hr2 F hL c2' i2 d2
  have e1 : ∀ g : ℂ → ℂ, (⇑F.F) ∘ g = g := fun _ => rfl
  have e1' : ∀ g : ℝ → ℂ, (⇑F.F) ∘ g = g := fun _ => rfl
  have e2 : ∀ z, F.F z = z := fun _ => rfl
  simp only [e1, e1', e2] at W1 W2
  have L1 := loop_image (c := c1) hr1.le c1'
  have L2 := loop_image (c := c2) hr2.le c2'
  have half : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have dinj : ∀ {c r : ℝ}, 0 < r → Function.Injective (diam c r) := by
    intro c r hr s t e
    have := ofReal_injective e
    have : (2*r) * s = (2*r) * t := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hinj : InjOn h (Icc 0 1) := by
    intro s hs t ht e
    refine dinj hr2 (i2 (diam_mem hr2.le hs) (diam_mem hr2.le ht) ?_)
    rw [he s hs, he t ht, e]
  have hh : h (1/2) ∈ Ioo (0:ℝ) 1 := by
    have m := hm half
    refine ⟨lt_of_le_of_ne m.1 fun e => ?_, lt_of_le_of_ne m.2 fun e => ?_⟩
    · have := hinj (left_mem_Icc.2 zero_le_one) half (h0.trans e)
      norm_num at this
    · have := hinj half (right_mem_Icc.2 zero_le_one) (e.trans h1.symm)
      norm_num at this
  set q : ℂ := f2 (diam c2 r2 (1/2)) with hq
  have q1 : q = f1 (diam c1 r1 (h (1/2))) := he _ half
  have interior : ∀ {c r t : ℝ}, 0 < r → t ∈ Ioo (0:ℝ) 1 → ‖diam c r t - c‖ < r := by
    intro c r t hr ht
    rw [diam, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [ht.1, ht.2]
  set S : Set ℂ := (f1 ∘ semi c1 r1) '' Icc 0 1 ∪ (f2 ∘ semi c2 r2) '' Icc 0 1 with hS
  have Sc : IsClosed S := ((isCompact_Icc.image_of_continuousOn L1.right).union
    (isCompact_Icc.image_of_continuousOn L2.right)).isClosed
  have qS : q ∉ S := by
    rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · have := i1 (semi_mem hr1.le ht) (diam_mem hr1.le (Ioo_subset_Icc_self hh))
        (show f1 (semi c1 r1 t) = f1 (diam c1 r1 (h (1/2))) from e.trans q1)
      have a := interior (c := c1) hr1 hh
      rw [← this, semi_norm hr1.le] at a
      exact lt_irrefl _ a
    · have := i2 (semi_mem hr2.le ht) (diam_mem hr2.le half)
        (show f2 (semi c2 r2 t) = f2 (diam c2 r2 (1/2)) from e)
      have a := interior (c := c2) (r := r2) (t := 1/2) hr2 ⟨by norm_num, by norm_num⟩
      rw [← this, semi_norm hr2.le] at a
      exact lt_irrefl _ a
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 Sc.isOpen_compl q qS
  -- the loop made of the two semicircles
  set p : ℝ → ℂ := f1 ∘ semi c1 r1 with hp
  set s : ℝ → ℂ := fun t => (f2 ∘ semi c2 r2) (1 - t) with hs
  have rm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have s0e : f2 (diam c2 r2 0) = f1 (diam c1 r1 0) := by
    rw [he 0 (left_mem_Icc.2 zero_le_one), h0]
  have s1e : f2 (diam c2 r2 1) = f1 (diam c1 r1 1) := by
    rw [he 1 (right_mem_Icc.2 zero_le_one), h1]
  have N : Loop p s := by
    refine ⟨L1.right, L2.right.comp (by fun_prop) rm, ?_, ?_⟩
    · show f1 (semi c1 r1 1) = f2 (semi c2 r2 (1 - 0))
      rw [sub_zero, semi_one, semi_one, s0e]
    · show f2 (semi c2 r2 (1 - 1)) = f1 (semi c1 r1 0)
      rw [sub_self, semi_zero, semi_zero, s1e]
  have tr : Disjoint (ball q ε) (trace p s) := by
    rw [Set.disjoint_left]
    intro z hz hzt
    refine hB hz ?_
    rcases hzt with h' | ⟨t, ht, e⟩
    · exact Or.inl h'
    · exact Or.inr ⟨1 - t, rm ht, e⟩
  have val : ∀ z ∈ ball q ε, (∀ t ∈ Icc (0:ℝ) 1, f1 (diam c1 r1 t) ≠ z) →
      wind p s z = wind (f1 ∘ diam c1 r1) p z - wind (f2 ∘ diam c2 r2) (f2 ∘ semi c2 r2) z := by
    intro z hz hzd
    have nz : ∀ t ∈ Icc (0:ℝ) 1, (f2 ∘ semi c2 r2) t ≠ z := fun t ht e =>
      hB hz (Or.inr ⟨t, ht, e⟩)
    have a : turn s z = -turn (f2 ∘ semi c2 r2) z := turn_rev L2.right nz
    have b : turn (f2 ∘ diam c2 r2) z = turn (f1 ∘ diam c1 r1) z :=
      turn_reparam (p := f1 ∘ diam c1 r1) L1.left hzd hc hm h0 h1 fun t ht => he t ht
    unfold wind
    rw [a, b]; ring
  have near : ∀ {c r t : ℝ} {f : ℂ → ℂ}, 0 < r → ContinuousOn f (kd c r) → t ∈ Ioo (0:ℝ) 1 →
      f (diam c r t) = q → ∃ w ∈ hd c r, f w ∈ ball q ε := by
    intro c r t f hr hf ht e
    have md := diam_mem (c := c) hr.le (Ioo_subset_Icc_self ht)
    obtain ⟨η, hη, hηf⟩ := Metric.continuousWithinAt_iff.1 (hf _ md) ε hε
    set gap : ℝ := r - ‖diam c r t - c‖ with hgap
    have gap0 : 0 < gap := sub_pos.2 (interior hr ht)
    set δ : ℝ := min η gap / 2 with hδ
    have δ0 : 0 < δ := by have := lt_min hη gap0; positivity
    have nI : ‖(δ:ℂ) * I‖ = δ := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg δ0.le]
    have wm : diam c r t + δ * I ∈ hd c r := by
      refine ⟨by simpa [diam_im] using δ0, ?_⟩
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [nI]
      have := min_le_right η gap
      linarith
    refine ⟨_, wm, ?_⟩
    rw [mem_ball, ← e]
    refine hηf (hd_sub c r wm) ?_
    rw [dist_eq_norm, add_sub_cancel_left, nI]
    have := min_le_left η gap
    linarith
  -- a point of the first image near `q`
  obtain ⟨w1, hw1, b1⟩ := near hr1 c1' hh q1.symm
  have off1 : ∀ t ∈ Icc (0:ℝ) 1, f1 (diam c1 r1 t) ≠ f1 w1 := by
    intro t ht e
    have := i1 (diam_mem hr1.le ht) (hd_sub _ _ hw1) e
    have := congrArg Complex.im this
    rw [diam_im] at this
    exact hw1.1.ne this
  have v1 : wind p s (f1 w1) = 2 * π := by
    rw [val _ b1 off1, hp, W1.1 w1 hw1, W2.2, sub_zero]
    rintro ⟨w, hw, e⟩
    rcases kd_cases hr2 hw with h' | ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
    · exact hno w1 hw1 ⟨w, h', e⟩
    · exact off1 _ (hm ht) (((he t ht).symm.trans (congrArg f2 h')).trans e)
    · exact hB b1 (Or.inr ⟨t, ht, (congrArg f2 h').trans e⟩)
  -- a point of the second image near `q`
  obtain ⟨w2, hw2, b2⟩ := near (t := 1/2) hr2 c2' ⟨by norm_num, by norm_num⟩ hq.symm
  have off2 : ∀ t ∈ Icc (0:ℝ) 1, f1 (diam c1 r1 t) ≠ f2 w2 := by
    intro t ht e
    have : ∃ u ∈ Icc (0:ℝ) 1, h u = t := by
      have := intermediate_value_Icc zero_le_one hc
      rw [h0, h1] at this
      exact this ht
    obtain ⟨u, hu, hut⟩ := this
    rw [← hut, ← he u hu] at e
    have := i2 (diam_mem hr2.le hu) (hd_sub _ _ hw2) e
    have := congrArg Complex.im this
    rw [diam_im] at this
    exact hw2.1.ne this
  have v2 : wind p s (f2 w2) = -(2 * π) := by
    rw [val _ b2 off2, hp, W2.1 w2 hw2, W1.2, zero_sub]
    rintro ⟨w, hw, e⟩
    rcases kd_cases hr1 hw with h' | ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
    · exact hno w h' ⟨w2, hw2, e.symm⟩
    · exact off2 t ht ((congrArg f1 h').trans e)
    · exact hB b2 (Or.inl ⟨t, ht, (congrArg f1 h').trans e⟩)
  have := wind_const N (convex_ball q ε).isPreconnected tr b1 b2
  rw [v1, v2] at this
  linarith [Real.pi_pos]

end IGBlueprint.PrintedHeightJump.Wind
