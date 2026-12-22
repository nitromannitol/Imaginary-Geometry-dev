import IGBlueprint.Lib.N27_3_Orientation
import InteractingSLE.WangWu.ChamberJordan
import InteractingSLE.Foundations.Topology.ThetaCurve

open Set Filter Topology Metric Complex Real
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N27_3

/-- Two simple paths in the upper half plane, started at two distinct real points and meeting only
at their ends, close up with the real segment to a Jordan curve. Near an interior point of the
first path, where a flattening makes it run along the real axis, the inside of this curve lies on
the side determined by the order of the two starting points. -/
theorem inside_of_flat {A B : ℝ → ℂ} {s t x y σ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hA : ContinuousOn A (Icc 0 s)) (hB : ContinuousOn B (Icc 0 t))
    (hAinj : InjOn A (Icc 0 s)) (hBinj : InjOn B (Icc 0 t))
    (hA0 : A 0 = x) (hB0 : B 0 = y) (hσ : σ = 1 ∨ σ = -1) (hxy : 0 < σ * (y - x))
    (hAH : ∀ u ∈ Ioc (0 : ℝ) s, 0 < (A u).im) (hBH : ∀ u ∈ Ioc (0 : ℝ) t, 0 < (B u).im)
    (hend : A s = B t) (hmeet : ∀ u ∈ Icc 0 s, ∀ v ∈ Icc 0 t, A u = B v → u = s)
    {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hF : PairLift univ F L) {u' d : ℝ} (hd : 0 < d)
    (hd0 : 0 < u' - d) (hds : u' + d < s)
    (him : ∀ u ∈ Icc (u' - d) (u' + d), (F (A u)).im = 0)
    (hmono : StrictMonoOn (fun u => (F (A u)).re) (Icc (u' - d) (u' + d))) :
    IsJordanCurve (A '' Icc 0 s ∪ B '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc x y) ∧
      ∀ᶠ η : ℝ in 𝓝[>] 0, F.symm (F (A u') - σ * η * I) ∈
        jordanIn (A '' Icc 0 s ∪ B '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc x y) := by
  have hxne : x ≠ y := by
    rintro rfl
    simp at hxy
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the closed curve
  set f : ℝ → ℂ := fun τ => if τ ≤ 1 then A (τ * s) else
    if τ ≤ 2 then B ((2 - τ) * t) else (y : ℂ) + (τ - 2) * (x - y) with hf
  have f1 : ∀ τ ≤ (1 : ℝ), f τ = A (τ * s) := fun τ h => by simp only [hf, if_pos h]
  have f2 : ∀ τ ∈ Icc (1 : ℝ) 2, f τ = B ((2 - τ) * t) := by
    intro τ h
    rcases h.1.eq_or_lt with h1 | h1
    · subst h1
      rw [f1 1 le_rfl, one_mul, hend]
      norm_num
    · simp only [hf, if_neg h1.not_ge, if_pos h.2]
  have f3 : ∀ τ ∈ Icc (2 : ℝ) 3, f τ = (y : ℂ) + (τ - 2) * (x - y) := by
    intro τ h
    rcases h.1.eq_or_lt with h1 | h1
    · subst h1
      rw [f2 2 ⟨by norm_num, le_rfl⟩, sub_self, zero_mul, hB0]
      simp
    · have h2 : ¬τ ≤ 1 := by linarith
      simp only [hf, if_neg h2, if_neg h1.not_ge]
  have hf0 : f 0 = x := by rw [f1 0 (by norm_num), zero_mul, hA0]
  have hf2 : f 2 = y := by
    rw [f3 2 ⟨le_rfl, by norm_num⟩]
    simp
  have hf3 : f 3 = x := by
    rw [f3 3 ⟨by norm_num, le_rfl⟩]
    push_cast
    ring
  have hfc : ContinuousOn f (Icc 0 3) := by
    have c1 : ContinuousOn f (Icc 0 1) := by
      refine (hA.comp (f := fun τ => τ * s) (by fun_prop) fun τ h => ?_).congr fun τ h => f1 τ h.2
      exact ⟨mul_nonneg h.1 hs.le, mul_le_of_le_one_left hs.le h.2⟩
    have c2 : ContinuousOn f (Icc 1 2) := by
      refine (hB.comp (f := fun τ => (2 - τ) * t) (by fun_prop) fun τ h => ?_).congr
        fun τ h => f2 τ h
      exact ⟨mul_nonneg (by linarith [h.2]) ht.le,
        mul_le_of_le_one_left ht.le (by linarith [h.1])⟩
    have c3 : ContinuousOn f (Icc 2 3) := by
      refine ContinuousOn.congr ?_ fun τ h => f3 τ h
      fun_prop
    have c12 := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at c12
    have c123 := c12.union_of_isClosed c3 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at c123
  -- the pieces
  have m1 : ∀ τ ∈ Icc (0 : ℝ) 1, τ * s ∈ Icc 0 s := fun τ h =>
    ⟨mul_nonneg h.1 hs.le, mul_le_of_le_one_left hs.le h.2⟩
  have m2 : ∀ τ ∈ Icc (1 : ℝ) 2, (2 - τ) * t ∈ Icc 0 t := fun τ h =>
    ⟨mul_nonneg (by linarith [h.2]) ht.le, mul_le_of_le_one_left ht.le (by linarith [h.1])⟩
  have him3 : ∀ τ ∈ Icc (2 : ℝ) 3, (f τ).im = 0 := by
    intro τ h
    rw [f3 τ h]
    simp
  have himA : ∀ τ ∈ Ioc (0 : ℝ) 1, 0 < (f τ).im := by
    intro τ h
    rw [f1 τ h.2]
    exact hAH _ ⟨mul_pos h.1 hs, mul_le_of_le_one_left hs.le h.2⟩
  have himB : ∀ τ ∈ Ico (1 : ℝ) 2, 0 < (f τ).im := by
    intro τ h
    rw [f2 τ ⟨h.1, h.2.le⟩]
    exact hBH _ ⟨mul_pos (by linarith [h.2]) ht,
      mul_le_of_le_one_left ht.le (by linarith [h.1])⟩
  -- the two arcs from `x` to `y`
  set p1 : ℝ → ℂ := fun τ => f (2 * τ) with hp1
  set p2 : ℝ → ℂ := fun τ => f (3 - τ) with hp2
  have inj02 : InjOn f (Icc 0 2) := by
    have cross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Ioc (1 : ℝ) 2, f a ≠ f b := by
      intro a ha b hb h
      rw [f1 a ha.2, f2 b ⟨hb.1.le, hb.2⟩] at h
      have h1 := hmeet _ (m1 a ha) _ (m2 b ⟨hb.1.le, hb.2⟩) h
      rw [h1, hend] at h
      have h2 := hBinj (right_mem_Icc.2 ht.le) (m2 b ⟨hb.1.le, hb.2⟩) h
      have h3 : (2 - b) * t = 1 * t := by rw [one_mul]; exact h2.symm
      have := mul_right_cancel₀ ht.ne' h3
      linarith [hb.1]
    intro a ha b hb h
    rcases le_or_gt a 1 with ha1 | ha1 <;> rcases le_or_gt b 1 with hb1 | hb1
    · rw [f1 a ha1, f1 b hb1] at h
      exact mul_right_cancel₀ hs.ne' (hAinj (m1 a ⟨ha.1, ha1⟩) (m1 b ⟨hb.1, hb1⟩) h)
    · exact absurd h (cross a ⟨ha.1, ha1⟩ b ⟨hb1, hb.2⟩)
    · exact absurd h.symm (cross b ⟨hb.1, hb1⟩ a ⟨ha1, ha.2⟩)
    · rw [f2 a ⟨ha1.le, ha.2⟩, f2 b ⟨hb1.le, hb.2⟩] at h
      have h' := mul_right_cancel₀ ht.ne'
        (hBinj (m2 a ⟨ha1.le, ha.2⟩) (m2 b ⟨hb1.le, hb.2⟩) h)
      linarith
  have inj23 : InjOn f (Icc 2 3) := by
    intro a ha b hb h
    rw [f3 a ha, f3 b hb] at h
    have h' : ((a - 2 : ℝ) : ℂ) * ((x : ℂ) - y) = ((b - 2 : ℝ) : ℂ) * ((x : ℂ) - y) := by
      push_cast
      linear_combination h
    have := ofReal_injective (mul_right_cancel₀ (sub_ne_zero.2 (ofReal_injective.ne hxne)) h')
    linarith
  -- a point of the two paths on the real axis is one of the two starting points
  have hends : ∀ a ∈ Icc (0 : ℝ) 2, (f a).im = 0 → a = 0 ∨ a = 2 := by
    intro a ha h
    rcases ha.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    rcases ha.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    rcases le_or_gt a 1 with h1 | h1
    · exact absurd h (himA a ⟨h0, h1⟩).ne'
    · exact absurd h (himB a ⟨h1.le, h2⟩).ne'
  have hinj3 : ∀ a ∈ Ico (0 : ℝ) 3, ∀ b ∈ Ico (0 : ℝ) 3, f a = f b → a = b := by
    have cross : ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Ioo (2 : ℝ) 3, f a ≠ f b := by
      intro a ha b hb h
      have h3 := him3 b ⟨hb.1.le, hb.2.le⟩
      rcases hends a ha (h ▸ h3) with rfl | rfl
      · rw [hf0, ← hf3] at h
        have := inj23 (right_mem_Icc.2 (by norm_num)) ⟨hb.1.le, hb.2.le⟩ h
        linarith [hb.2]
      · have := inj23 (left_mem_Icc.2 (by norm_num)) ⟨hb.1.le, hb.2.le⟩ h
        linarith [hb.1]
    intro a ha b hb h
    rcases le_or_gt a 2 with ha2 | ha2 <;> rcases le_or_gt b 2 with hb2 | hb2
    · exact inj02 ⟨ha.1, ha2⟩ ⟨hb.1, hb2⟩ h
    · exact absurd h (cross a ⟨ha.1, ha2⟩ b ⟨hb2, hb.2⟩)
    · exact absurd h.symm (cross b ⟨hb.1, hb2⟩ a ⟨ha2, ha.2⟩)
    · exact inj23 ⟨ha2.le, ha.2.le⟩ ⟨hb2.le, hb.2.le⟩ h
  have h1arc : IsArcFrom p1 x y := by
    have mp : MapsTo (fun τ : ℝ => 2 * τ) (Icc 0 1) (Icc 0 2) := fun τ h =>
      ⟨by linarith [h.1], by linarith [h.2]⟩
    refine ⟨hfc.comp (by fun_prop) (mp.mono_right (Icc_subset_Icc_right (by norm_num))), ?_, ?_, ?_⟩
    · intro a ha b hb h
      have := inj02 (mp ha) (mp hb) h
      linarith
    · simp only [hp1, mul_zero, hf0]
    · simp only [hp1, mul_one, hf2]
  have h2arc : IsArcFrom p2 x y := by
    have mp : MapsTo (fun τ : ℝ => 3 - τ) (Icc 0 1) (Icc 2 3) := fun τ h =>
      ⟨by linarith [h.2], by linarith [h.1]⟩
    refine ⟨hfc.comp (by fun_prop) (mp.mono_right (Icc_subset_Icc_left (by norm_num))), ?_, ?_, ?_⟩
    · intro a ha b hb h
      have := inj23 (mp ha) (mp hb) h
      linarith
    · simp only [hp2, sub_zero, hf3]
    · have : (3 : ℝ) - 1 = 2 := by norm_num
      simp only [hp2, this, hf2]
  have hinter : arc p1 ∩ arc p2 ⊆ {(x : ℂ), (y : ℂ)} := by
    rintro w ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    have h3 : (f (2 * a)).im = 0 := by
      show (p1 a).im = 0
      rw [← hab]
      exact him3 _ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rcases hends (2 * a) ⟨by linarith [ha.1], by linarith [ha.2]⟩ h3 with h | h
    · exact Or.inl (by simp only [hp1, h, hf0])
    · exact Or.inr (by simp only [hp1, h, hf2, mem_singleton_iff])
  -- the set
  set J : Set ℂ := A '' Icc 0 s ∪ B '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc x y with hJ
  have hJarc : arc p1 ∪ arc p2 = J := by
    have e1 : arc p1 = A '' Icc 0 s ∪ B '' Icc 0 t := by
      apply Subset.antisymm
      · rintro w ⟨a, ha, rfl⟩
        rcases le_or_gt (2 * a) 1 with h | h
        · left
          exact ⟨2 * a * s, m1 _ ⟨by linarith [ha.1], h⟩, (f1 _ h).symm⟩
        · right
          have h' : 2 * a ∈ Icc (1 : ℝ) 2 := ⟨h.le, by linarith [ha.2]⟩
          exact ⟨(2 - 2 * a) * t, m2 _ h', (f2 _ h').symm⟩
      · rintro w (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
        · have h1 : u / s ≤ 1 := (div_le_one hs).2 hu.2
          have h0 : 0 ≤ u / s := div_nonneg hu.1 hs.le
          refine ⟨u / s / 2, ⟨by linarith, by linarith⟩, ?_⟩
          have : 2 * (u / s / 2) = u / s := by ring
          simp only [hp1, this]
          rw [f1 _ h1, div_mul_cancel₀ _ hs.ne']
        · have h1 : v / t ≤ 1 := (div_le_one ht).2 hv.2
          have h0 : 0 ≤ v / t := div_nonneg hv.1 ht.le
          refine ⟨(2 - v / t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          have : 2 * ((2 - v / t) / 2) = 2 - v / t := by ring
          simp only [hp1, this]
          rw [f2 _ ⟨by linarith, by linarith⟩, show (2 : ℝ) - (2 - v / t) = v / t by ring,
            div_mul_cancel₀ _ ht.ne']
    have e2 : arc p2 = (fun τ : ℝ => (τ : ℂ)) '' uIcc x y := by
      have hseg : ∀ a ∈ Icc (0 : ℝ) 1, p2 a = ((x + a * (y - x) : ℝ) : ℂ) := by
        intro a ha
        have : (3 : ℝ) - a ∈ Icc (2 : ℝ) 3 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
        simp only [hp2]
        rw [f3 _ this]
        push_cast
        ring
      have himg : (fun a : ℝ => x + a * (y - x)) '' Icc 0 1 = uIcc x y := by
        have := segment_eq_image' ℝ x y
        rw [segment_eq_uIcc] at this
        rw [this]
        rfl
      rw [← himg, image_image]
      exact image_congr hseg
    rw [e1, e2]
  have hJor : IsJordanCurve J := hJarc ▸ isJordanCurve_arc_union h1arc h2arc hinter
  refine ⟨hJor, ?_⟩
  have hJf : J = f '' Icc 0 3 := by
    rw [← hJarc]
    apply Subset.antisymm
    · refine union_subset ?_ ?_
      · rintro w ⟨a, ha, rfl⟩
        exact ⟨2 * a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩
      · rintro w ⟨a, ha, rfl⟩
        exact ⟨3 - a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, rfl⟩
    · rintro w ⟨a, ha, rfl⟩
      rcases le_or_gt a 2 with h | h
      · left
        refine ⟨a / 2, ⟨by linarith [ha.1], by linarith⟩, ?_⟩
        simp only [hp1]
        congr 1; ring
      · right
        refine ⟨3 - a, ⟨by linarith [ha.2], by linarith⟩, ?_⟩
        simp only [hp2]
        congr 1; ring
  -- the variation of the argument around the curve
  set V : ℂ → ℝ := fun w => turnVar (fun τ => f τ - w) 0 3 with hV
  have hne : ∀ w ∉ J, ∀ τ ∈ Icc (0 : ℝ) 3, f τ ≠ w := fun w hw τ hτ h =>
    hw (hJf ▸ ⟨τ, hτ, h⟩)
  have hJc : IsCompact J := hJf ▸ isCompact_Icc.image_of_continuousOn hfc
  have hVc : ContinuousOn V Jᶜ :=
    continuousOn_turnVar (by norm_num) hfc hJc.isClosed.isOpen_compl hne
  have hVint : ∀ w ∉ J, ∃ n : ℤ, V w = n * (2 * π) := by
    intro w hw
    have hne' : ∀ τ ∈ Icc (0 : ℝ) 3, f τ - w ≠ 0 := fun τ hτ => sub_ne_zero.2 (hne w hw τ hτ)
    obtain ⟨θ, hθ⟩ := N7_4.exists_arg_lift (γ := fun τ => f τ - w) (by norm_num : (0 : ℝ) ≤ 3)
      (hfc.sub continuousOn_const) hne'
    have hV' : V w = θ 3 - θ 0 := turnVar_eq (by norm_num) hne' hθ
    have h0 := hθ.2 0 (left_mem_Icc.2 (by norm_num))
    have h3 := hθ.2 3 (right_mem_Icc.2 (by norm_num))
    have hend' : f 3 - w = f 0 - w := by rw [hf3, hf0]
    simp only at h0 h3
    rw [hend'] at h3
    have hn0 : ((‖f 0 - w‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2
      (norm_ne_zero_iff.2 (hne' 0 (left_mem_Icc.2 (by norm_num))))
    have he : Complex.exp ((θ 3 : ℂ) * I) = Complex.exp ((θ 0 : ℂ) * I) :=
      mul_left_cancel₀ hn0 (h3.symm.trans h0)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [hV']
    linarith
  -- it is constant on connected sets off the curve
  have hVconst : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Jᶜ → ∀ a ∈ S, ∀ b ∈ S, V a = V b := by
    intro S hS hSJ
    have key : ∀ a ∈ S, ∀ b ∈ S, V a ≤ V b → V a = V b := by
      intro a ha b hb hab
      refine hab.eq_or_lt.resolve_right fun hlt => ?_
      obtain ⟨n, hn⟩ := hVint a (hSJ ha)
      obtain ⟨m, hm⟩ := hVint b (hSJ hb)
      have hnm : n < m := by
        have : (n : ℝ) < m := by
          rw [hn, hm] at hlt
          exact lt_of_mul_lt_mul_right hlt (by positivity)
        exact_mod_cast this
      have hstep : V a + π ∈ Icc (V a) (V b) := by
        refine ⟨by linarith [Real.pi_pos], ?_⟩
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 hnm
        rw [hn, hm]
        nlinarith [Real.pi_pos]
      obtain ⟨c, hc, hcV⟩ := hS.intermediate_value ha hb (hVc.mono hSJ) hstep
      obtain ⟨k, hk⟩ := hVint c (hSJ hc)
      rw [hk, hn] at hcV
      have h2 : (2 * k : ℝ) = 2 * n + 1 := by
        have : ((2 * k : ℝ)) * π = (2 * n + 1) * π := by linear_combination hcV
        exact mul_right_cancel₀ Real.pi_pos.ne' this
      have h3 : (2 * k : ℤ) = 2 * n + 1 := by exact_mod_cast h2
      omega
    intro a ha b hb
    rcases le_total (V a) (V b) with h | h
    · exact key a ha b hb h
    · exact (key b hb a ha h).symm
  -- the lower half plane is outside and there the variation vanishes
  have hJim : ∀ w ∈ J, 0 ≤ w.im := by
    rw [hJf]
    rintro w ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ 2 with h | h
    · rcases hτ.1.eq_or_lt with h0 | h0
      · rw [← h0, hf0, ofReal_im]
      rcases h.eq_or_lt with h2 | h2
      · rw [h2, hf2, ofReal_im]
      rcases le_or_gt τ 1 with h1 | h1
      · exact (himA τ ⟨h0, h1⟩).le
      · exact (himB τ ⟨h1.le, h2⟩).le
    · exact (him3 τ ⟨h.le, hτ.2⟩).ge
  set Lo : Set ℂ := {w : ℂ | w.im < 0} with hLo
  have hLoJ : Lo ⊆ Jᶜ := fun w hw h => (hJim w h).not_gt hw
  have hLopre : IsPreconnected Lo := (convex_halfSpace_im_lt 0).isPreconnected
  have hLounb : ¬Bornology.IsBounded Lo := by
    intro h
    obtain ⟨R, hR⟩ := h.exists_norm_le
    have hm : (-((|R| + 1 : ℝ)) * I : ℂ) ∈ Lo := by
      simp only [hLo, mem_setOf_eq, neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
        I_re, mul_zero, add_zero]
      linarith [abs_nonneg R]
    have := hR _ hm
    rw [norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at this
    linarith [le_abs_self R]
  have hLoout : Lo ⊆ jordanOut J :=
    InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected hLopre hLounb
      (Set.subset_compl_iff_disjoint_right.1 hLoJ)
  have hVout : ∀ w ∈ jordanOut J, V w = 0 := by
    obtain ⟨R, hR⟩ := hJc.isBounded.exists_norm_le
    set w0 : ℂ := -((|R| + 1 : ℝ)) * I with hw0
    have hw0n : ‖w0‖ = |R| + 1 := by
      rw [hw0, norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hw0Lo : w0 ∈ Lo := by
      simp only [hLo, mem_setOf_eq, hw0, neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one,
        ofReal_im, I_re, mul_zero, add_zero]
      linarith [abs_nonneg R]
    have hw00 : w0 ≠ 0 := by
      rw [← norm_pos_iff, hw0n]; positivity
    have hV0 : V w0 = 0 := by
      have hsmall : ∀ τ ∈ Icc (0 : ℝ) 3, ‖f τ / w0‖ < 1 := by
        intro τ hτ
        rw [norm_div, hw0n, div_lt_one (by positivity)]
        have := hR _ (hJf ▸ mem_image_of_mem f hτ : f τ ∈ J)
        linarith [le_abs_self R]
      have hslit : ∀ τ ∈ Icc (0 : ℝ) 3, 1 - f τ / w0 ∈ slitPlane := by
        intro τ hτ
        refine Or.inl ?_
        have := (re_le_norm (f τ / w0)).trans_lt (hsmall τ hτ)
        rw [sub_re, one_re]; linarith
      have hθ : N7_4.IsArgLift (fun τ => f τ - w0) 0 3
          (fun τ => arg (-w0) + arg (1 - f τ / w0)) := by
        refine ⟨continuousOn_const.add fun τ hτ => ?_, fun τ hτ => ?_⟩
        · have h1 : ContinuousWithinAt (fun τ => 1 - f τ / w0) (Icc 0 3) τ :=
            continuousWithinAt_const.sub (ContinuousWithinAt.div_const (hfc τ hτ) w0)
          exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
            (f := fun τ => 1 - f τ / w0) (continuousAt_arg (hslit τ hτ)) h1
        · have hfac : f τ - w0 = -w0 * (1 - f τ / w0) := by
            field_simp
            ring
          simp only
          conv_lhs => rw [hfac, ← norm_mul_exp_arg_mul_I (-w0),
            ← norm_mul_exp_arg_mul_I (1 - f τ / w0)]
          rw [hfac, norm_mul]
          push_cast
          rw [add_mul, Complex.exp_add]
          ring
      have hne' : ∀ τ ∈ Icc (0 : ℝ) 3, f τ - w0 ≠ 0 := fun τ hτ =>
        sub_ne_zero.2 (hne w0 (hLoJ hw0Lo) τ hτ)
      have : V w0 = _ := turnVar_eq (by norm_num) hne' hθ
      rw [this, hf3, hf0]
      ring
    intro w hw
    rw [← hV0]
    exact hVconst _ (InteractingSLE.WangWu.isPreconnected_jordanOut hJor)
      (InteractingSLE.WangWu.jordanOut_subset_compl J) w hw w0 (hLoout hw0Lo)
  have hVcases : ∀ w ∉ J, V w ≠ 0 → w ∈ jordanIn J := by
    intro w hw h
    have : w ∈ jordanIn J ∪ jordanOut J :=
      InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut J ▸ hw
    exact this.resolve_right fun h' => h (hVout w h')
  -- the jump across the real segment
  set cm : ℝ := (x + y) / 2 with hcm
  have hf52 : f (5 / 2) = (cm : ℂ) := by
    rw [f3 _ ⟨by norm_num, by norm_num⟩, hcm]
    push_cast
    ring
  have J1 : Tendsto (fun η : ℝ => V (cm - σ * η * I) - V (cm + σ * η * I)) (𝓝[>] 0)
      (𝓝 (2 * π)) := by
    have hfre : ∀ τ ∈ Icc (2 : ℝ) 3, (f τ).re = y + (τ - 2) * (x - y) := by
      intro τ h
      rw [f3 τ h]
      simp
    have hfr : ∀ τ ∈ Icc (2 : ℝ) 3, f τ = (((f τ).re : ℝ) : ℂ) := fun τ h =>
      Complex.ext rfl (by rw [him3 τ h, ofReal_im])
    set G : ℂ → ℂ := fun w => -(σ : ℂ) * w with hG
    set K : ℂ → ℂ → ℝ := fun _ _ => if σ = 1 then π else 0 with hK
    set c : ℝ := -σ * cm with hc
    set yf : ℝ → ℝ := fun τ => -σ * (y + (τ - 2) * (x - y)) with hyf
    have hy1 : c - yf (9 / 4) = σ * (y - x) / 4 := by simp only [hc, hyf, hcm]; ring
    have hy2 : yf (11 / 4) - c = σ * (y - x) / 4 := by simp only [hc, hyf, hcm]; ring
    set r : ℝ := σ * (y - x) with hr
    have hPL : PairLift (ball (c : ℂ) r) G K := by
      have hKc : ContinuousOn (Function.uncurry K)
          {z : ℂ × ℂ | z.1 ∈ ball (c : ℂ) r ∧ z.2 ∈ ball (c : ℂ) r ∧ z.1 ≠ z.2} := by
        show ContinuousOn (fun _ : ℂ × ℂ => if σ = 1 then π else 0) _
        exact continuousOn_const
      refine ⟨hKc, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
      have hq : (G w - G z) / (w - z) = -(σ : ℂ) := by
        rw [hG]
        field_simp [sub_ne_zero.2 hzw.symm]
        ring
      rw [hq]
      rcases hσ with h | h
      · simp only [hK, h, if_true]
        refine ⟨by norm_num, ?_⟩
        simp [cis, exp_pi_mul_I]
      · have h1 : σ ≠ 1 := by rw [h]; norm_num
        simp only [hK, if_neg h1]
        refine ⟨by rw [h]; norm_num, ?_⟩
        rw [h]
        simp [cis]
    have hmem : ∀ τ ∈ Icc (9 / 4 : ℝ) (11 / 4), yf τ ∈ Icc (yf (9 / 4)) (yf (11 / 4)) := by
      intro τ h
      have hmon : ∀ a b : ℝ, a ≤ b → yf a ≤ yf b := by
        intro a b hab
        have : yf b - yf a = (b - a) * r := by simp only [hyf, hr]; ring
        nlinarith [mul_nonneg (sub_nonneg.2 hab) hxy.le]
      exact ⟨hmon _ _ h.1, hmon _ _ h.2⟩
    have hGc : G c = (cm : ℂ) := by
      simp only [hG, hc]
      push_cast
      have : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
      linear_combination (cm : ℂ) * this
    have key := turnVar_jump (f := f) (a := 0) (p := 9 / 4) (q := 11 / 4) (b := 3) (G := G)
      (K := K) (c := c) (x1 := yf (9 / 4)) (x2 := yf (11 / 4)) (r := r) (p' := 9 / 4)
      (q' := 11 / 4) (ρ := id) (y := yf) (by norm_num) (by norm_num) (by norm_num) hfc hxy hPL
      (by simp only [hG]; fun_prop)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) continuousOn_id rfl rfl
      (mapsTo_id _) (by simp only [hyf]; fun_prop) rfl rfl
      (by
        intro τ h
        have h' := hmem τ h
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩)
      (by
        intro τ h
        have h' : τ ∈ Icc (2 : ℝ) 3 := ⟨by linarith [h.1], by linarith [h.2]⟩
        have hs2 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
        simp only [id_eq, hG, hyf]
        rw [hfr τ h', hfre τ h']
        push_cast
        linear_combination (-((y : ℂ) + ((τ : ℂ) - 2) * ((x : ℂ) - y))) * hs2)
      (by
        intro τ hτ h
        rw [hGc, ← hf52] at h
        rcases hτ with hτ | hτ
        · have := hinj3 τ ⟨hτ.1, by linarith [hτ.2]⟩ (5 / 2) ⟨by norm_num, by norm_num⟩ h
          linarith [hτ.2]
        · rcases hτ.2.eq_or_lt with h3 | h3
          · rw [h3, hf3, ← hf0] at h
            have := hinj3 0 ⟨le_rfl, by norm_num⟩ (5 / 2) ⟨by norm_num, by norm_num⟩ h
            linarith
          · have := hinj3 τ ⟨by linarith [hτ.1], h3⟩ (5 / 2) ⟨by norm_num, by norm_num⟩ h
            linarith [hτ.1])
    refine key.congr fun η => ?_
    have hs2 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
    have g1 : G (c + η * I) = cm - σ * η * I := by
      simp only [hG, hc]
      push_cast
      linear_combination (cm : ℂ) * hs2
    have g2 : G (c - η * I) = cm + σ * η * I := by
      simp only [hG, hc]
      push_cast
      linear_combination (cm : ℂ) * hs2
    rw [g1, g2]
  -- points near the middle of the segment are off the curve
  have hcmA : (cm : ℂ) ∉ arc p1 := by
    rintro ⟨a, ha, h⟩
    have h' : f (2 * a) = f (5 / 2) := by rw [hf52]; exact h
    have := hinj3 (2 * a) ⟨by linarith [ha.1], by linarith [ha.2]⟩ (5 / 2)
      ⟨by norm_num, by norm_num⟩ h'
    linarith [ha.2]
  have hVin : ∀ w ∈ jordanIn J, V w = -σ * (2 * π) := by
    have hnear : ∀ᶠ η : ℝ in 𝓝[>] 0, (cm : ℂ) + η * I ∉ J := by
      have hcl : IsClosed (arc p1) := (isCompact_Icc.image_of_continuousOn h1arc.1).isClosed
      have h1 : ∀ᶠ η : ℝ in 𝓝 0, (cm : ℂ) + η * I ∉ arc p1 := by
        have : ContinuousAt (fun η : ℝ => (cm : ℂ) + η * I) 0 := by fun_prop
        exact this.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds (by simpa using hcmA))
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with η h1 h2
      rw [← hJarc]
      rintro (h | h)
      · exact h1 h
      · have hpos : (0 : ℝ) < η := h2
        obtain ⟨a, ha, he⟩ := h
        have := him3 (3 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
        change (p2 a).im = 0 at this
        rw [he] at this
        simp at this
        linarith
    have hlow : ∀ η : ℝ, 0 < η → (cm : ℂ) - η * I ∈ Lo := fun η hη => by
      simp [hLo, hη]
    obtain ⟨η1, hη1J, hη1V, hη1⟩ : ∃ η : ℝ, (cm : ℂ) + η * I ∉ J ∧
        V (cm + η * I) = -σ * (2 * π) ∧ 0 < η := by
      -- the variation above the segment tends to the value forced by the jump
      have hlim : Tendsto (fun η : ℝ => V (cm + η * I)) (𝓝[>] 0) (𝓝 (-σ * (2 * π))) := by
        rcases hσ with h | h
        · have : (fun η : ℝ => V (cm + η * I)) =ᶠ[𝓝[>] 0]
              fun η => -(V (cm - σ * η * I) - V (cm + σ * η * I)) := by
            filter_upwards [self_mem_nhdsWithin] with η hη
            have h0 := hVout _ (hLoout (hlow η hη))
            simp only [h, ofReal_one, one_mul]
            rw [h0]; ring
          have h' : -σ * (2 * π) = -(2 * π) := by rw [h]; ring
          rw [h']
          exact J1.neg.congr' this.symm
        · have : (fun η : ℝ => V (cm + η * I)) =ᶠ[𝓝[>] 0]
              fun η => V (cm - σ * η * I) - V (cm + σ * η * I) := by
            filter_upwards [self_mem_nhdsWithin] with η hη
            have h0 := hVout _ (hLoout (hlow η hη))
            have e1 : (cm : ℂ) - (σ : ℂ) * η * I = cm + η * I := by rw [h]; push_cast; ring
            have e2 : (cm : ℂ) + (σ : ℂ) * η * I = cm - η * I := by rw [h]; push_cast; ring
            rw [e1, e2, h0, sub_zero]
          have h' : -σ * (2 * π) = 2 * π := by rw [h]; ring
          rw [h']
          exact J1.congr' this.symm
      have h2π : -σ * (2 * π) ≠ 0 := by
        rcases hσ with h | h <;> rw [h] <;> simp [Real.pi_ne_zero]
      have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, dist (V (cm + η * I)) (-σ * (2 * π)) < π :=
        hlim (ball_mem_nhds _ Real.pi_pos)
      obtain ⟨η, h1, h2, h3⟩ := (hnear.and (hev.and self_mem_nhdsWithin)).exists
      refine ⟨η, h1, ?_, h3⟩
      obtain ⟨n, hn⟩ := hVint _ h1
      obtain ⟨m, hm⟩ : ∃ m : ℤ, -σ * (2 * π) = m * (2 * π) := by
        rcases hσ with h | h
        · exact ⟨-1, by rw [h]; simp⟩
        · exact ⟨1, by rw [h]; simp⟩
      have hnm : n = m := by
        rw [hn, hm, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          at h2
        have h4 : |(n : ℝ) - m| < 1 := by
          have h5 : |(n : ℝ) - m| * (2 * π) < 1 * (2 * π) := by linarith [Real.pi_pos]
          exact lt_of_mul_lt_mul_right h5 (by positivity)
        have h6 : |n - m| < 1 := by exact_mod_cast h4
        have := abs_lt.1 h6
        omega
      rw [hn, hnm, hm]
    have hin : (cm : ℂ) + η1 * I ∈ jordanIn J := by
      refine hVcases _ hη1J ?_
      rw [hη1V]
      rcases hσ with h | h <;> rw [h] <;> simp [Real.pi_ne_zero]
    intro w hw
    rw [← hη1V]
    exact hVconst _ (InteractingSLE.WangWu.isPreconnected_jordanIn hJor)
      (InteractingSLE.WangWu.jordanIn_subset_compl J) w hw _ hin
  -- the jump across the first path
  set c : ℝ := (F (A u')).re with hc
  have hu' : u' ∈ Icc (u' - d) (u' + d) := ⟨by linarith, by linarith⟩
  have hFc : F (A u') = (c : ℂ) := Complex.ext rfl (by rw [him u' hu', ofReal_im])
  have hsymm : F.symm (c : ℂ) = A u' := by rw [← hFc, F.symm_apply_apply]
  have hu's : u' ∈ Icc 0 s := ⟨by linarith, by linarith⟩
  have hfu' : f (u' / s) = A u' := by
    rw [f1 _ ((div_le_one hs).2 hu's.2), div_mul_cancel₀ _ hs.ne']
  have hsub : Icc (u' - d) (u' + d) ⊆ Icc 0 s := Icc_subset_Icc hd0.le hds.le
  set p : ℝ := (u' - d) / s with hp
  set q : ℝ := (u' + d) / s with hq
  have hp0 : 0 < p := div_pos hd0 hs
  have hq1 : q < 1 := (div_lt_one hs).2 hds
  have hpu : p < u' / s := div_lt_div_of_pos_right (by linarith) hs
  have huq : u' / s < q := div_lt_div_of_pos_right (by linarith) hs
  have hout : ∀ τ ∈ Icc (0 : ℝ) p ∪ Icc q 3, f τ ≠ A u' := by
    intro τ hτ h
    rw [← hfu'] at h
    have hm : u' / s ∈ Ico (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
    rcases hτ with hτ | hτ
    · have := hinj3 τ ⟨hτ.1, by linarith [hτ.2]⟩ _ hm h
      linarith [hτ.2]
    · rcases hτ.2.eq_or_lt with h3 | h3
      · rw [h3, hf3, ← hf0] at h
        have := hinj3 0 ⟨le_rfl, by norm_num⟩ _ hm h
        linarith
      · have := hinj3 τ ⟨by linarith [hτ.1], h3⟩ _ hm h
        linarith [hτ.1]
  set yf : ℝ → ℝ := fun u => (F (A u)).re with hyf
  have hyc : ContinuousOn yf (Icc (u' - d) (u' + d)) :=
    continuous_re.comp_continuousOn (F.continuous.comp_continuousOn (hA.mono hsub))
  have hy1 : yf (u' - d) < c := hmono (left_mem_Icc.2 (by linarith)) hu' (by linarith)
  have hy2 : c < yf (u' + d) := hmono hu' (right_mem_Icc.2 (by linarith)) (by linarith)
  set r : ℝ := max (c - yf (u' - d)) (yf (u' + d) - c) + 1 with hr
  have hr1 : c - yf (u' - d) < r := (le_max_left _ _).trans_lt (lt_add_one _)
  have hr2 : yf (u' + d) - c < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have hr0 : 0 < r := by linarith
  set K : ℂ → ℂ → ℝ := fun z w => -L (F.symm z) (F.symm w) with hK
  have hPL : PairLift (ball (c : ℂ) r) F.symm K := by
    refine ⟨?_, fun z _ w _ hzw => ?_⟩
    · refine (ContinuousOn.comp (g := Function.uncurry L)
        (f := fun z : ℂ × ℂ => (F.symm z.1, F.symm z.2)) hF.1
        ((F.symm.continuous.comp continuous_fst).prodMk
          (F.symm.continuous.comp continuous_snd)).continuousOn ?_).neg
      intro z hz
      exact ⟨mem_univ _, mem_univ _, F.symm.injective.ne hz.2.2⟩
    · have h := hF.2 (F.symm z) (mem_univ _) (F.symm w) (mem_univ _) (F.symm.injective.ne hzw)
      refine ⟨?_, by simp only [hK, h.2]⟩
      have h1 := h.1
      rw [F.apply_symm_apply, F.apply_symm_apply] at h1
      have hinv : (F.symm w - F.symm z) / (w - z) =
          ((w - z) / (F.symm w - F.symm z))⁻¹ := (inv_div _ _).symm
      refine ⟨by rw [hinv]; exact inv_ne_zero h1.1, ?_⟩
      have h2 := h1.2
      rw [hinv, norm_inv]
      conv_lhs => rw [h2]
      rw [mul_inv]
      simp only [hK, cis, ofReal_inv, ofReal_neg, neg_mul, Complex.exp_neg]
  have J2 : Tendsto (fun η : ℝ => V (F.symm (c + η * I)) - V (F.symm (c - η * I))) (𝓝[>] 0)
      (𝓝 (2 * π)) := by
    have hdiv : ∀ u : ℝ, u / s * s = u := fun u => div_mul_cancel₀ _ hs.ne'
    refine turnVar_jump (f := f) (a := 0) (p := p) (q := q) (b := 3) (G := F.symm)
      (K := K) (c := c) (x1 := yf (u' - d)) (x2 := yf (u' + d)) (r := r) (p' := u' - d)
      (q' := u' + d) (ρ := fun u => u / s) (y := yf) hp0.le (hpu.trans huq).le (by linarith) hfc hr0
      hPL F.symm.continuous.continuousAt ⟨by linarith, hy1⟩ ⟨hy2, by linarith⟩ (by linarith)
      (by fun_prop) rfl rfl ?_ hyc rfl rfl ?_ ?_ ?_
    · exact fun u h => ⟨div_le_div_of_nonneg_right h.1 hs.le,
        div_le_div_of_nonneg_right h.2 hs.le⟩
    · intro u h
      have l : yf (u' - d) ≤ yf u := hmono.monotoneOn (left_mem_Icc.2 (by linarith)) h h.1
      have g : yf u ≤ yf (u' + d) := hmono.monotoneOn h (right_mem_Icc.2 (by linarith)) h.2
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · intro u h
      have h1 : u / s ≤ 1 := (div_le_one hs).2 (hsub h).2
      rw [f1 _ h1, hdiv]
      have : F (A u) = (yf u : ℂ) := Complex.ext rfl (by rw [him u h, ofReal_im])
      rw [← this, F.symm_apply_apply]
    · rw [hsymm]; exact hout
  -- conclusion
  have hnear : ∀ᶠ η : ℝ in 𝓝[>] 0, F.symm (c + η * I) ∉ J ∧ F.symm (c - η * I) ∉ J := by
    have hcl : IsClosed (f '' (Icc 0 p ∪ Icc q 3)) := by
      refine ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hfc.mono ?_)).isClosed
      exact union_subset (Icc_subset_Icc_right (by linarith))
        (Icc_subset_Icc_left (by linarith))
    have hmem : A u' ∉ f '' (Icc 0 p ∪ Icc q 3) := fun ⟨τ, hτ, h⟩ => hout τ hτ h
    have key : ∀ e : ℝ → ℂ, Continuous e → e 0 = c → (∀ η, 0 < η → (e η).im ≠ 0) →
        ∀ᶠ η : ℝ in 𝓝[>] 0, F.symm (e η) ∉ J := by
      intro e he he0 heim
      have h1 : ∀ᶠ η : ℝ in 𝓝 0, F.symm (e η) ∉ f '' (Icc 0 p ∪ Icc q 3) := by
        have : ContinuousAt (fun η => F.symm (e η)) 0 := (F.symm.continuous.comp he).continuousAt
        refine this.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ?_)
        show F.symm (e 0) ∈ (f '' (Icc 0 p ∪ Icc q 3))ᶜ
        rw [he0, hsymm]
        exact hmem
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with η h1 h2
      rw [hJf]
      rintro ⟨τ, hτ, h⟩
      rcases le_or_gt τ p with hp' | hp'
      · exact h1 ⟨τ, Or.inl ⟨hτ.1, hp'⟩, h⟩
      rcases le_or_gt q τ with hq' | hq'
      · exact h1 ⟨τ, Or.inr ⟨hq', hτ.2⟩, h⟩
      have hτ1 : τ ≤ 1 := by linarith
      rw [f1 τ hτ1] at h
      have hmem' : τ * s ∈ Icc (u' - d) (u' + d) :=
        ⟨((div_lt_iff₀ hs).1 hp').le, ((lt_div_iff₀ hs).1 hq').le⟩
      have h0 := him _ hmem'
      rw [h, F.apply_symm_apply] at h0
      exact heim η h2 h0
    refine (key _ (by fun_prop) (by simp) fun η hη => ?_).and
      (key _ (by fun_prop) (by simp) fun η hη => ?_)
    · simp [hη.ne']
    · simp [hη.ne']
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      dist (V (F.symm (c + η * I)) - V (F.symm (c - η * I))) (2 * π) < π :=
    J2 (ball_mem_nhds _ Real.pi_pos)
  filter_upwards [hnear, hev] with η h1 h2
  rw [hFc]
  have hval : ∀ w ∉ J, V w = 0 ∨ V w = -σ * (2 * π) := by
    intro w hw
    by_cases h : V w = 0
    · exact Or.inl h
    · exact Or.inr (hVin w (hVcases w hw h))
  rw [Real.dist_eq, abs_lt] at h2
  have h2π : -σ * (2 * π) ≠ 0 := by
    rcases hσ with h | h <;> rw [h] <;> simp [Real.pi_ne_zero]
  rcases hσ with h | h
  · have e : (c : ℂ) - (σ : ℂ) * η * I = c - η * I := by rw [h]; push_cast; ring
    rw [e]
    refine hVcases _ h1.2 fun h0 => ?_
    rcases hval _ h1.1 with h3 | h3
    · rw [h3, h0] at h2; linarith [h2.1, Real.pi_pos]
    · rw [h3, h0, h] at h2; linarith [h2.1, Real.pi_pos]
  · have e : (c : ℂ) - (σ : ℂ) * η * I = c + η * I := by rw [h]; push_cast; ring
    rw [e]
    refine hVcases _ h1.1 fun h0 => ?_
    rcases hval _ h1.2 with h3 | h3
    · rw [h3, h0] at h2; linarith [h2.1, Real.pi_pos]
    · rw [h3, h0, h] at h2; linarith [h2.1, Real.pi_pos]

end IGBlueprint.Lib.N27_3
