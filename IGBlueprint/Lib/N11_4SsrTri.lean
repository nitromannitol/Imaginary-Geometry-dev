import IGBlueprint.Lib.N11_4SsrCyc

/-! # Node 11.4, `RimStep`, file 2: three points

`turns`: a conformal map `T` of a connected open part `W` of the upper half-plane into the upper half-plane, with real germs at the real points `P i`, gives numbers `K i` with
`K i = K j` if the order of `P i < P j` is kept and `K j = K i + 2π` if it is reversed. `no_swap`: so if the order of two points is reversed, the order of either with a third
point is not kept on both sides. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N11_4Ssr

/-- Near the real point `v` the map `T` on `W` is a real germ. -/
def Edge (W : Set ℂ) (T : ℂ → ℂ) (v v' : ℝ) : Prop := ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (v : ℂ) r) ∧
  (∀ z ∈ ball (v : ℂ) r, 0 < z.im → z ∈ W ∧ T z = g z) ∧ g v = v' ∧ ∃ c : ℝ, 0 < c ∧ deriv g v = c

variable {W : Set ℂ} {T : ℂ → ℂ}

theorem up_mem {v v' : ℝ} (h : Edge W T v v') : ∃ r > 0, ∀ t ∈ Ioc (0 : ℝ) 1, (v : ℂ) + (t * r : ℝ) * I ∈ W := by
  obtain ⟨r, hr, g, -, hW, -⟩ := h
  refine ⟨r / 2, half_pos hr, fun t ht => (hW _ ?_ ?_).1⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (mul_nonneg ht.1.le (half_pos hr).le)]
    nlinarith [ht.1, ht.2]
  · simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
    exact mul_pos ht.1 (half_pos hr)

/-- Two real points are joined in `W`. -/
theorem join_two (hW : IsOpen W) (hc : IsPreconnected W) {a a' b b' : ℝ} (ha : Edge W T a a') (hb : Edge W T b b') :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ W := by
  obtain ⟨r, hr, h1⟩ := up_mem ha
  obtain ⟨s, hs, h2⟩ := up_mem hb
  have m1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have pc : IsPathConnected W := hW.isConnected_iff_isPathConnected.1 ⟨⟨_, h1 1 m1⟩, hc⟩
  obtain ⟨p, hp⟩ := pc.joinedIn _ (h1 1 m1) _ (h2 1 m1)
  set γ : ℝ → ℂ := fun t => if t ≤ 1 / 3 then (a : ℂ) + ((3 * t) * r : ℝ) * I else if t ≤ 2 / 3 then p.extend (3 * t - 1) else (b : ℂ) + ((3 * (1 - t)) * s : ℝ) * I with hγ
  refine ⟨γ, ?_, ?_, ?_, fun t ht => ?_⟩
  · refine Continuous.if_le (by fun_prop) (Continuous.if_le (p.continuous_extend.comp (by fun_prop)) (by fun_prop) continuous_id continuous_const ?_) continuous_id continuous_const ?_
    · intro t ht
      have ht : t = 2 / 3 := ht
      subst ht
      rw [show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num, p.extend_one]; norm_num
    · intro t ht
      have ht : t = 1 / 3 := ht
      subst ht
      rw [ite_eq_left (by norm_num), show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, p.extend_zero]; norm_num
  · simp [hγ]
  · simp only [hγ]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; simp
  · simp only [hγ]
    split_ifs with h3 h4
    · exact h1 _ ⟨by linarith [ht.1], by linarith⟩
    · rw [Path.extend_apply _ ⟨by linarith [not_le.1 h3], by linarith⟩]; exact hp _
    · exact h2 _ ⟨by linarith [ht.2], by linarith [not_le.1 h4]⟩

/-- Three real points on one path. -/
theorem join_three (hW : IsOpen W) (hc : IsPreconnected W) {P P' : Fin 3 → ℝ} (h : ∀ i, Edge W T (P i) (P' i)) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ (∀ i : Fin 3, γ (i : ℕ) = P i) ∧ (∀ t, γ t ∈ W ∪ range fun i => (P i : ℂ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, (∀ i : Fin 3, t ≠ (i : ℕ)) → γ t ∈ W := by
  obtain ⟨γ₁, c1, a1, b1, d1⟩ := join_two hW hc (h 0) (h 1)
  obtain ⟨γ₂, c2, a2, b2, d2⟩ := join_two hW hc (h 1) (h 2)
  set γ : ℝ → ℂ := fun t => if t ≤ 1 then γ₁ (max t 0) else γ₂ (min (t - 1) 1) with hγ
  have g0 : ∀ t ≤ 0, γ t = P 0 := fun t ht => by
    simp only [hγ]; rw [ite_eq_left (ht.trans zero_le_one), max_eq_right ht, a1]
  have g1 : γ 1 = P 1 := by simp only [hγ]; rw [ite_eq_left le_rfl, max_eq_left zero_le_one, b1]
  have g2 : ∀ t, 2 ≤ t → γ t = P 2 := fun t ht => by
    simp only [hγ]; rw [ite_eq_right (by linarith), min_eq_right (by linarith), b2]
  have gW : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → γ t ∈ W := fun t ht hne => by
    simp only [hγ]
    split_ifs with h3
    · rw [max_eq_left ht.1.le]; exact d1 t ⟨ht.1, lt_of_le_of_ne h3 hne⟩
    · rw [min_eq_left (by linarith [ht.2])]; exact d2 _ ⟨by linarith [not_le.1 h3], by linarith [ht.2]⟩
  refine ⟨γ, ?_, fun i => ?_, fun t => ?_, fun t ht hne => ?_⟩
  · refine Continuous.if_le (c1.comp (by fun_prop)) (c2.comp (by fun_prop)) continuous_id continuous_const ?_
    intro t ht
    have ht : t = 1 := ht
    subst ht
    rw [max_eq_left zero_le_one, b1, sub_self, min_eq_left zero_le_one, a2]
  · fin_cases i
    · simpa using g0 0 le_rfl
    · simpa using g1
    · simpa using g2 2 le_rfl
  · by_cases h0 : t ≤ 0
    · exact Or.inr ⟨0, (g0 t h0).symm⟩
    by_cases h2 : 2 ≤ t
    · exact Or.inr ⟨2, (g2 t h2).symm⟩
    by_cases h1 : t = 1
    · exact Or.inr ⟨1, by rw [h1, g1]⟩
    · exact Or.inl (gW t ⟨not_le.1 h0, not_le.1 h2⟩ h1)
  · have n0 := hne 0; have n1 := hne 1; have n2 := hne 2
    simp at n0 n1 n2
    exact gW t ⟨lt_of_le_of_ne ht.1 (Ne.symm n0), lt_of_le_of_ne ht.2 n2⟩ n1

/-- **The turns at three points.** -/
theorem turns (hW : IsOpen W) (hc : IsPreconnected W) (hu : ∀ z ∈ W, 0 < z.im) (hd : DifferentiableOn ℂ T W) (hi : InjOn T W) (hm : ∀ z ∈ W, 0 < (T z).im)
    {P P' : Fin 3 → ℝ} (hP : Function.Injective P) (hP' : Function.Injective P') (h : ∀ i, Edge W T (P i) (P' i)) :
    ∃ K : Fin 3 → ℝ, ∀ i j, P i < P j → (P' i < P' j → K i = K j) ∧ (P' j < P' i → K j = K i + 2 * π) := by
  classical
  obtain ⟨γ, cγ, eγ, mγ, wγ⟩ := join_three hW hc h
  choose r hr g hg hgW hgv c hc0 hcd using h
  set X : Set ℂ := W ∪ range fun i => (P i : ℂ) with hX
  set S : ℂ → ℂ := fun z => if k : ∃ i, z = P i then P' k.choose else T z with hS
  set D : ℂ → ℂ := fun z => if k : ∃ i, z = P i then c k.choose else deriv T z with hD
  have inj' : ∀ {i j}, (P i : ℂ) = P j → i = j := fun e => hP (ofReal_injective e)
  have key : ∀ i, ∀ k : ∃ j, (P i : ℂ) = P j, k.choose = i := fun i k => (inj' k.choose_spec).symm
  have S1 : ∀ i, S (P i) = P' i := fun i => by
    simp only [hS]; rw [dite_eq_left ⟨i, rfl⟩, key i]
  have D1 : ∀ i, D (P i) = c i := fun i => by
    simp only [hD]; rw [dite_eq_left ⟨i, rfl⟩, key i]
  have nr : ∀ z ∈ W, ¬∃ i, z = P i := fun z hz => by
    rintro ⟨i, rfl⟩; have := hu _ hz; simp at this
  have S2 : ∀ z ∈ W, S z = T z := fun z hz => by simp only [hS]; rw [dite_eq_right (nr z hz)]
  have D2 : ∀ z ∈ W, D z = deriv T z := fun z hz => by simp only [hD]; rw [dite_eq_right (nr z hz)]
  have sl : Slope X S D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro z (hz | ⟨i, rfl⟩)
      · obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_iff.1 hW z hz
        exact ⟨ρ, hρ, T, hd.mono hs, fun w hw => ⟨S2 w (hs hw.2), D2 w (hs hw.2)⟩⟩
      · obtain ⟨ρ, hρ, hs⟩ : ∃ ρ > 0, ∀ j, j ≠ i → (P j : ℂ) ∉ ball (P i : ℂ) ρ := by
          have : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j, j ≠ i → (P j : ℂ) ∉ ball (P i : ℂ) ρ := by
            rw [eventually_all]
            intro j
            by_cases hj : j = i
            · exact Eventually.of_forall fun _ k => absurd hj k
            · have h1 : 0 < dist (P j : ℂ) (P i) := dist_pos.2 fun e => hj (inj' e)
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with ρ h2 _ h3
              exact absurd (mem_ball.1 h3) (not_lt.2 (le_of_lt h2))
          obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
          exact ⟨ρ, h2, h1⟩
        have b1 : ball (P i : ℂ) (min (r i) ρ) ⊆ ball (P i : ℂ) (r i) := ball_subset_ball (min_le_left _ _)
        refine ⟨min (r i) ρ, lt_min (hr i) hρ, g i, (hg i).mono b1, ?_⟩
        rintro w ⟨hw | ⟨j, rfl⟩, hb⟩
        · obtain ⟨-, e1⟩ := hgW i w (b1 hb) (hu w hw)
          refine ⟨(S2 w hw).trans e1, (D2 w hw).trans (Filter.EventuallyEq.deriv_eq ?_)⟩
          filter_upwards [isOpen_ball.mem_nhds (b1 hb), hW.mem_nhds hw] with y h1 h2 using (hgW i y h1 (hu y h2)).2
        · by_cases hj : j = i
          · subst hj; exact ⟨(S1 j).trans (hgv j).symm, (D1 j).trans (hcd j).symm⟩
          · exact absurd (ball_subset_ball (min_le_right _ _) hb) (hs j hj)
    · rintro z (hz | ⟨i, rfl⟩) w (hw | ⟨j, rfl⟩) e
      · exact hi hz hw (by rwa [S2 z hz, S2 w hw] at e)
      · rw [S2 z hz, S1 j] at e
        have := hm z hz; rw [e] at this; simp at this
      · rw [S2 w hw, S1 i] at e
        have := hm w hw; rw [← e] at this; simp at this
      · rw [S1, S1] at e
        rw [hP' (ofReal_injective e)]
    · rintro z (hz | ⟨i, rfl⟩)
      · rw [D2 z hz]; exact QuantumZipper.CA.deriv_ne_zero_of_injOn hW hd hi hz
      · rw [D1]; exact ofReal_ne_zero.2 (hc0 i).ne'
  obtain ⟨Θ, cΘ, eΘ, sΘ⟩ := exists_turn sl cγ mγ
  have up1 : ∀ t, 0 ≤ (γ t).im := fun t => by
    rcases mγ t with k | ⟨i, k⟩
    · exact (hu _ k).le
    · rw [← k]; simp
  have up2 : ∀ t, 0 ≤ (S (γ t)).im := fun t => by
    rcases mγ t with k | ⟨i, k⟩
    · rw [S2 _ k]; exact (hm _ k).le
    · rw [← k]; simp only; rw [S1]; simp
  have base : ∀ i j : Fin 3, i ≠ j → Θ ((i : ℕ), (j : ℕ)) - Θ ((i : ℕ), (i : ℕ)) = arg ((P' j - P' i : ℝ) : ℂ) - arg ((P j - P i : ℝ) : ℂ) := by
    intro i j hij
    have i2 : ∀ i : Fin 3, ((i : ℕ) : ℝ) ∈ Icc (0 : ℝ) 2 := fun i => ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    have off : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ (i : ℕ) → γ t ≠ γ (i : ℕ) := fun t ht hne e => by
      rw [eγ] at e
      by_cases h1 : ∀ k : Fin 3, t ≠ (k : ℕ)
      · exact nr _ (wγ t ht h1) ⟨i, e⟩
      · push Not at h1
        obtain ⟨k, rfl⟩ := h1
        rw [eγ] at e
        exact hne (by rw [inj' e])
    have go : ∀ S' : Set ℝ, IsPreconnected S' → ((i : ℕ) : ℝ) ∈ closure S' → S' ⊆ Icc 0 2 → ((i : ℕ) : ℝ) ∉ S' → ((j : ℕ) : ℝ) ∈ S' →
        Θ ((i : ℕ), (j : ℕ)) - Θ ((i : ℕ), (i : ℕ)) = arg ((P' j - P' i : ℝ) : ℂ) - arg ((P j - P i : ℝ) : ℂ) := fun S' h1 h2 h3 h4 h5 => by
      have := base_turn cγ mγ sl cΘ eΘ (eγ i) (by rw [eγ, S1]) ⟨c i, hc0 i, by rw [eγ, D1]⟩ h1 h2 (fun t ht => off t (h3 ht) fun e => h4 (e ▸ ht))
        (fun t _ => up1 t) (fun t _ => up2 t) h5
      rw [this, eγ, S1]; push_cast; rfl
    have hne : ((i : ℕ) : ℝ) ≠ (j : ℕ) := fun e => hij (Fin.ext (by exact_mod_cast e))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact go (Ioc (i : ℕ) (j : ℕ)) isPreconnected_Ioc (by rw [closure_Ioc hne]; exact ⟨le_rfl, hlt.le⟩) (fun t ht => ⟨(i2 i).1.trans ht.1.le, ht.2.trans (i2 j).2⟩)
        (fun k => lt_irrefl _ k.1) ⟨hlt, le_rfl⟩
    · exact go (Ico (j : ℕ) (i : ℕ)) isPreconnected_Ico (by rw [closure_Ico hne.symm]; exact ⟨hlt.le, le_rfl⟩) (fun t ht => ⟨(i2 j).1.trans ht.1, ht.2.le.trans (i2 i).2⟩)
        (fun k => lt_irrefl _ k.2) ⟨le_rfl, hlt⟩
  refine ⟨fun i => Θ ((i : ℕ), (i : ℕ)), fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => by rw [e] at hij; exact lt_irrefl _ hij
  have e1 := base i j hne
  have e2 := base j i hne.symm
  rw [arg_pos (sub_pos.2 hij)] at e1
  rw [arg_neg (sub_neg.2 hij), sΘ] at e2
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [arg_pos (sub_pos.2 k)] at e1
    rw [arg_neg (sub_neg.2 k)] at e2
    show Θ _ = Θ _
    linarith
  · rw [arg_neg (sub_neg.2 k)] at e1
    rw [arg_pos (sub_pos.2 k)] at e2
    show Θ _ = Θ _ + _
    linarith

/-- **No two points change their order beside a third one which stays on one side of both.** -/
theorem no_swap (hW : IsOpen W) (hc : IsPreconnected W) (hu : ∀ z ∈ W, 0 < z.im) (hd : DifferentiableOn ℂ T W) (hi : InjOn T W) (hm : ∀ z ∈ W, 0 < (T z).im)
    {a b e a' b' e' : ℝ} (ha : Edge W T a a') (hb : Edge W T b b') (he : Edge W T e e') (hab : a < b) (hba : b' < a')
    (h : (e < a ∧ e' < b') ∨ (b < e ∧ a' < e')) : False := by
  have inj3 : ∀ {x y z : ℝ}, x ≠ y → y ≠ z → x ≠ z → Function.Injective ![x, y, z] := fun h1 h2 h3 i j k => by
    fin_cases i <;> fin_cases j <;> simp_all
  have g1 : a ≠ e ∧ b ≠ e ∧ a' ≠ e' ∧ b' ≠ e' := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k <;> linarith
  obtain ⟨K, hK⟩ := turns hW hc hu hd hi hm (P := ![a, b, e]) (P' := ![a', b', e']) (inj3 hab.ne g1.2.1 g1.1) (inj3 hba.ne' g1.2.2.2 g1.2.2.1)
    (fun i => by fin_cases i <;> assumption)
  have k1 := (hK 0 1 hab).2 hba
  have pp := Real.pi_pos
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have k2 := (hK 2 0 h1).1 (h2.trans hba)
    have k3 := (hK 2 1 (h1.trans hab)).1 h2
    linarith
  · have k2 := (hK 0 2 (hab.trans h1)).1 h2
    have k3 := (hK 1 2 h1).1 (hba.trans h2)
    linarith

end IGBlueprint.Lib.N11_4Ssr
