import IGBlueprint.Lib.N49_3FinDefs

/-!
# Node 49.3: a path cannot separate three points at once

`rootStep`: a connected compact set disjoint from its negative does not surround zero. `threeStep`: if a path separates no two of three
points before the time one, then at the time one two of them are still in the same component. The differences of the winding numbers
of the loop which is closed at the time one cannot all be odd; for a pair with an even difference the square root of
`(z - a) / (z - b)` is a continuous function on the path, its values form a connected set disjoint from its negative, so it has a
logarithm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Pointwise

namespace IGBlueprint.Lib.N49_3Fin

open QuantumZipper.CA.Topo

/-- `z - b` has a logarithm on a ball about zero which does not reach `b`. -/
theorem log_far {Q : Set ℂ} {b : ℂ} (h : ∀ z ∈ Q, ‖z‖ < ‖b‖) : HasLogOn (fun z => z - b) Q := by
  by_cases hb : b = 0
  · refine ⟨fun _ => 0, continuousOn_const, fun z hz => absurd (h z hz) ?_⟩
    rw [hb, norm_zero]; exact not_lt.2 (norm_nonneg _)
  have hs : ∀ z ∈ Q, 1 - z / b ∈ Complex.slitPlane := fun z hz => by
    left
    have h1 : ‖z / b‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hb)).2 (h z hz)
    have h2 := (Complex.re_le_norm (z / b)).trans_lt h1
    simp only [Complex.sub_re, Complex.one_re]; linarith
  refine ⟨fun z => Complex.log (-b) + Complex.log (1 - z / b), ?_, fun z hz => ?_⟩
  · exact continuousOn_const.add (ContinuousOn.clog (by fun_prop) hs)
  · rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hb), Complex.exp_log (Complex.slitPlane_ne_zero (hs z hz))]
    field_simp; ring

theorem rootStep : RootStep := by
  intro Q hQ hpre h0 hdis
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuousOn_const, fun z hz => hz.elim⟩
  set W := connectedComponentIn Qᶜ 0 with hW
  have hWo : IsOpen W := hQ.isClosed.isOpen_compl.connectedComponentIn
  have h0W : (0 : ℂ) ∈ W := mem_connectedComponentIn h0
  by_cases hb : Bornology.IsBounded W
  · exfalso
    obtain ⟨q, hq, hmax⟩ := hQ.exists_isMaxOn hne continuous_norm.continuousOn
    have hq0 : ‖q‖ ≠ 0 := fun h => h0 (norm_eq_zero.1 h ▸ hq)
    have h1 : W ⊆ closedBall 0 ‖q‖ := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      rw [not_le] at hlt
      have h2 : {w : ℂ | ‖q‖ < ‖w‖} ⊆ W := by
        rw [hW, connectedComponentIn_eq hz]
        exact (isPreconnected_setOf_lt_norm ‖q‖).subset_connectedComponentIn hlt fun w hw hwQ =>
          (show ¬ ‖q‖ < ‖w‖ from not_lt.2 (hmax hwQ)) hw
      obtain ⟨R, hR⟩ := (hb.subset h2).subset_closedBall 0
      have h3 : ((|R| + ‖q‖ + 1 : ℝ) : ℂ) ∈ {w : ℂ | ‖q‖ < ‖w‖} := by
        show ‖q‖ < ‖((|R| + ‖q‖ + 1 : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have := abs_nonneg R; linarith
      have h4 := mem_closedBall_zero_iff.1 (hR h3)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
      have := le_abs_self R
      have := norm_nonneg q
      linarith
    have h2 : W ⊆ ball 0 ‖q‖ := by
      rw [← interior_closedBall _ hq0]; exact interior_maximal h1 hWo
    have h3 : Disjoint W (-Q) := by
      rw [Set.disjoint_left]
      intro z hz hzQ
      have h4 : -Q ⊆ W := by
        rw [hW, connectedComponentIn_eq hz]
        refine IsPreconnected.subset_connectedComponentIn ?_ hzQ fun w hw hwQ => Set.disjoint_left.1 hdis hwQ hw
        rw [← Set.image_neg_eq_neg]; exact hpre.image _ continuous_neg.continuousOn
      have h5 : -q ∈ W := h4 (by simpa using hq)
      have h6 := mem_ball_zero_iff.1 (h2 h5)
      rw [norm_neg] at h6
      exact lt_irrefl _ h6
    have h4 : -W ⊆ W := by
      refine IsPreconnected.subset_connectedComponentIn ?_ (by simpa using h0W) fun w hw hwQ => ?_
      · rw [← Set.image_neg_eq_neg]; exact isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
      · exact Set.disjoint_left.1 h3 hw (by simpa using hwQ)
    have h5 : -W = W := h4.antisymm fun z hz => by
      have := h4 (show -z ∈ -W by simpa using hz)
      simpa using this
    have h6 : frontier W ⊆ Q := frontier_connectedComponentIn_compl_subset hQ.isClosed 0
    have h7 : frontier W = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      refine Set.disjoint_left.1 hdis (h6 hz) ?_
      have h8 : -z ∈ frontier W := by
        have h9 : frontier (-W) = -frontier W := ((Homeomorph.neg ℂ).preimage_frontier W).symm
        rw [h5] at h9
        rw [h9]; simpa using hz
      exact h6 h8
    have h8 : W = univ := (isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h7)).resolve_left (nonempty_iff_ne_empty.1 ⟨0, h0W⟩)
    rw [h8] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  · obtain ⟨R, hR⟩ := hQ.isBounded.subset_ball 0
    set b : ℂ := ((|R| + 1 : ℝ) : ℂ) with hbdef
    have hbn : ‖b‖ = |R| + 1 := by rw [hbdef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbR : R < ‖b‖ := by rw [hbn]; have := le_abs_self R; linarith
    have h1 : W ⊆ connectedComponentIn Qᶜ b := subset_connectedComponentIn_compl_of_unbounded hR isPreconnected_connectedComponentIn hb
      (Set.disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz) hbR
    have hbQ : b ∉ Q := fun h => absurd (mem_ball_zero_iff.1 (hR h)) (not_lt.2 hbR.le)
    have h2 : b ∈ connectedComponentIn Qᶜ 0 := by
      rw [← connectedComponentIn_eq (h1 h0W)]; exact mem_connectedComponentIn hbQ
    obtain ⟨L, hL, hL'⟩ := hasLogOn_of_not_separates hQ h2
    obtain ⟨M, hM, hM'⟩ := log_far (Q := Q) (b := b) fun z hz => (mem_ball_zero_iff.1 (hR hz)).trans hbR
    refine ⟨fun z => L z + M z, hL.add hM, fun z hz => ?_⟩
    have h3 : z - b ≠ 0 := sub_ne_zero.2 fun h => hbQ (h ▸ hz)
    rw [Complex.exp_add, hL' z hz, hM' z hz]
    show (z - 0) / (z - b) * (z - b) = z
    rw [div_mul_cancel₀ _ h3, sub_zero]

/-! ### Logarithms along a path -/

theorem exists_lift {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ θ : ℝ → ℂ, Continuous θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = γ t := by
  obtain ⟨L, hL⟩ := exists_lift_exp ⟨fun t : unitInterval => γ t, hγ.comp_continuous continuous_subtype_val fun t => t.2⟩
    fun t => h0 t t.2
  refine ⟨fun t => L (projIcc 0 1 zero_le_one t), L.continuous.comp continuous_projIcc, fun t ht => ?_⟩
  have := hL ⟨t, ht⟩
  show Complex.exp (L (projIcc 0 1 zero_le_one t)) = γ t
  rw [projIcc_of_mem zero_le_one ht]; exact this

/-- Two continuous logarithms differ by a constant. -/
theorem lift_const {θ θ' : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hθ : ContinuousOn θ (Icc 0 s)) (hθ' : ContinuousOn θ' (Icc 0 s))
    (h : ∀ t ∈ Icc 0 s, Complex.exp (θ t) = Complex.exp (θ' t)) {t : ℝ} (ht : t ∈ Icc 0 s) : θ' t - θ t = θ' 0 - θ 0 := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [le_antisymm (ht.2.trans h0.symm.le) ht.1]
  have hm : ∀ r : unitInterval, s * (r : ℝ) ∈ Icc 0 s := fun r => ⟨mul_nonneg hs r.2.1, mul_le_of_le_one_right hs r.2.2⟩
  have hc : Continuous fun r : unitInterval => s * (r : ℝ) := by fun_prop
  have h1 := lift_sub_eq_sub_zero ⟨fun r => Complex.exp (θ (s * r)), Complex.continuous_exp.comp (hθ.comp_continuous hc hm)⟩
    (fun _ => Complex.exp_ne_zero _) (hθ.comp_continuous hc hm) (hθ'.comp_continuous hc hm) (fun _ => rfl)
    (fun r => (h _ (hm r)).symm) ⟨t / s, div_nonneg ht.1 hs, (div_le_one h0).2 ht.2⟩
  have h2 : s * (t / s) = t := mul_div_cancel₀ _ h0.ne'
  simpa [h2] using h1

/-- A function on the clock which depends only on the point of the path is a continuous function on the path. -/
theorem descend {γ h : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' → h t = h t') :
    ∃ g : ℂ → ℂ, ContinuousOn g (γ '' Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, g (γ t) = h t := by
  classical
  let g : ℂ → ℂ := fun z => if hz : z ∈ γ '' Icc 0 1 then h hz.choose else 0
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, g (γ t) = h t := fun t ht => by
    have hz : γ t ∈ γ '' Icc 0 1 := ⟨t, ht, rfl⟩
    show (if hz : γ t ∈ γ '' Icc 0 1 then h hz.choose else 0) = h t
    rw [dite_eq_left hz]
    exact hd _ hz.choose_spec.1 _ ht hz.choose_spec.2
  refine ⟨g, ?_, hg⟩
  rw [continuousOn_iff_isClosed]
  intro F hF
  have h1 : IsCompact (Icc (0 : ℝ) 1 ∩ h ⁻¹' F) :=
    isCompact_Icc.of_isClosed_subset (hh.preimage_isClosed_of_isClosed isClosed_Icc hF) inter_subset_left
  refine ⟨γ '' (Icc 0 1 ∩ h ⁻¹' F), (h1.image_of_continuousOn (hγ.mono inter_subset_left)).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨h2, t, ht, rfl⟩
    exact ⟨⟨t, ⟨ht, by rw [mem_preimage, ← hg t ht]; exact h2⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ⟨ht, h2⟩, rfl⟩, h3⟩
    exact ⟨by rw [mem_preimage, hg t ht]; exact h2, h3⟩

/-- **The pair with an even difference of winding numbers.** -/
theorem pair_step {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {a b : ℂ} (hab : a ≠ b) (ha : a ∉ γ '' Icc 0 1) (hb : b ∉ γ '' Icc 0 1)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, h t * h t = (γ t - a) / (γ t - b))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' → h t = h t') :
    b ∈ connectedComponentIn (γ '' Icc 0 1)ᶜ a := by
  obtain ⟨g, hg, hgγ⟩ := descend hγ hh hd
  have hP : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ
  have hne : ∀ {c : ℂ}, c ∉ γ '' Icc 0 1 → ∀ t ∈ Icc (0 : ℝ) 1, γ t - c ≠ 0 := fun hc t ht h => hc ⟨t, ht, sub_eq_zero.1 h⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ := rootStep (h '' Icc 0 1) (isCompact_Icc.image_of_continuousOn hh) (isPreconnected_Icc.image _ hh)
    (by rintro ⟨t, ht, h⟩; exact h0 t ht h) (by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h3⟩
      have h4 : h t' * h t' = h t * h t := by rw [h3]; ring
      rw [h2 t ht, h2 t' ht', div_eq_div_iff (hne hb t' ht') (hne hb t ht)] at h4
      have h5 : (a - b) * (γ t' - γ t) = 0 := by linear_combination h4
      have h6 : γ t' = γ t := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hab))
      have h7 := hd t' ht' t ht h6
      rw [h7] at h3
      have h8 : h t = 0 := by linear_combination h3 / 2
      exact h0 t ht h8)
  refine not_separates_of_hasLogOn hP ha hb ⟨fun z => 2 * ℓ (g z), continuousOn_const.mul (hℓ.comp hg ?_), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hgγ t ht).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    show Complex.exp (2 * ℓ (g (γ t))) = _
    rw [hgγ t ht, two_mul, Complex.exp_add, hℓ' _ ⟨t, ht, rfl⟩]
    exact h2 t ht

theorem threeStep : ThreeStep := by
  intro γ a hγ ha hs
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ t - a i ≠ 0 := fun i t ht h => ha i ⟨t, ht, sub_eq_zero.1 h⟩
  choose θ hθc hθ using fun i => exists_lift (γ := fun t => γ t - a i) (hγ.sub continuousOn_const) (hne i)
  -- before the end the difference of two logarithms is a function of the point of the path
  have key : ∀ i j, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ t = γ t' → θ i t - θ j t = θ i t' - θ j t' := by
    intro i j t ht t' ht' htt
    have hsI : max t t' ∈ Ico (0 : ℝ) 1 := ⟨ht.1.trans (le_max_left _ _), max_lt ht.2 ht'.2⟩
    have hsub : Icc 0 (max t t') ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hsI.2.le
    obtain ⟨L, hL, hL'⟩ := hasLogOn_of_not_separates (isCompact_Icc.image_of_continuousOn (hγ.mono hsub)) (hs _ hsI i j)
    have h1 := fun x (hx : x ∈ Icc 0 (max t t')) => lift_const (θ := fun x => θ i x - θ j x) (θ' := fun x => L (γ x)) hsI.1
      (((hθc i).sub (hθc j)).continuousOn) (hL.comp (hγ.mono hsub) fun x hx => ⟨x, hx, rfl⟩) (fun x hx => by
        rw [Complex.exp_sub, hθ i x (hsub hx), hθ j x (hsub hx), hL' _ ⟨x, hx, rfl⟩]) hx
    have h2 := h1 t ⟨ht.1, le_max_left _ _⟩
    have h3 := h1 t' ⟨ht'.1, le_max_right _ _⟩
    simp only [htt] at h2
    linear_combination h3 - h2
  -- a pair with an even jump at the end
  obtain ⟨i, j, hij, hev⟩ : ∃ i j, i ≠ j ∧ ∀ t ∈ Ico (0 : ℝ) 1, γ t = γ 1 →
      ∃ m : ℤ, θ i t - θ j t = θ i 1 - θ j 1 + 2 * (m * (2 * π * Complex.I)) := by
    by_cases hex : ∃ t ∈ Ico (0 : ℝ) 1, γ t = γ 1
    · obtain ⟨t₀, ht₀, h0⟩ := hex
      have h1 : ∀ i, ∃ n : ℤ, θ i t₀ = θ i 1 + n * (2 * π * Complex.I) := fun i => by
        refine Complex.exp_eq_exp_iff_exists_int.1 ?_
        rw [hθ i t₀ ⟨ht₀.1, ht₀.2.le⟩, hθ i 1 h1I, h0]
      choose n hn using h1
      obtain ⟨i, j, hij, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 3 => (n i : ZMod 2)) (by simp)
      have h3 : (2 : ℤ) ∣ n i - n j := by
        rw [← Nat.cast_ofNat, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.2 h2
      obtain ⟨m, hm⟩ := h3
      refine ⟨i, j, hij, fun t ht h4 => ⟨m, ?_⟩⟩
      rw [key i j t ht t₀ ht₀ (h4.trans h0.symm), hn i, hn j]
      have h5 : (n i : ℂ) - n j = 2 * m := by exact_mod_cast hm
      linear_combination (2 * π * Complex.I) * h5
    · exact ⟨0, 1, by decide, fun t ht h => absurd ⟨t, ht, h⟩ hex⟩
  refine ⟨i, j, hij, ?_⟩
  by_cases haa : a i = a j
  · rw [← haa]; exact mem_connectedComponentIn (ha i)
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 1 → Complex.exp ((θ i t - θ j t) / 2) = Complex.exp ((θ i 1 - θ j 1) / 2) := by
    intro t ht h
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1]
    · obtain ⟨m, hm⟩ := hev t ⟨ht.1, h1⟩ h
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
      rw [hm]; ring
  refine pair_step hγ haa (ha i) (ha j) (h := fun t => Complex.exp ((θ i t - θ j t) / 2))
    (Complex.continuous_exp.comp (((hθc i).sub (hθc j)).div_const 2)).continuousOn (fun _ _ => Complex.exp_ne_zero _) ?_ ?_
  · intro t ht
    show Complex.exp ((θ i t - θ j t) / 2) * Complex.exp ((θ i t - θ j t) / 2) = _
    rw [← Complex.exp_add, add_halves, Complex.exp_sub, hθ i t ht, hθ j t ht]
  · intro t ht t' ht' h
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1; exact (hend t' ht' h.symm).symm
    · rcases ht'.2.eq_or_lt with h2 | h2
      · subst h2; exact hend t ht h
      · show Complex.exp ((θ i t - θ j t) / 2) = Complex.exp ((θ i t' - θ j t') / 2)
        rw [key i j t ⟨ht.1, h1⟩ t' ⟨ht'.1, h2⟩ h]

end IGBlueprint.Lib.N49_3Fin
