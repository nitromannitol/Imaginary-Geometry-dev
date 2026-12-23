import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N29_7FinUp

/-!
# Node 40.4: the turn of a lens between two different lines

`turn_cell`: two ordered lines turn alike around the exit of a cell until its entrance. `side_offset`, `side_value`: along one
wall the turn of a lens is the normalized secant argument of this wall, up to full turns, and these turns are read from the
limit at the pair of the two ends. `exists_calibrated`: so one multiple of the full turn calibrates the turn on both walls
(in 29.7 the second wall is the next sheet of the first one; here the walls are any two ordered lines).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

attribute [local irreducible] pkArg

/-- **Two ordered lines turn alike around the exit of a cell until its entrance.** -/
theorem turn_cell {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s₀ s₁ t₀ t₁ : ℝ}
    (h : Cell f g s₀ s₁ t₀ t₁) :
    turn (lineArc f) 0 s₀ (lineArc f s₁) = turn (lineArc g) 0 t₀ (lineArc f s₁) := by
  have hs1I := h.s1I
  set S : Set ℂ := lineArc f '' Icc s₁ 1 ∪ (fun r : ℝ => (r : ℂ)) '' Ici 1 with hS
  have hSc : IsPreconnected S := by
    refine IsPreconnected.union (1 : ℂ) ⟨1, ⟨hs1I.2, le_rfl⟩, lineArc_one⟩ ⟨1, mem_Ici.2 le_rfl, by simp⟩
      (isPreconnected_Icc.image _ ((lineArc_continuousOn hf).mono (Icc_subset_Icc hs1I.1 le_rfl)))
      (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn)
  have hSb : ¬ Bornology.IsBounded S := by
    intro hB
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hB
    have := hR ((max 1 (R + 1) : ℝ) : ℂ) (Or.inr ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    linarith [le_max_right 1 (R + 1)]
  have hray : ∀ {k : ℝ → ℂ} {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x ≠ 1 → lineArc k x ∉ (fun r : ℝ => (r : ℂ)) '' Ici 1 := by
    rintro k x hx hx1 ⟨r, hr, he⟩
    have hr : 1 ≤ r := hr
    rcases Icc_cases hx with rfl | rfl | h'
    · rw [lineArc_zero] at he
      have := congrArg Complex.re he
      simp at this; linarith
    · exact hx1 rfl
    · have h1 : lineArc k x ∈ Diam := lineArc_mem h'
      rw [← he] at h1
      have h2 : |r| + |(0 : ℝ)| < 1 := by simpa [Diam] using h1
      rw [abs_zero, add_zero, abs_of_pos (by linarith)] at h2
      linarith
  have ht0I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨h.t0, h.tlt.le.trans h.t1⟩
  refine turn_eq_of_unbounded h.s0 h.t0 ((lineArc_continuousOn hf).mono (Icc_subset_Icc le_rfl h.s0I.2))
    ((lineArc_continuousOn hg).mono (Icc_subset_Icc le_rfl ht0I.2)) (by rw [lineArc_zero, lineArc_zero]) h.opening hSc
    ?_ ?_ hSb (Or.inl ⟨s₁, ⟨le_rfl, hs1I.2⟩, rfl⟩)
  · rintro x hx (⟨y, hy, he⟩ | hr)
    · have := lineArc_injOn hf ⟨hs1I.1.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans h.s0I.2⟩ he
      linarith [hy.1, hx.2, h.slt]
    · exact hray ⟨hx.1, hx.2.trans h.s0I.2⟩ (by linarith [hx.2, h.slt, h.s1]) hr
  · rintro x hx (⟨y, hy, he⟩ | hr)
    · have h1 := (contact_lt_iff hf hg hfg h.s0I ht0I ⟨hs1I.1.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans ht0I.2⟩ h.opening he).1
        (h.slt.trans_le hy.1)
      linarith [hx.2]
    · exact hray ⟨hx.1, hx.2.trans ht0I.2⟩ (by linarith [hx.2, h.tlt, h.t1]) hr

variable {f : ℝ → ℂ} {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {τ : ℝ → ℝ} {ε : ℝ}

theorem sgn_mem (hε : ε = 1 ∨ ε = -1) {x : ℝ} (hx : 0 < x) : ((ε * x : ℝ) : ℂ) ∈ closure H \ {0} := by
  refine ⟨ofReal_clH _, ?_⟩
  have : ε * x ≠ 0 := mul_ne_zero (by rcases hε with h | h <;> rw [h] <;> norm_num) hx.ne'
  simpa using this

theorem sgn_arg (hε : ε = 1 ∨ ε = -1) {x : ℝ} (hx : 0 < x) : ((ε * x : ℝ) : ℂ).arg = ((ε : ℝ) : ℂ).arg := by
  rcases hε with rfl | rfl
  · rw [one_mul, Complex.arg_ofReal_of_nonneg hx.le, Complex.arg_ofReal_of_nonneg zero_le_one]
  · rw [Complex.arg_ofReal_of_neg (by linarith), Complex.arg_ofReal_of_neg (by norm_num)]

theorem sgn_argOf (hε : ε = 1 ∨ ε = -1) {x : ℝ} (hx : 0 < x) : ArgOf ((ε : ℝ) : ℂ).arg ((ε * x : ℝ) : ℂ) := by
  rw [← sgn_arg hε hx]
  exact argOf_principal (sgn_mem hε hx).2

/-- Along one wall the turn is the secant argument of the wall, up to full turns. -/
theorem side_offset (hf : ProperLine f) (hT : PairLift (closure H \ {0}) F T) (hε : ε = 1 ∨ ε = -1)
    (hτ : ∀ x > 0, F ((ε * x : ℝ) : ℂ) = f (τ x)) (hc : ContinuousOn τ (Ioi 0)) (hm : StrictMonoOn τ (Ioi 0)) :
    ∃ n : ℤ, ∀ x y : ℝ, 0 < x → x < y →
      T ((ε * x : ℝ) : ℂ) ((ε * y : ℝ) : ℂ) + ((ε : ℝ) : ℂ).arg = logSecants univ f (τ x) (τ y) + n * (2 * π) := by
  have hg := (logSecants_spec hf).1
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  have hSc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have h1 : 0 < x.1 := hx.1
    have h2 : 0 < y.1 := hy.1
    have h3 : x.1 < x.2 := hx.2
    have h4 : y.1 < y.2 := hy.2
    constructor
    · show 0 < a * x.1 + b * y.1
      rcases ha.eq_or_lt with h | h
      · rw [← h] at hab ⊢; have : b = 1 := by linarith
        rw [this]; linarith
      · nlinarith [mul_pos h h1, mul_nonneg hb h2.le]
    · show a * x.1 + b * y.1 < a * x.2 + b * y.2
      rcases ha.eq_or_lt with h | h
      · rw [← h] at hab ⊢; have : b = 1 := by linarith
        rw [this]; linarith
      · nlinarith [mul_pos h (sub_pos.2 h3), mul_nonneg hb (sub_nonneg.2 h4.le)]
  have hne : ∀ p ∈ S, ((ε * p.1 : ℝ) : ℂ) ≠ ((ε * p.2 : ℝ) : ℂ) := fun p hp h => by
    have h1 : ε * p.1 = ε * p.2 := by exact_mod_cast h
    exact hp.2.ne (mul_left_cancel₀ (by rcases hε with h | h <;> rw [h] <;> norm_num) h1)
  obtain ⟨n, hn⟩ := arg_const (S := S) hSc.isPreconnected
    (x := fun p => T ((ε * p.1 : ℝ) : ℂ) ((ε * p.2 : ℝ) : ℂ) + ((ε : ℝ) : ℂ).arg)
    (y := fun p => logSecants univ f (τ p.1) (τ p.2)) (z := fun p => f (τ p.2) - f (τ p.1))
    ((hT.1.comp (f := fun p : ℝ × ℝ => (((ε * p.1 : ℝ) : ℂ), ((ε * p.2 : ℝ) : ℂ))) (by fun_prop) fun p hp =>
      ⟨sgn_mem hε hp.1, sgn_mem hε (hp.1.trans hp.2), hne p hp⟩).add continuousOn_const)
    (hg.1.comp (f := fun p : ℝ × ℝ => (τ p.1, τ p.2)) ((hc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hc.comp continuousOn_snd fun p hp => hp.1.trans hp.2)) fun p hp =>
        ⟨mem_univ _, mem_univ _, hm hp.1 (hp.1.trans hp.2) hp.2⟩)
    (fun p hp => by
      have h1 := (hT.2 _ (sgn_mem hε hp.1) _ (sgn_mem hε (hp.1.trans hp.2)) (hne p hp)).1
      have h2 := sgn_argOf hε (sub_pos.2 hp.2)
      have h3 := N27_3Fin.argOf_mul h1 h2
      have h4 : ((ε * (p.2 - p.1) : ℝ) : ℂ) = ((ε * p.2 : ℝ) : ℂ) - ((ε * p.1 : ℝ) : ℂ) := by push_cast; ring
      rw [h4, div_mul_cancel₀ _ (sub_ne_zero.2 (hne p hp).symm), hτ _ hp.1, hτ _ (hp.1.trans hp.2)] at h3
      exact h3)
    fun p hp => hg.2 (τ p.1, τ p.2) ⟨mem_univ _, mem_univ _, hm hp.1 (hp.1.trans hp.2) hp.2⟩
  exact ⟨n, fun x y hx hxy => hn (x, y) ⟨hx, hxy⟩⟩

/-- **The full turns of one wall are read from the limit at the two ends.** -/
theorem side_value (hf : ProperLine f) (hε : ε = 1 ∨ ε = -1) (hτ : ∀ x > 0, F ((ε * x : ℝ) : ℂ) = f (τ x)) {κ m : ℝ}
    (hcal : ∀ x y : ℝ, 0 < x → x < y →
      T ((ε * x : ℝ) : ℂ) ((ε * y : ℝ) : ℂ) + ((ε : ℝ) : ℂ).arg = logSecants univ f (τ x) (τ y) + κ)
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : s₁ ≤ 1)
    (hE : EndsAt F (lineArc f s₀) (lineArc f s₁)) (hm : LimAt F T m)
    {q M : ℝ} (h0 : 0 < q) (hqM : q < M) (h1 : M < 1) (hq : s₀ < q) (hM : M < s₁) {K : ℝ × ℝ → ℝ}
    (hK : Rect f q M K) : K (s₀, s₁) + κ = m := by
  have hs₀I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀, (hq.trans (hqM.trans h1)).le⟩
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨(h0.trans (hqM.trans hM)).le, hs₁⟩
  have hnorm : ∀ x : ℝ, 0 < x → ‖((ε * x : ℝ) : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rcases hε with rfl | rfl <;> simp [abs_of_pos hx]
  choose T' hT1 hT2 using fun x : ℝ => N29_5Fin.exists_lt (τ x)
  have harc : ∀ x > 0, lineArc f (T' x) = pk (F ((ε * x : ℝ) : ℂ)) := fun x hx => by
    rw [lineArc_mid (hT1 x), hT2, hτ x hx]
  have hcont : Continuous fun x : ℝ => ((ε * x : ℝ) : ℂ) := by fun_prop
  have hl0 : Tendsto T' (𝓝[>] 0) (𝓝 s₀) := by
    refine time_tendsto hf hs₀I (Eventually.of_forall fun x => Ioo_subset_Icc_self (hT1 x)) ?_
    have h2 : Tendsto (fun x : ℝ => ((ε * x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[closure H \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx using sgn_mem hε hx
    refine (hE.start.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (harc x hx).symm
  have hl1 : Tendsto T' atTop (𝓝 s₁) := by
    refine time_tendsto hf hs₁I (Eventually.of_forall fun x => Ioo_subset_Icc_self (hT1 x)) ?_
    have h2 : Tendsto (fun x : ℝ => ((ε * x : ℝ) : ℂ)) atTop (comap norm atTop ⊓ 𝓟 (closure H \ {0})) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · refine tendsto_id.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx using (hnorm x hx).symm
      · filter_upwards [eventually_gt_atTop 0] with x hx using sgn_mem hε hx
    refine (hE.finish.comp h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (harc x hx).symm
  refine eq_of_forall_dist_le fun δ' hδ' => ?_
  obtain ⟨r, hr, R, hR, h2⟩ := hm (δ' / 2) (by linarith)
  obtain ⟨δ, hδ, h3⟩ := hK.close hs₀ hq hM hs₁ (half_pos hδ')
  obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := ((((Metric.tendsto_nhds.1 hl0 δ hδ).and (hl0.eventually (Iic_mem_nhds hq))).and
    (Ioo_mem_nhdsGT hr)).and self_mem_nhdsWithin).exists
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := ((((Metric.tendsto_nhds.1 hl1 δ hδ).and (hl1.eventually (Ici_mem_nhds hM))).and
    (eventually_gt_atTop R)).and (eventually_gt_atTop 0)).exists
  have hx0 : 0 < x := hx4
  have hy0 : 0 < y := hy4
  have hxy : x < y := hx3.2.trans (hR.trans hy3)
  have h4 := h3 (T' x) ⟨(hT1 x).1.le, hx2⟩ (T' y) ⟨hy2, (hT1 y).2.le⟩ hx1 hy1
  have h5 := h2 _ (sgn_mem hε hx0) _ (sgn_mem hε hy0) (by rw [hnorm x hx0]; exact hx3.2) (by rw [hnorm y hy0]; exact hy3)
  have h6 : K (T' x, T' y) + κ = Mf F T (((ε * x : ℝ) : ℂ), ((ε * y : ℝ) : ℂ)) := by
    rw [hK.inner hf h0 hqM h1 (T' x) ⟨(hT1 x).1, hx2⟩ (T' y) ⟨hy2, (hT1 y).2⟩, hT2, hT2]
    unfold Mf
    have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have h7 : (1 - ((ε * x : ℝ) : ℂ) / ((ε * y : ℝ) : ℂ)).arg = 0 := by
      rw [← ofReal_div, mul_div_mul_left _ _ hε0, ← ofReal_one, ← ofReal_sub]
      exact Complex.arg_ofReal_of_nonneg (sub_nonneg.2 ((div_lt_one hy0).2 hxy).le)
    have h8 := hcal x y hx0 hxy
    simp only [h7, sgn_arg hε hy0, add_zero]
    rw [h8, hτ x hx0, hτ y hy0]
    ring
  rw [Real.dist_eq]
  have h8 := abs_sub_le m (Mf F T (((ε * x : ℝ) : ℂ), ((ε * y : ℝ) : ℂ))) (K (s₀, s₁) + κ)
  rw [abs_sub_comm m (Mf F T _), abs_sub_comm m (K (s₀, s₁) + κ)] at h8
  rw [← h6] at h5 h8
  have h9 : K (T' x, T' y) + κ - (K (s₀, s₁) + κ) = K (T' x, T' y) - K (s₀, s₁) := by ring
  rw [h9] at h8
  linarith

end IGBlueprint.Lib.N40_4Fin
