import IGBlueprint.Lib.MathlibAll

/-!
# Node 21.1, survivor mean: the second order expansion over a short interval

`W = c + σ β + ∫ a` with `β` continuous and `a` integrable. For a family of functions `f z u w`,
`z` in a compact space, with a continuous time derivative `f0` and continuous first and second
derivatives `f1`, `f2` in `w`, the increment of `f z u (W u)` over a short interval is

`σ f1 Δβ + ∫ (f0 + f1 a + σ²/2 f2) + σ²/2 f2 ((Δβ)² - Δu)`

up to a small multiple of `Δu + ∫ |a| + (Δβ)²`, uniformly in `z` (`local_ito`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N21_1Survivor

/-- Taylor's formula of order two, with the oscillation of the second derivative. -/
theorem taylor_two {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) {w w' c η : ℝ}
    (hc : ∀ x ∈ uIcc w w', |g'' x - c| ≤ η) :
    |g w' - g w - g' w * (w'-w) - c/2 * (w'-w)^2| ≤ η * (w'-w)^2 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hc w left_mem_uIcc)
  have hconv : Convex ℝ (uIcc w w') := convex_uIcc w w'
  have hsub : ∀ x ∈ uIcc w w', |x - w| ≤ |w' - w| := fun x hx => by
    exact abs_sub_left_of_mem_uIcc hx
  have hd1 : ∀ x ∈ uIcc w w', |g' x - g' w - c * (x-w)| ≤ η * |w'-w| := by
    intro x hx
    have hd : ∀ y ∈ uIcc w w', HasDerivWithinAt (fun y => g' y - c * (y-w)) (g'' y - c) (uIcc w w') y :=
      fun y _ => (((h2 y).sub ((((hasDerivAt_id y).sub_const w)).const_mul c)).congr_deriv
        (by simp)).hasDerivWithinAt
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun y hy => by rw [Real.norm_eq_abs]; exact hc y hy) left_mem_uIcc hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    have e : g' x - c * (x-w) - (g' w - c * (w-w)) = g' x - g' w - c * (x-w) := by ring
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hsub x hx) hη)
  have hd : ∀ y ∈ uIcc w w', HasDerivWithinAt (fun y => g y - g' w * (y-w) - c/2 * (y-w)^2)
      (g' y - g' w - c * (y-w)) (uIcc w w') y := by
    intro y _
    have e1 := ((hasDerivAt_id y).sub_const w)
    refine ((((h1 y).sub (e1.const_mul (g' w))).sub ((e1.pow 2).const_mul (c/2))).congr_deriv
      ?_).hasDerivWithinAt
    simp; ring
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy => by rw [Real.norm_eq_abs]; exact hd1 y hy) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : g w' - g' w * (w'-w) - c/2 * (w'-w)^2 - (g w - g' w * (w-w) - c/2 * (w-w)^2) =
    g w' - g w - g' w * (w'-w) - c/2 * (w'-w)^2 := by ring
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ← sq, sq_abs]

section

variable {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] {T : ℝ}

/-- Joint continuity on `Z × [0, T] × ℝ`. -/
def JCont (T : ℝ) (g : Z → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : Z × ℝ × ℝ => g p.1 p.2.1 p.2.2) (univ ×ˢ Icc 0 T ×ˢ univ)

omit [CompactSpace Z] in
theorem JCont.along {g : Z → ℝ → ℝ → ℝ} (hg : JCont T g) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc 0 T)) (z : Z) : ContinuousOn (fun r => g z r (W r)) (Icc 0 T) :=
  ContinuousOn.comp hg (f := fun r => (z, r, W r)) (continuousOn_const.prodMk (continuousOn_id.prodMk hW))
    fun _ hr => ⟨mem_univ _, hr, mem_univ _⟩

theorem JCont.osc {g : Z → ℝ → ℝ → ℝ} (hg : JCont T g) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc 0 T)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z, ∀ r ∈ Icc 0 T, ∀ r' ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T,
      |r - r'| ≤ δ → |s - s'| ≤ δ → |g z r (W s) - g z r' (W s')| ≤ η := by
  have hc : ContinuousOn (fun p : Z × ℝ × ℝ => g p.1 p.2.1 (W p.2.2))
      (univ ×ˢ Icc 0 T ×ˢ Icc 0 T) :=
    ContinuousOn.comp hg (f := fun p : Z × ℝ × ℝ => (p.1, p.2.1, W p.2.2))
      (continuousOn_fst.prodMk ((continuous_snd.fst.continuousOn).prodMk
        (hW.comp continuous_snd.snd.continuousOn fun p hp => hp.2.2)))
      fun p hp => ⟨mem_univ _, hp.2.1, mem_univ _⟩
  have hK : IsCompact ((univ : Set Z) ×ˢ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 (hK.uniformContinuousOn_of_continuous hc) η hη
  refine ⟨δ, hδ, fun z r hr r' hr' s hs s' hs' h1 h2 => ?_⟩
  have := h (z, r, s) ⟨mem_univ _, hr, hs⟩ (z, r', s') ⟨mem_univ _, hr', hs'⟩ (by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_le hδ.le (max_le h1 h2))
  simpa [Real.dist_eq] using this

theorem JCont.bdd {g : Z → ℝ → ℝ → ℝ} (hg : JCont T g) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc 0 T)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ∀ r ∈ Icc 0 T, |g z r (W r)| ≤ K := by
  have hc : ContinuousOn (fun p : Z × ℝ => g p.1 p.2 (W p.2)) (univ ×ˢ Icc 0 T) :=
    ContinuousOn.comp hg (f := fun p : Z × ℝ => (p.1, p.2, W p.2))
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk
        (hW.comp continuousOn_snd fun p hp => hp.2))) fun p hp => ⟨mem_univ _, hp.2, mem_univ _⟩
  obtain ⟨K, hK⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max K 0, le_max_right _ _, fun z r hr => (hK (z, r) ⟨mem_univ _, hr⟩).trans (le_max_left _ _)⟩

theorem sq_le_of_abs_le {A V : ℝ} (h1 : |A| ≤ 1) (h2 : |A| ≤ V) : A^2 ≤ V := by
  calc A^2 = |A| * |A| := by rw [← sq, sq_abs]
    _ ≤ 1 * |A| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ V := by rw [one_mul]; exact h2

theorem sq_incr_le {w σ b A V : ℝ} (hw : w = σ*b+A) (hA : A^2 ≤ V) : w^2 ≤ 2*σ^2*b^2 + 2*V := by
  rw [hw]
  nlinarith [sq_nonneg (σ*b - A)]

theorem cross_error {w σ b A V η K g : ℝ} (hw : w = σ*b+A) (hη : 0 ≤ η) (hA : |A| ≤ η)
    (hb : |b| ≤ η) (hAV : |A| ≤ V) (hg : |g| ≤ K) :
    |g/2 * (w^2 - σ^2 * b^2)| ≤ K * (2*|σ|+1) * η * V := by
  have e : w^2 - σ^2 * b^2 = (2*σ*b + A) * A := by rw [hw]; ring
  rw [e, abs_mul, abs_mul, abs_div, abs_two]
  have e1 : |2*σ*b + A| ≤ (2*|σ|+1) * η := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg σ)]
  calc |g| / 2 * (|2*σ*b + A| * |A|) ≤ K * (((2*|σ|+1) * η) * V) := by
        refine mul_le_mul (by linarith [abs_nonneg g])
          (mul_le_mul e1 hAV (abs_nonneg _) (by positivity)) (by positivity) ((abs_nonneg _).trans hg)
    _ = _ := by ring

/-- The bookkeeping of the five errors. -/
theorem combine_errors {Fv Fuv Fu g1 g2 I0 I1 I2 b A d w σ η K S V : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hV : 0 ≤ V) (hK : 0 ≤ K) (hS : 0 ≤ S) (hw : w = σ*b+A)
    (E0 : |(Fv - Fuv) - I0| ≤ η * d) (E1 : |g1 * A - I1| ≤ η * V)
    (E2 : |σ^2/2 * g2 * d - I2| ≤ σ^2/2 * η * d)
    (E3 : |Fuv - Fu - g1 * w - g2/2 * w^2| ≤ η * (2*σ^2*b^2 + 2*V))
    (E4 : |g2/2 * (w^2 - σ^2*b^2)| ≤ K * S * η * V) :
    |Fv - Fu - σ * g1 * b - (I0 + I1 + I2) - σ^2/2 * g2 * (b^2 - d)| ≤
      η * (2*σ^2 + K*S + 4) * (d + V + b^2) := by
  have hident : Fv - Fu - σ * g1 * b - (I0 + I1 + I2) - σ^2/2 * g2 * (b^2 - d) =
      ((Fv - Fuv) - I0) + (g1 * A - I1) + (σ^2/2 * g2 * d - I2) +
      (Fuv - Fu - g1 * w - g2/2 * w^2) + g2/2 * (w^2 - σ^2*b^2) := by
    have : g1 * w = σ * g1 * b + g1 * A := by rw [hw]; ring
    linear_combination this
  rw [hident]
  have h1 := abs_add_le ((Fv - Fuv) - I0) (g1 * A - I1)
  have h2 := abs_add_le (((Fv - Fuv) - I0) + (g1 * A - I1)) (σ^2/2 * g2 * d - I2)
  have h3 := abs_add_le (((Fv - Fuv) - I0) + (g1 * A - I1) + (σ^2/2 * g2 * d - I2))
    (Fuv - Fu - g1 * w - g2/2 * w^2)
  have h4 := abs_add_le (((Fv - Fuv) - I0) + (g1 * A - I1) + (σ^2/2 * g2 * d - I2) +
    (Fuv - Fu - g1 * w - g2/2 * w^2)) (g2/2 * (w^2 - σ^2*b^2))
  have p1 : 0 ≤ η * d := by positivity
  have p2 : 0 ≤ η * V := by positivity
  have p3 : 0 ≤ η * b^2 := by positivity
  have p4 : 0 ≤ σ^2 := sq_nonneg σ
  have p5 : 0 ≤ K*S := by positivity
  have q1 := mul_nonneg p4 p1
  have q2 := mul_nonneg p4 p2
  have q3 := mul_nonneg p5 p1
  have q4 := mul_nonneg p5 p3
  have e : η * (2*σ^2 + K*S + 4) * (d + V + b^2) = (η*d + η*V + σ^2/2*η*d + η*(2*σ^2*b^2+2*V) + K*S*η*V) +
      (3*(η*d) + η*V + 4*(η*b^2) + 3/2*(σ^2*(η*d)) + 2*(σ^2*(η*V)) + K*S*(η*d) + K*S*(η*b^2)) := by ring
  rw [e]
  linarith

/-- **The second order expansion over a short interval**, uniformly in the parameter. -/
theorem local_ito (hT : 0 ≤ T) {f f0 f1 f2 : Z → ℝ → ℝ → ℝ}
    (h0 : JCont T f0) (h1 : JCont T f1) (h2 : JCont T f2)
    (ht : ∀ z w u v, 0 ≤ u → u ≤ v → v ≤ T → f z v w - f z u w = ∫ r in u..v, f0 z r w)
    (hw1 : ∀ z, ∀ u ∈ Icc 0 T, ∀ w, HasDerivAt (f z u) (f1 z u w) w)
    (hw2 : ∀ z, ∀ u ∈ Icc 0 T, ∀ w, HasDerivAt (f1 z u) (f2 z u w) w)
    {β W a : ℝ → ℝ} {σ c : ℝ} (hβ : ContinuousOn β (Icc 0 T))
    (ha : IntervalIntegrable a volume 0 T)
    (hW : ∀ u ∈ Icc 0 T, W u = c + σ * β u + ∫ r in (0:ℝ)..u, a r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z u v, 0 ≤ u → u ≤ v → v ≤ T → v - u ≤ δ →
      |f z v (W v) - f z u (W u) - σ * f1 z u (W u) * (β v - β u) -
        (∫ r in u..v, (f0 z r (W r) + f1 z r (W r) * a r + σ^2/2 * f2 z r (W r))) -
        σ^2/2 * f2 z u (W u) * ((β v - β u)^2 - (v-u))| ≤
      ε * ((v-u) + (∫ r in u..v, |a r|) + (β v - β u)^2) := by
  have hAc : ContinuousOn (fun u => ∫ r in (0:ℝ)..u, a r) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' ha left_mem_uIcc
    rwa [uIcc_of_le hT] at this
  have hWc : ContinuousOn W (Icc 0 T) :=
    ((continuousOn_const.add (continuousOn_const.mul hβ)).add hAc).congr hW
  obtain ⟨K, hK0, hK⟩ := h2.bdd hWc
  -- the size of the error in each source
  set η := ε / (2*σ^2 + K*(2*|σ|+1) + 4) with hη
  have hD : 0 < 2*σ^2 + K*(2*|σ|+1) + 4 := by positivity
  have hη0 : 0 < η := div_pos hε hD
  have hηε : η * (2*σ^2 + K*(2*|σ|+1) + 4) = ε := by rw [hη]; field_simp
  obtain ⟨δ0, hδ0, H0⟩ := h0.osc hWc hη0
  obtain ⟨δ1, hδ1, H1⟩ := h1.osc hWc hη0
  obtain ⟨δ2, hδ2, H2⟩ := h2.osc hWc hη0
  have hosc : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) → ∀ e > 0, ∃ δ > 0,
      ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, |u - v| ≤ δ → |g u - g v| ≤ e := by
    intro g hg e he
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) e he
    exact ⟨δ, hδ, fun u hu v hv huv => by
      simpa [Real.dist_eq] using h u hu v hv (by simpa [Real.dist_eq] using huv)⟩
  obtain ⟨δ3, hδ3, H3⟩ := hosc hβ η hη0
  obtain ⟨δ4, hδ4, H4⟩ := hosc hAc (min η 1) (lt_min hη0 one_pos)
  refine ⟨min δ0 (min δ1 (min δ2 (min δ3 δ4))), by positivity, ?_⟩
  intro z u v hu huv hv hd
  have hd0 := hd.trans (min_le_left _ _)
  have hd' := hd.trans (min_le_right _ _)
  have hd1 := hd'.trans (min_le_left _ _)
  have hd'' := hd'.trans (min_le_right _ _)
  have hd2 := hd''.trans (min_le_left _ _)
  have hd''' := hd''.trans (min_le_right _ _)
  have hd3 := hd'''.trans (min_le_left _ _)
  have hd4 := hd'''.trans (min_le_right _ _)
  have huI : u ∈ Icc 0 T := ⟨hu, huv.trans hv⟩
  have hvI : v ∈ Icc 0 T := ⟨hu.trans huv, hv⟩
  have hsub : ∀ r ∈ Icc u v, r ∈ Icc 0 T := fun r hr => ⟨hu.trans hr.1, hr.2.trans hv⟩
  have hdist : ∀ {δ' : ℝ}, v - u ≤ δ' → ∀ r ∈ Icc u v, |r - u| ≤ δ' := fun h r hr => by
    rw [abs_of_nonneg (sub_nonneg.2 hr.1)]; linarith [hr.2]
  have hai : IntervalIntegrable a volume u v := ha.mono_set (by
    rw [uIcc_of_le huv, uIcc_of_le hT]; exact Icc_subset_Icc hu hv)
  set A := ∫ r in u..v, a r with hA
  set V := ∫ r in u..v, |a r| with hV
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg huv fun _ _ => abs_nonneg _
  have hAV : |A| ≤ V := intervalIntegral.abs_integral_le_integral_abs huv
  have hAeq : (∫ r in (0:ℝ)..v, a r) - ∫ r in (0:ℝ)..u, a r = A := by
    refine intervalIntegral.integral_interval_sub_left (ha.mono_set ?_) (ha.mono_set ?_) <;>
    · rw [uIcc_of_le hT, uIcc_of_le (by first | exact hvI.1 | exact huI.1)]
      exact Icc_subset_Icc le_rfl (by first | exact hvI.2 | exact huI.2)
  set b := β v - β u with hb
  have hWinc : W v - W u = σ * b + A := by rw [hW v hvI, hW u huI, ← hAeq]; ring
  have hbs : |b| ≤ η := H3 v hvI u huI (hdist hd3 v ⟨huv, le_rfl⟩)
  have hAs : |A| ≤ min η 1 := by
    have := H4 v hvI u huI (hdist hd4 v ⟨huv, le_rfl⟩)
    rwa [hAeq] at this
  -- the four integrals
  have ci : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) → IntervalIntegrable g volume u v := fun hg =>
    (hg.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have i0 : IntervalIntegrable (fun r => f0 z r (W r)) volume u v := ci (h0.along hWc z)
  have i2 : IntervalIntegrable (fun r => σ^2/2 * f2 z r (W r)) volume u v :=
    (ci (h2.along hWc z)).const_mul _
  have i1 : IntervalIntegrable (fun r => f1 z r (W r) * a r) volume u v := by
    refine hai.continuousOn_mul ?_
    rw [uIcc_of_le huv]
    exact (h1.along hWc z).mono (Icc_subset_Icc hu hv)
  have i0' : IntervalIntegrable (fun r => f0 z r (W v)) volume u v :=
    ci (h0.along (W := fun _ => W v) continuousOn_const z)
  have hsplit : (∫ r in u..v, (f0 z r (W r) + f1 z r (W r) * a r + σ^2/2 * f2 z r (W r))) =
      (∫ r in u..v, f0 z r (W r)) + (∫ r in u..v, f1 z r (W r) * a r) +
        ∫ r in u..v, σ^2/2 * f2 z r (W r) := by
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1]
  have habs : ∀ {g h : ℝ → ℝ}, IntervalIntegrable g volume u v → IntervalIntegrable h volume u v →
      (∀ r ∈ Icc u v, |g r| ≤ h r) → |∫ r in u..v, g r| ≤ ∫ r in u..v, h r := fun hg hh hgh =>
    (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_on huv hg.abs hh hgh)
  -- the time derivative
  have E0 : |(f z v (W v) - f z u (W v)) - ∫ r in u..v, f0 z r (W r)| ≤ η * (v-u) := by
    rw [ht z (W v) u v hu huv hv, ← intervalIntegral.integral_sub i0' i0]
    refine (habs (h := fun _ => η) (i0'.sub i0) intervalIntegrable_const fun r hr => ?_).trans ?_
    · exact H0 z r (hsub r hr) r (hsub r hr) v hvI r (hsub r hr) (by simp [hδ0.le])
        (by rw [abs_of_nonneg (sub_nonneg.2 hr.2)]; linarith [hr.1])
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  -- the drift
  have E1 : |f1 z u (W u) * A - ∫ r in u..v, f1 z r (W r) * a r| ≤ η * V := by
    rw [hA, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hai.const_mul _) i1, hV, ← intervalIntegral.integral_const_mul]
    refine habs ((hai.const_mul _).sub i1) (hai.abs.const_mul _) fun r hr => ?_
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_sub_comm]
    exact H1 z r (hsub r hr) u huI r (hsub r hr) u huI (hdist hd1 r hr) (hdist hd1 r hr)
  -- the clock of the second order term
  have E2 : |σ^2/2 * f2 z u (W u) * (v-u) - ∫ r in u..v, σ^2/2 * f2 z r (W r)| ≤
      σ^2/2 * η * (v-u) := by
    have e : σ^2/2 * f2 z u (W u) * (v-u) = ∫ _ in u..v, σ^2/2 * f2 z u (W u) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const i2]
    refine (habs (h := fun _ => σ^2/2 * η) (intervalIntegrable_const.sub i2)
      intervalIntegrable_const fun r hr => ?_).trans ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ^2/2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_sub_comm]
      exact H2 z r (hsub r hr) u huI r (hsub r hr) u huI (hdist hd2 r hr) (hdist hd2 r hr)
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  -- the expansion in space
  have E3 : |f z u (W v) - f z u (W u) - f1 z u (W u) * (W v - W u) -
      f2 z u (W u)/2 * (W v - W u)^2| ≤ η * (W v - W u)^2 := by
    refine taylor_two (hw1 z u huI) (hw2 z u huI) fun x hx => ?_
    have hWuv : ContinuousOn W (uIcc u v) := by
      rw [uIcc_of_le huv]; exact hWc.mono (Icc_subset_Icc hu hv)
    obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc hWuv hx
    rw [uIcc_of_le huv] at hr
    exact H2 z u huI u huI r (hsub r hr) u huI (by simp [hδ2.le]) (hdist hd2 r hr)
  -- cross terms
  have hA1 : A^2 ≤ V := sq_le_of_abs_le (hAs.trans (min_le_right _ _)) hAV
  have E4 := cross_error hWinc hη0.le (hAs.trans (min_le_left _ _)) hbs hAV (hK z u huI)
  have E5 : η * (W v - W u)^2 ≤ η * (2*σ^2*b^2 + 2*V) :=
    mul_le_mul_of_nonneg_left (sq_incr_le hWinc hA1) hη0.le
  rw [hsplit]
  refine (combine_errors hη0.le (sub_nonneg.2 huv) hV0 hK0 (by positivity) hWinc E0 E1 E2
    (E3.trans E5) E4).trans (le_of_eq ?_)
  rw [hηε]

end

end IGBlueprint.Lib.N21_1Survivor
