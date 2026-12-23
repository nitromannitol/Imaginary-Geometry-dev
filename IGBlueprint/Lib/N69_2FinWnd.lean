import IGBlueprint.Lib.N69_2FinLog

/-!
# Node 69.2: the orientation of the slit chart

Along the outer boundary, from the eastern corner over the pole to the western corner, the logarithm of the slit chart runs up by one turn. The statement `wind` of
62.7 leaves the sign open. `Turn`: the imaginary part is strictly increasing, its values at the two corners differ by `2π`, and at the pole it is a multiple of `2π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ} {Λ : ℂ → ℂ}

theorem tr_neg (p : ℂ) (q : Sph) : translate (-p) (translate p q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show translate (-p) (translate p (pt w)) = pt w
    rw [translate_pt, translate_pt]; congr 1; ring

theorem tr_pos (p : ℂ) (q : Sph) : translate p (translate (-p) q) = q := by
  have := tr_neg (-p) q; rwa [neg_neg] at this

/-- The inverse of `qm`. -/
def iq (p : ℝ) (q : Sph) : ℂ := wc (translate (-(p:ℂ)) q)

theorem iq_qm (p : ℝ) (y : ℂ) : iq p (qm p y) = y := by
  unfold iq qm wc
  rw [tr_neg, N3_2.exchange_exchange, value_pt]

theorem qm_inj (p : ℝ) : Function.Injective (qm p) := Function.LeftInverse.injective (iq_qm p)

theorem tr_ne {p : ℝ} {q : Sph} (h : q ≠ realPt p) : translate (-(p:ℂ)) q ≠ pt 0 := fun h1 => h <| by
  have h2 := congrArg (translate p) h1
  rw [tr_pos, translate_pt, zero_add] at h2; exact h2

theorem qm_iq {p : ℝ} {q : Sph} (h : q ≠ realPt p) : qm p (iq p q) = q := by
  unfold iq qm
  rw [← exchange_eq (tr_ne h), N3_2.exchange_exchange, tr_pos]

/-- **The logarithm determines the point of the outer boundary.** -/
theorem outer_inj (S : Slit A z x e p) (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) :
    ∀ y ∈ Ico (yc p e .right) (yc p e .left), ∀ y' ∈ Ico (yc p e .right) (yc p e .left),
      Complex.exp (Λ (y:ℂ)) = Complex.exp (Λ (y':ℂ)) → y = y' := by
  intro y hy y' hy' h
  rw [hΛ _ (ofReal_mem_Hc y), hΛ _ (ofReal_mem_Hc y')] at h
  have h1 := (geomStep A z x e p S).2.2 .left .left (outer S hy) (outer S hy')
    (bb_inj S.seed (S.mapsTo (outer S hy).1) (S.mapsTo (outer S hy').1) h)
  exact Complex.ofReal_injective (qm_inj p h1)

/-- The values of the logarithm on the outer boundary. -/
theorem outer_val (S : Slit A z x e p) (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) {y : ℝ}
    (hy : y ∈ Icc (yc p e .right) (yc p e .left)) : Λ (y:ℂ) = ((Λ (y:ℂ)).im : ℝ) * Complex.I := by
  have h := norm_outer S hy
  rw [← hΛ _ (ofReal_mem_Hc y), Complex.norm_exp, Real.exp_eq_one_iff] at h
  exact Complex.ext (by simp [h]) (by simp)

theorem im_bb (hz : z ∈ H) (r : ℝ) (σ : Side) (h : 0 < σ.sign * (r - z.re)) : σ.sign * (bb z (realPt r)).im < 0 := by
  have h1 := sub_star_ne hz (w := r) (by simp)
  have h2 : bb z (realPt r) = ((r:ℂ) - z)^2 / (Complex.normSq ((r:ℂ) - star z) : ℝ) := by
    show ((r:ℂ) - z)/((r:ℂ) - star z) = _
    have h3 : (Complex.normSq ((r:ℂ) - star z) : ℂ) = ((r:ℂ) - star z) * ((r:ℂ) - z) := by
      rw [← Complex.mul_conj]; congr 1; simp
    have h4 : (r:ℂ) - z ≠ 0 := fun e => by
      have := congrArg Complex.im e
      have h5 : (0:ℝ) < z.im := hz
      simp at this; linarith
    rw [h3]; field_simp
  have h3 : 0 < Complex.normSq ((r:ℂ) - star z) := Complex.normSq_pos.2 h1
  have h4 : (bb z (realPt r)).im = -(2 * (r - z.re) * z.im) / Complex.normSq ((r:ℂ) - star z) := by
    rw [h2, Complex.div_ofReal_im]; congr 1; simp [pow_two]; ring
  have h5 : (0:ℝ) < z.im := hz
  rw [h4, ← mul_div_assoc]
  exact div_neg_of_neg_of_pos (by nlinarith) h3

/-- What happens along the outer boundary. -/
structure Turn (Λ : ℂ → ℂ) (p : ℝ) (e : Side → ℝ) (N : ℤ) : Prop where
  mono : StrictMonoOn (fun y : ℝ => (Λ (y:ℂ)).im) (Icc (yc p e .right) (yc p e .left))
  one : (Λ (yc p e .left : ℂ)).im = (Λ (yc p e .right : ℂ)).im + 2 * π
  mid : (Λ 0).im = 2 * π * N

/-- **The logarithm runs up along the outer boundary.** -/
theorem exists_turn (S : Slit A z x e p) (hc : ContinuousOn Λ Hc) (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) :
    ∃ N : ℤ, Turn Λ p e N := by
  set a := yc p e .right with ha
  set b := yc p e .left with hb
  have h0 : a < 0 ∧ 0 < b := yc_sign S
  have hab : a < b := h0.1.trans h0.2
  have hφ := outer_inj S hΛ
  rw [← ha, ← hb] at hφ
  set t : ℝ → ℝ := fun y => (Λ (y:ℂ)).im with ht'
  have ht : ContinuousOn t (Icc a b) := Complex.continuous_im.comp_continuousOn
    (hc.comp Complex.continuous_ofReal.continuousOn fun y _ => ofReal_mem_Hc y)
  have hval : ∀ y ∈ Icc a b, Λ (y:ℂ) = (t y : ℝ) * Complex.I := fun y hy => outer_val S hΛ hy
  have hbad : ∀ y ∈ Ico a b, ∀ y' ∈ Ico a b, ∀ m : ℤ, t y = t y' + m * (2 * π) → y = y' := by
    intro y hy y' hy' m h
    refine hφ y hy y' hy' ?_
    rw [hval y (Ico_subset_Icc_self hy), hval y' (Ico_subset_Icc_self hy'), h]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  obtain ⟨n, hn, hw⟩ := wind S hc hΛ
  have hone : t b = t a + n * (2 * π) := by
    have := congrArg Complex.im hw
    simpa [t] using this
  have ha' : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hinj : InjOn t (Icc a b) := by
    have key : ∀ y ∈ Ico a b, t y ≠ t b := fun y hy h => by
      have h1 := hbad y hy a ha' n (by rw [h, hone])
      rw [h1] at h
      rw [← h] at hone
      have h2 : (n:ℝ) * (2 * π) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have : n = 0 := by exact_mod_cast h3
        rcases hn with h | h <;> omega
      · exact Real.two_pi_pos.ne' h3
    intro y hy y' hy' h
    rcases hy.2.eq_or_lt with h1 | h1 <;> rcases hy'.2.eq_or_lt with h2 | h2
    · rw [h1, h2]
    · exact absurd (h.symm.trans (by rw [h1])) (key y' ⟨hy'.1, h2⟩)
    · exact absurd (h.trans (by rw [h2])) (key y ⟨hy.1, h1⟩)
    · exact hbad y ⟨hy.1, h1⟩ y' ⟨hy'.1, h2⟩ 0 (by rw [h]; simp)
  have h0m : (0:ℝ) ∈ Icc a b := ⟨h0.1.le, h0.2.le⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, t 0 = 2 * π * N := by
    have h1 : Complex.exp (Λ ((0:ℝ):ℂ)) = 1 := by
      rw [hΛ _ (ofReal_mem_Hc 0)]; unfold ph
      rw [Complex.ofReal_zero, qm_zero, S.f_pole, bb_pole]
    rw [hval 0 h0m] at h1
    obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨N, ?_⟩
    have := congrArg Complex.im hN
    simp at this; linarith
  -- a point just before the pole
  obtain ⟨M, hM⟩ := S.bdd
  have hlow : ∃ y ∈ Ioo a 0, t y < t 0 := by
    have h1 : ∀ᶠ y : ℝ in 𝓝[<] 0, |t y - t 0| < π := by
      have h2 : ContinuousWithinAt t (Icc a b) 0 := ht 0 h0m
      have h3 : Tendsto t (𝓝[<] 0) (𝓝 (t 0)) :=
        (ht.continuousAt (Icc_mem_nhds h0.1 h0.2)).tendsto.mono_left nhdsWithin_le_nhds
      have h4 := Metric.tendsto_nhds.1 h3 π Real.pi_pos
      filter_upwards [h4] with y hy using by rwa [Real.dist_eq] at hy
    have h2 : ∀ᶠ y : ℝ in 𝓝[<] 0, z.re + M - p < -y⁻¹ :=
      (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero).eventually (eventually_gt_atTop _)
    obtain ⟨y, hy1, hy2, hy3⟩ := (h1.and (h2.and (Ioo_mem_nhdsLT h0.1))).exists
    refine ⟨y, hy3, ?_⟩
    have hyI : y ∈ Icc a b := ⟨hy3.1.le, (hy3.2.trans h0.2).le⟩
    have hv : -y⁻¹ + p ∉ Icc (e .left) (e .right) := fun h => by
      have h5 : a < y := hy3.1
      have h6 : 0 < e .right - p := sub_pos.2 S.mid.2
      have h7 : (-y) < (e .right - p)⁻¹ := by rw [ha] at h5; unfold yc at h5; linarith
      have h8 : e .right - p < (-y)⁻¹ := (lt_inv_comm₀ (by linarith [hy3.2]) h6).1 h7
      rw [inv_neg] at h8; linarith [h.2]
    obtain ⟨-, h5⟩ := S.out_real hv
    have h6 := hΛ _ (ofReal_mem_Hc y)
    unfold ph at h6
    rw [qm_real p hy3.2.ne, S.f_real, h5, hval y hyI] at h6
    have h7 : z.re < (hf A ((-y⁻¹ + p : ℝ) : ℂ)).re := by
      have h8 := hM ((-y⁻¹ + p : ℝ) : ℂ) (ofReal_mem_Hc _)
      have h9 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h8)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h9
      linarith
    have h8 := im_bb S.seed (hf A ((-y⁻¹ + p : ℝ) : ℂ)).re .right (by simp only [Side.sign, one_mul]; linarith)
    simp only [Side.sign, one_mul] at h8
    have h9 : (bb z (pt ((hf A ((-y⁻¹ + p : ℝ) : ℂ)).re : ℂ))).im < 0 := h8
    rw [← h6, Complex.exp_ofReal_mul_I_im] at h9
    by_contra hcon
    have h10 : 0 ≤ Real.sin (t y - t 0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (abs_lt.1 hy1).2.le
    rw [hN, show t y - 2 * π * N = t y - N * (2 * π) by ring, Real.sin_sub_int_mul_two_pi] at h10
    linarith
  have hmono : StrictMonoOn t (Icc a b) := by
    rcases ht.strictMonoOn_of_injOn_Icc' hab.le hinj with h | h
    · exact h
    · obtain ⟨y, hy, h1⟩ := hlow
      exact absurd (h ⟨hy.1.le, (hy.2.trans h0.2).le⟩ h0m hy.2) (not_lt.2 h1.le)
  refine ⟨N, hmono, ?_, by have := hN; simpa [t] using this⟩
  have h1 := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have h2 : n = 1 := by
    rcases hn with h | h
    · exact h
    · rw [hone, h] at h1; push_cast at h1; linarith [Real.two_pi_pos]
  have h3 : t b = t a + 2 * π := by rw [hone, h2]; push_cast; ring
  exact h3

end IGBlueprint.Lib.N69_2Fin
