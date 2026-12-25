import IGBlueprint.Lib.P17ManyPath

/-!
# Bounds on one path before the stopping time

As long as the driver is bounded and the image of `y` is not met, the drift which comes from the force points different from `y`
has a bounded integral, and the distance of `y` is `y + ∫ (b / Z + S) - √κ b`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

variable {nL nR : ℕ}

theorem manyLeIcc {f g : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (h0 : f 0 ≤ g 0)
    (h : ∀ t ∈ Ico 0 T, f t ≤ g t) : ∀ t ∈ Icc 0 T, f t ≤ g t := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · have : t = 0 := le_antisymm (hT ▸ ht.2) ht.1
    rw [this]; exact h0
  have hcl : closure (Ico (0 : ℝ) T) = Icc 0 T := closure_Ico hT.ne
  exact le_on_closure h (hcl ▸ hf) (hcl ▸ hg) (hcl.symm ▸ ht)

/-- A bound on the integrals up to every earlier time holds up to the end. -/
theorem manyUpto {f : ℝ → ℝ} {σ : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ T : ℝ≥0, T < σ → IntervalIntegrable f volume 0 T ∧ ∫ s in (0 : ℝ)..T, |f s| ≤ K) :
    IntervalIntegrable f volume 0 σ ∧ ∫ s in (0 : ℝ)..σ, |f s| ≤ K := by
  have h' : ∀ t : ℝ, 0 ≤ t → t < σ → IntervalIntegrable f volume 0 t ∧ ∫ s in (0 : ℝ)..t, |f s| ≤ K := fun t h0 h1 => by
    have := h t.toNNReal ((Real.toNNReal_lt_iff_lt_coe h0).2 h1)
    rwa [Real.coe_toNNReal t h0] at this
  have hs0 := σ.coe_nonneg
  have hi : IntervalIntegrable f volume 0 σ := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]
    set bb : ℕ → ℝ := fun m => (σ : ℝ) - (σ : ℝ) * (1 / ((m : ℝ) + 2)) with hbb
    have hb1 : ∀ m, 0 ≤ bb m ∧ bb m < σ := fun m => by
      have h6 : 1 / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
      have h7 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      exact ⟨sub_nonneg.2 (mul_le_of_le_one_right h0.le h6), sub_lt_self _ (mul_pos h0 h7)⟩
    have hbt : Tendsto bb atTop (𝓝 (σ : ℝ)) := by
      have h8 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h10 := (h8.const_mul (σ : ℝ)).const_sub (σ : ℝ)
      rw [mul_zero, sub_zero] at h10
      exact h10
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := K) (b := bb) (l := atTop) (fun m => ?_) hbt
      (Eventually.of_forall fun m => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb1 m).1).1 (h' _ (hb1 m).1 (hb1 m).2).1
    · have h9 := (h' _ (hb1 m).1 (hb1 m).2).2
      rw [intervalIntegral.integral_of_le (hb1 m).1] at h9
      exact h9
  refine ⟨hi, ?_⟩
  have hcon := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun s => |f s|) (a := 0) (b := (σ : ℝ))
    ((intervalIntegrable_iff' (by simp)).1 hi.abs)
  rw [uIcc_of_le hs0] at hcon
  refine manyLeIcc hcon continuousOn_const ?_ (fun t ht => (h' t ht.1 ht.2).2) _ ⟨hs0, le_rfl⟩
  rw [intervalIntegral.integral_same]; exact hK

theorem manyReflected {e U : ℝ → ℝ} {a t M : ℝ} (ht : 0 ≤ t) (hec : ContinuousOn e (Icc 0 t))
    (hie : IntervalIntegrable (fun r => (e r)⁻¹) volume 0 t) (he : ∀ r ∈ Icc 0 t, e r = a + U r + 2 * ∫ s in (0 : ℝ)..r, (e s)⁻¹)
    (hU0 : U 0 = 0) (hU : ∀ r ∈ Icc 0 t, |U r| ≤ M) (h0 : ∀ r ∈ Icc 0 t, 0 ≤ e r) :
    ∫ s in (0 : ℝ)..t, |(e s)⁻¹| ≤ max 1 |a| + |a| + 3 * M + 2 * t := by
  have hm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have e1 : ∫ s in (0 : ℝ)..t, |(e s)⁻¹| = ∫ s in (0 : ℝ)..t, (e s)⁻¹ :=
    intervalIntegral.integral_congr fun s hs => abs_of_nonneg (inv_nonneg.2 (h0 s (by rwa [uIcc_of_le ht] at hs)))
  have h1 := le_of_reflected hec hie he hU0 hU t hm
  have h2 := he t hm
  have h3 := abs_le.1 (hU t hm)
  have h4 : max 1 a ≤ max 1 |a| := max_le_max le_rfl (le_abs_self a)
  have h5 := neg_abs_le a
  have h6 : 0 ≤ ∫ s in (0 : ℝ)..t, |(e s)⁻¹| := intervalIntegral.integral_nonneg ht fun s _ => abs_nonneg _
  rw [e1] at h6 ⊢
  linarith

theorem manyRow_abs {V D : ℝ → ℝ} {a t M : ℝ} (ht : 0 ≤ t) (hD : ManyRow V D a t) (hV0 : V 0 = 0)
    (hV : ∀ r ∈ Icc 0 t, |V r| ≤ M) (hs : (∀ r ∈ Icc 0 t, 0 ≤ D r) ∨ ∀ r ∈ Icc 0 t, D r ≤ 0) :
    ∫ s in (0 : ℝ)..t, |(D s)⁻¹| ≤ max 1 |a| + |a| + 3 * M + 2 * t := by
  rcases hs with hs | hs
  · exact manyReflected (U := fun r => -V r) ht hD.cont hD.int (fun r hr => by rw [hD.eq r hr]; ring) (by simp [hV0])
      (fun r hr => by rw [abs_neg]; exact hV r hr) hs
  · have hneg : ∀ r, ∫ s in (0 : ℝ)..r, (-D s)⁻¹ = -∫ s in (0 : ℝ)..r, (D s)⁻¹ := fun r => by
      simp only [inv_neg, intervalIntegral.integral_neg]
    have h := manyReflected (e := fun r => -D r) (U := V) (a := -a) (M := M) ht hD.cont.neg
      (by have h0 := hD.int.neg; simp only [inv_neg]; exact h0) (fun r hr => by rw [hneg, hD.eq r hr]; ring) hV0 hV
      (fun r hr => neg_nonneg.2 (hs r hr))
    simpa only [inv_neg, abs_neg] using h

theorem exists_region {κ y : ℝ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (n : ℕ) :
    ∃ R : ℝ, ∀ {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞},
      IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ → ∀ (σ : ℝ≥0) (Z : ℝ≥0 → ℝ), σ ≤ n →
      (∀ s < σ, (s : ℝ≥0∞) < ζ ∧ |w s| ≤ n ∧ IsPosSol (fun u : ℝ => w u.toNNReal) y s (fun u : ℝ => Z u.toNNReal)) →
      IntervalIntegrable (fun s : ℝ => further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal))
        volume 0 σ ∧
      ∫ s in (0 : ℝ)..σ, |further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal)| ≤ R ∧
      ∀ T < σ, Z T = y + (∫ s in (0 : ℝ)..T, ((2 + ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i)) * (Z s.toNNReal)⁻¹ +
        further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal))) - √κ * b T := by
  set KK : ℝ → ℝ := fun a => max 1 |a| + |a| + 3 * n + 2 * n with hKK
  have hKK0 : ∀ a, 0 ≤ KK a := fun a => by
    have := le_max_left (1 : ℝ) |a|
    simp only [hKK]; positivity
  set R : ℝ := (∑ i, |ρL i| * KK (xL i)) + ∑ i with xR i ≠ y, |ρR i| * KK (xR i) with hR
  have hR0 : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hKK0 _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hKK0 _))
  refine ⟨R, ?_⟩
  intro w vL vR b ζ hpath σ Z hσn hon
  obtain ⟨hw0, -, -, hwc, hvLc, hvRc, -, hLw, hwR, -, hiL, hiR, hweq, hvLeq, hvReq, hzL, hzR, -⟩ := hpath
  have key : ∀ T < σ, (IntervalIntegrable (fun s : ℝ => further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal)
        (fun i => vR i s.toNNReal)) volume 0 T ∧
      ∫ s in (0 : ℝ)..T, |further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal)| ≤ R) ∧
      Z T = y + (∫ s in (0 : ℝ)..T, ((2 + ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i)) * (Z s.toNNReal)⁻¹ +
        further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal))) - √κ * b T := by
    intro T hTσ
    obtain ⟨hTζ, -, hZ⟩ := hon T hTσ
    have hT : (0 : ℝ) ≤ T := T.coe_nonneg
    have hm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
    have hTn : (T : ℝ) ≤ n := by exact_mod_cast hTσ.le.trans hσn
    have hto : ∀ {r : ℝ}, r ≤ T → r.toNNReal ≤ T := fun hr => Real.toNNReal_le_iff_le_coe.2 hr
    have hlt : ∀ {r : ℝ}, r ≤ T → ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ := fun hr => (hon _ ((hto hr).trans_lt hTσ)).1
    have hZ0 : ∀ r ∈ Icc (0 : ℝ) T, 0 < Z r.toNNReal := fun r hr => (hZ.2 r hr).1
    have hZi' : ContinuousOn (fun s : ℝ => (Z s.toNNReal)⁻¹) (uIcc (0 : ℝ) T) := by
      rw [uIcc_of_le hT]
      exact hZ.1.inv₀ fun r hr => (hZ0 r hr).ne'
    have rowZ : ManyRow (fun u : ℝ => w u.toNNReal) (fun u : ℝ => Z u.toNNReal) y T := by
      refine ⟨hZ.1, hZi'.intervalIntegrable, fun r hr => ?_, ae_of_all _ fun s hs => (hZ0 s (Ioc_subset_Icc_self hs)).ne'⟩
      have h3 := (hZ.2 r hr).2
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h3
      exact h3
    have rowL : ∀ i, ManyRow (fun u : ℝ => w u.toNNReal) (fun u : ℝ => vL i u.toNNReal - w u.toNNReal) (xL i) T := fun i =>
      manyRow_of hTζ hwc (hvLc i) (hiL T hTζ i) (fun r hr => hvLeq r hr i) (hzL i)
    have rowR : ∀ i, ManyRow (fun u : ℝ => w u.toNNReal) (fun u : ℝ => vR i u.toNNReal - w u.toNNReal) (xR i) T := fun i =>
      manyRow_of hTζ hwc (hvRc i) (hiR T hTζ i) (fun r hr => hvReq r hr i) (hzR i)
    have hV0 : (fun u : ℝ => w u.toNNReal) 0 = 0 := by simp [hw0]
    have hVn : ∀ r ∈ Icc (0 : ℝ) T, |(fun u : ℝ => w u.toNNReal) r| ≤ n := fun r hr => (hon _ ((hto hr.2).trans_lt hTσ)).2.1
    have bL : ∀ i, ∫ s in (0 : ℝ)..T, |(vL i s.toNNReal - w s.toNNReal)⁻¹| ≤ KK (xL i) := fun i =>
      (manyRow_abs hT (rowL i) hV0 hVn (Or.inr fun r hr => sub_nonpos.2 (hLw _ (hlt hr.2) i))).trans (by
        simp only [hKK]; linarith)
    have bR : ∀ i, ∫ s in (0 : ℝ)..T, |(vR i s.toNNReal - w s.toNNReal)⁻¹| ≤ KK (xR i) := fun i =>
      (manyRow_abs hT (rowR i) hV0 hVn (Or.inl fun r hr => sub_nonneg.2 (hwR _ (hlt hr.2) i))).trans (by
        simp only [hKK]; linarith)
    obtain ⟨jL, eL⟩ := manyTerm_sum Finset.univ ρL (fun i (s : ℝ) => (vL i s.toNNReal - w s.toNNReal)⁻¹) fun i => (rowL i).int
    obtain ⟨jR, eR⟩ := manyTerm_sum (Finset.univ.filter fun i => xR i ≠ y) ρR
      (fun i (s : ℝ) => (vR i s.toNNReal - w s.toNNReal)⁻¹) fun i => (rowR i).int
    obtain ⟨aL, fL⟩ := manyTerm_sum Finset.univ (fun i => |ρL i|) (fun i (s : ℝ) => |(vL i s.toNNReal - w s.toNNReal)⁻¹|)
      fun i => (rowL i).int.abs
    obtain ⟨aR, fR⟩ := manyTerm_sum (Finset.univ.filter fun i => xR i ≠ y) (fun i => |ρR i|)
      (fun i (s : ℝ) => |(vR i s.toNNReal - w s.toNNReal)⁻¹|) fun i => (rowR i).int.abs
    have jS : IntervalIntegrable (fun s : ℝ => further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal)
        (fun i => vR i s.toNNReal)) volume 0 T := jL.add jR
    refine ⟨⟨jS, ?_⟩, ?_⟩
    · refine (intervalIntegral.integral_mono_on hT jS.abs (aL.add aR) fun s _ => ?_).trans ?_
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (abs_mul _ _).le)
      · rw [intervalIntegral.integral_add aL aR, fL, fR]
        exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bL i) (abs_nonneg _))
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bR i) (abs_nonneg _))
    · -- a force point at `y` moves with the image of `y`
      have hsame : ∀ i, xR i = y → ∫ s in (0 : ℝ)..T, (vR i s.toNNReal - w s.toNNReal)⁻¹ = ∫ s in (0 : ℝ)..T, (Z s.toNNReal)⁻¹ := by
        intro i hi
        have rowi := rowR i
        rw [hi] at rowi
        have h1 := loewner_le rowi.cont rowZ.cont rowi.int rowZ.int rowi.eq rowZ.eq le_rfl (fun r hr => (hZ0 r hr).le) rowZ.ne
        have h2 := loewner_le rowZ.cont rowi.cont rowZ.int rowi.int rowZ.eq rowi.eq le_rfl
          (fun r hr => sub_nonneg.2 (hwR _ (hlt hr.2) i)) rowi.ne
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hT] at hs
        show (vR i s.toNNReal - w s.toNNReal)⁻¹ = (Z s.toNNReal)⁻¹
        rw [le_antisymm (h1 s hs) (h2 s hs)]
      have hflip : ∀ (r : ℝ) (v : ℝ≥0 → ℝ), ∫ s in (0 : ℝ)..T, r / (w s.toNNReal - v s.toNNReal) =
          -(r * ∫ s in (0 : ℝ)..T, (v s.toNNReal - w s.toNNReal)⁻¹) := by
        intro r v
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show r / (w s.toNNReal - v s.toNNReal) = -(r * (v s.toNNReal - w s.toNNReal)⁻¹)
        rw [← neg_sub (v s.toNNReal), div_neg, div_eq_mul_inv]
      set JZ : ℝ := ∫ s in (0 : ℝ)..T, (Z s.toNNReal)⁻¹ with hJZ
      have e1 := rowZ.eq T hm
      have e2 := hweq T hTζ
      simp only [hflip, Finset.sum_neg_distrib] at e2
      have e3 : ∑ i, ρR i * ∫ s in (0 : ℝ)..T, (vR i s.toNNReal - w s.toNNReal)⁻¹ =
          (∑ i with xR i ≠ y, ρR i * ∫ s in (0 : ℝ)..T, (vR i s.toNNReal - w s.toNNReal)⁻¹) +
            ((∑ i with xR i ≤ y, ρR i) - ∑ i with xR i < y, ρR i) * JZ := by
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
        simp only [Finset.sum_filter]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy (xR i) y with h | h | h
        · simp [h, h.le, h.ne]
        · simp [h, hsame i h, hJZ]
        · simp [h.not_ge, h.not_gt, h.ne']
      have jZ : IntervalIntegrable (fun s : ℝ => (Z s.toNNReal)⁻¹) volume 0 T := rowZ.int
      have e4 : ∫ s in (0 : ℝ)..T, further xR y ρL ρR (w s.toNNReal) (fun i => vL i s.toNNReal) (fun i => vR i s.toNNReal) =
          (∑ i, ρL i * ∫ s in (0 : ℝ)..T, (vL i s.toNNReal - w s.toNNReal)⁻¹) +
            ∑ i with xR i ≠ y, ρR i * ∫ s in (0 : ℝ)..T, (vR i s.toNNReal - w s.toNNReal)⁻¹ := by
        rw [← eL, ← eR]
        exact intervalIntegral.integral_add jL jR
      rw [intervalIntegral.integral_add (jZ.const_mul _) jS, intervalIntegral.integral_const_mul, e4]
      simp only [Real.toNNReal_coe] at e1
      rw [e3] at e2
      linarith
  have h1 := manyUpto hR0 fun T hT => (key T hT).1
  exact ⟨h1.1, h1.2, fun T hT => (key T hT).2⟩

end IGBlueprint.Lib.BoundaryPoint.Many
