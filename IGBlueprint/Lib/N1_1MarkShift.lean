import IGBlueprint.Lib.N1_1Comp

/-!
# Node 1.1, step 4(b): the mark after the stop (IG.tex 298-305)

The real Loewner flow restarts at a time `T` in the scaled coordinates of `segDrv_of_tail`. With the
shifted, scaled driver `w'(s) = (w(T + α² s) − w(T)) / α`:
* `IsPosSol.shiftScale`: a positive solution from `y` read after `T` is a positive solution of `w'`
  from `X_T / α`;
* `IsPosSol.glue`: a positive solution up to `T` followed by one of `w'` from `X_T / α` is a
  positive solution up to `T + α² t`;
* **`rightImg_shiftScale`**: the geometric image restarts,
  `rightImg w' ((V_T − w_T)/α) t = (V_{T + α² t} − w_T) / α` for `V = rightImg w x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open InteractingSLE.MartChar.RealFlow

/-- The shifted and scaled driver `s ↦ (w(T + α² s) − w(T)) / α`. -/
def shiftScale (w : ℝ → ℝ) (T α : ℝ) (s : ℝ) : ℝ := (w (T + α ^ 2 * s) - w T) / α

variable {w : ℝ → ℝ} {T α : ℝ}

theorem continuous_shiftScale (hw : Continuous w) : Continuous (shiftScale w T α) := by
  unfold shiftScale
  fun_prop

theorem shiftScale_zero : shiftScale w T α 0 = 0 := by simp [shiftScale]

theorem integral_shift (hα : 0 < α) (f : ℝ → ℝ) (s : ℝ) :
    ∫ q in (0 : ℝ)..s, f (T + α ^ 2 * q) = (α ^ 2)⁻¹ * ∫ u in T..T + α ^ 2 * s, f u := by
  have h := intervalIntegral.integral_comp_mul_add (f := f) (a := 0) (b := s)
    (pow_pos hα 2).ne' T
  rw [mul_zero, zero_add, smul_eq_mul] at h
  calc ∫ q in (0 : ℝ)..s, f (T + α ^ 2 * q) = ∫ q in (0 : ℝ)..s, f (α ^ 2 * q + T) := by
        simp_rw [add_comm T]
    _ = _ := by rw [h, add_comm T]

theorem intervalIntegrable_of_posSol {y t : ℝ} {X : ℝ → ℝ} (hX : IsPosSol w y t X) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) : IntervalIntegrable (fun u => 2 / X u) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (continuousOn_const.div hX.1 fun u hu => (hX.2 u hu).1.ne').mono
    (Icc_subset_Icc ha hb)

/-- **A positive solution read after `T`** solves the shifted, scaled equation. -/
theorem posSol_shiftScale (hα : 0 < α) (hT : 0 ≤ T) {y t : ℝ} (ht : 0 ≤ t) {X : ℝ → ℝ}
    (hX : IsPosSol w y (T + α ^ 2 * t) X) :
    IsPosSol (N1_1.shiftScale w T α) (X T / α) t (fun s => X (T + α ^ 2 * s) / α) := by
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  have hmaps : ∀ s ∈ Icc 0 t, T + α ^ 2 * s ∈ Icc 0 (T + α ^ 2 * t) := fun s hs =>
    ⟨by have := mul_nonneg hα2.le hs.1; linarith,
      by have := mul_le_mul_of_nonneg_left hs.2 hα2.le; linarith⟩
  have hTmem : T ∈ Icc 0 (T + α ^ 2 * t) := ⟨hT, by have := mul_nonneg hα2.le ht; linarith⟩
  refine ⟨?_, fun s hs => ?_⟩
  · exact (hX.1.comp (by fun_prop : Continuous fun s : ℝ => T + α ^ 2 * s).continuousOn
      fun s hs => hmaps s hs).div_const α
  · obtain ⟨hpos, heq⟩ := hX.2 _ (hmaps s hs)
    obtain ⟨-, heqT⟩ := hX.2 T hTmem
    refine ⟨div_pos hpos hα, ?_⟩
    have hint : ∫ r in (0 : ℝ)..s, 2 / (X (T + α ^ 2 * r) / α) =
        α⁻¹ * ∫ u in T..T + α ^ 2 * s, 2 / X u := by
      have e : ∀ r, 2 / (X (T + α ^ 2 * r) / α) = α * (2 / X (T + α ^ 2 * r)) := fun r => by
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      simp_rw [e]
      rw [intervalIntegral.integral_const_mul, integral_shift hα (fun u => 2 / X u)]
      field_simp
    have hI1 := intervalIntegrable_of_posSol hX le_rfl hT hTmem.2
    have hI2 : IntervalIntegrable (fun u => 2 / X u) volume T (T + α ^ 2 * s) :=
      intervalIntegrable_of_posSol hX hT
        (by have := mul_nonneg hα2.le hs.1; linarith) (hmaps s hs).2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    show X (T + α ^ 2 * s) / α = X T / α - N1_1.shiftScale w T α s +
      ∫ r in (0 : ℝ)..s, 2 / (X (T + α ^ 2 * r) / α)
    rw [hint, N1_1.shiftScale, heq, ← hsplit, heqT]
    field_simp
    ring

/-- The glued solution: `X` up to `T`, then `α X'((r − T)/α²)`. -/
def glueSol (X X' : ℝ → ℝ) (T α : ℝ) (r : ℝ) : ℝ :=
  if r ≤ T then X r else α * X' ((r - T) / α ^ 2)

theorem glueSol_of_le {X X' : ℝ → ℝ} {r : ℝ} (hr : r ≤ T) : glueSol X X' T α r = X r := by
  simp only [glueSol, hr, ↓reduceIte]

theorem glueSol_shift {X X' : ℝ → ℝ} (hα : 0 < α) (h0 : X T = α * X' 0) {s : ℝ} (hs : 0 ≤ s) :
    glueSol X X' T α (T + α ^ 2 * s) = α * X' s := by
  rcases hs.eq_or_lt with rfl | hpos
  · rw [mul_zero, add_zero, glueSol_of_le le_rfl, h0]
  · have : ¬ T + α ^ 2 * s ≤ T := by have := mul_pos (pow_pos hα 2) hpos; linarith
    simp only [glueSol, this, ↓reduceIte]
    congr 2
    field_simp
    ring

/-- **Gluing positive solutions.** -/
theorem posSol_glue (hw : Continuous w) (hα : 0 < α) (hT : 0 ≤ T) {y t : ℝ} (ht : 0 ≤ t)
    {X X' : ℝ → ℝ} (hX : IsPosSol w y T X) (hX' : IsPosSol (shiftScale w T α) (X T / α) t X') :
    IsPosSol w y (T + α ^ 2 * t) (glueSol X X' T α) := by
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  have hTt : T ≤ T + α ^ 2 * t := by have := mul_nonneg hα2.le ht; linarith
  have hX'0 : X' 0 = X T / α := by
    have := (hX'.2 0 ⟨le_rfl, ht⟩).2
    rwa [shiftScale_zero, intervalIntegral.integral_same, sub_zero, add_zero] at this
  have h0 : X T = α * X' 0 := by rw [hX'0, mul_div_cancel₀ _ hα.ne']
  set Z := glueSol X X' T α with hZdef
  -- the time after `T` in the scaled clock
  have hsof : ∀ r ∈ Icc T (T + α ^ 2 * t), (r - T) / α ^ 2 ∈ Icc 0 t ∧
      T + α ^ 2 * ((r - T) / α ^ 2) = r := fun r hr => by
    refine ⟨⟨div_nonneg (by linarith [hr.1]) hα2.le, ?_⟩, by field_simp; ring⟩
    rw [div_le_iff₀ hα2]
    linarith [hr.2]
  have hpos : ∀ r ∈ Icc 0 (T + α ^ 2 * t), 0 < Z r := fun r hr => by
    by_cases hrT : r ≤ T
    · rw [hZdef, glueSol_of_le hrT]
      exact (hX.2 r ⟨hr.1, hrT⟩).1
    · obtain ⟨hs, hrs⟩ := hsof r ⟨(not_le.1 hrT).le, hr.2⟩
      rw [← hrs, hZdef, glueSol_shift hα h0 hs.1]
      exact mul_pos hα (hX'.2 _ hs).1
  have hcont : ContinuousOn Z (Icc 0 (T + α ^ 2 * t)) := by
    rw [← Icc_union_Icc_eq_Icc hT hTt]
    have hg : ContinuousOn (fun r => α * X' ((r - T) / α ^ 2)) (Icc T (T + α ^ 2 * t)) :=
      continuousOn_const.mul (hX'.1.comp (by fun_prop) fun r hr => (hsof r hr).1)
    have hg' : ContinuousOn Z (Icc T (T + α ^ 2 * t)) := by
      refine hg.congr fun r hr => ?_
      obtain ⟨hs, hrs⟩ := hsof r hr
      conv_lhs => rw [← hrs]
      exact glueSol_shift hα h0 hs.1
    exact ContinuousOn.union_of_isClosed (hX.1.congr fun r hr => glueSol_of_le hr.2) hg'
      isClosed_Icc isClosed_Icc
  have hII : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T + α ^ 2 * t →
      IntervalIntegrable (fun u => 2 / Z u) volume a b := fun a b ha hab hb => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (continuousOn_const.div hcont fun u hu => (hpos u hu).ne').mono (Icc_subset_Icc ha hb)
  have hlow : ∀ r ∈ Icc 0 T, ∫ u in (0 : ℝ)..r, 2 / Z u = ∫ u in (0 : ℝ)..r, 2 / X u :=
    fun r hr => intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hr.1] at hu
      simp only [hZdef, glueSol_of_le (hu.2.trans hr.2)]
  refine ⟨hcont, fun r hr => ⟨hpos r hr, ?_⟩⟩
  by_cases hrT : r ≤ T
  · rw [hZdef, glueSol_of_le hrT, ← hZdef, hlow r ⟨hr.1, hrT⟩]
    exact (hX.2 r ⟨hr.1, hrT⟩).2
  · obtain ⟨hs, hrs⟩ := hsof r ⟨(not_le.1 hrT).le, hr.2⟩
    set s := (r - T) / α ^ 2 with hsdef
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hII 0 T le_rfl hT hTt)
      (hII T r hT (not_le.1 hrT).le hr.2)
    have hupper : ∫ u in T..r, 2 / Z u = α * ∫ q in (0 : ℝ)..s, 2 / X' q := by
      have h1 := integral_shift (T := T) hα (fun u => 2 / Z u) s
      rw [hrs] at h1
      have h2 : ∫ q in (0 : ℝ)..s, 2 / Z (T + α ^ 2 * q) = ∫ q in (0 : ℝ)..s, 2 / (α * X' q) :=
        intervalIntegral.integral_congr fun q hq => by
          rw [uIcc_of_le hs.1] at hq
          simp only [hZdef, glueSol_shift hα h0 hq.1]
      rw [h2] at h1
      have e : ∀ q, 2 / (α * X' q) = α⁻¹ * (2 / X' q) := fun q => by
        rw [div_mul_eq_div_div_swap, div_eq_inv_mul (2 / X' q)]
      simp_rw [e] at h1
      rw [intervalIntegral.integral_const_mul] at h1
      field_simp at h1
      linarith
    have hXs := (hX'.2 s hs).2
    have hXT := (hX.2 T ⟨hT, le_rfl⟩).2
    rw [← hrs, hZdef, glueSol_shift hα h0 hs.1, ← hZdef, hrs, ← hsplit, hupper,
      hlow T ⟨hT, le_rfl⟩, hXs, shiftScale, hrs]
    rw [hXT] at h0 ⊢
    field_simp
    ring

/-- **The geometric image restarts.** With `w' = shiftScale w T α`,
`rightImg w' ((V_T − w_T)/α) t = (V_{T + α² t} − w_T)/α` for `V = rightImg w x`. -/
theorem rightImg_shiftScale (hw : Continuous w) (hα : 0 < α) (hT : 0 ≤ T) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    rightImg (shiftScale w T α) ((rightImg w x T - w T) / α) t =
      (rightImg w x (T + α ^ 2 * t) - w T) / α := by
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  have hTt : T ≤ T + α ^ 2 * t := by have := mul_nonneg hα2.le ht; linarith
  have hTt0 : 0 ≤ T + α ^ 2 * t := hT.trans hTt
  set w' := shiftScale w T α with hw'def
  have hw' : Continuous w' := continuous_shiftScale hw
  set v := (rightImg w x T - w T) / α with hvdef
  -- forward: an alive point read after `T`
  have fwd : ∀ y, Alive w y (T + α ^ 2 * t) → Alive w' (cflow w y T / α) t ∧
      gImg w' (cflow w y T / α) t = (gImg w y (T + α ^ 2 * t) - w T) / α := fun y hy => by
    have hP := hy.isPosSol hw
    have hQ := posSol_shiftScale hα hT ht hP
    refine ⟨⟨_, hQ⟩, ?_⟩
    unfold gImg
    rw [cflow_eq_of_isPosSol hw' hQ ⟨ht, le_rfl⟩, hw'def, shiftScale]
    ring
  -- backward: gluing
  have bwd : ∀ y, Alive w y T → Alive w' (cflow w y T / α) t →
      Alive w y (T + α ^ 2 * t) ∧
        gImg w y (T + α ^ 2 * t) = w T + α * gImg w' (cflow w y T / α) t := fun y hy hy' => by
    have hP := hy.isPosSol hw
    have hQ := hy'.isPosSol hw'
    have hZ := posSol_glue hw hα hT ht hP hQ
    refine ⟨⟨_, hZ⟩, ?_⟩
    have hX'0 : cflow w y T = α * cflow w' (cflow w y T / α) 0 := by
      have := (hQ.2 0 ⟨le_rfl, ht⟩).2
      rw [hw'def, shiftScale_zero, intervalIntegral.integral_same, sub_zero, add_zero] at this
      rw [this, mul_div_cancel₀ _ hα.ne']
    unfold gImg
    rw [cflow_eq_of_isPosSol hw hZ ⟨hTt0, le_rfl⟩, glueSol_shift hα hX'0 ht, hw'def, shiftScale]
    field_simp
    ring
  apply le_antisymm
  · rw [le_div_iff₀ hα]
    have key : α * rightImg w' v t + w T ≤ rightImg w x (T + α ^ 2 * t) := by
      refine le_csInf (imgSet_nonempty hw x hTt0) fun g ⟨y, hxy, hy, hg⟩ => ?_
      obtain ⟨hA, hG⟩ := fwd y hy
      have hvy : v ≤ cflow w y T / α := by
        rw [hvdef]
        refine div_le_div_of_nonneg_right ?_ hα.le
        have := rightImg_le_gImg hw hT hxy (hy.mono hTt)
        unfold gImg at this
        linarith
      have hle : rightImg w' v t ≤ gImg w' (cflow w y T / α) t := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hA' : Alive w' (cflow w y T / α + ε) t := hA.of_le hw' (by linarith) ht
        have h1 := rightImg_le_gImg hw' ht (show v < cflow w y T / α + ε by linarith) hA'
        have h2 := abs_gImg_sub_le hw' ht hA hA'
        rw [add_sub_cancel_left, abs_of_pos hε] at h2
        linarith [le_abs_self (gImg w' (cflow w y T / α + ε) t - gImg w' (cflow w y T / α) t)]
      rw [← hg]
      have := mul_le_mul_of_nonneg_left hle hα.le
      rw [hG] at this
      field_simp at this
      linarith
    linarith
  · rw [div_le_iff₀ hα]
    have key : rightImg w x (T + α ^ 2 * t) - w T ≤ α * rightImg w' v t := by
      rw [← div_le_iff₀' hα]
      refine le_csInf (imgSet_nonempty hw' v ht) fun g' ⟨y', hvy', hy', hg'⟩ => ?_
      rw [← hg', div_le_iff₀' hα]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hM : rightImg w x T ≤ α * y' + w T := by
        have := (div_lt_iff₀ hα).1 (hvdef ▸ hvy')
        linarith
      obtain ⟨y, hxy, hyA, hMy, hyM⟩ := exists_alive_gImg_mem hw hT hε hM
      unfold gImg at hMy hyM
      have hy'' : y' ≤ cflow w y T / α := by
        rw [le_div_iff₀ hα]
        linarith
      have hA'' : Alive w' (cflow w y T / α) t := hy'.of_le hw' hy'' ht
      obtain ⟨hA2, hG2⟩ := bwd y hyA hA''
      have h1 := rightImg_le_gImg hw hTt0 hxy hA2
      have h2 := abs_gImg_sub_le hw' ht hy' hA''
      have h3 : gImg w' (cflow w y T / α) t - gImg w' y' t ≤ cflow w y T / α - y' := by
        rw [abs_of_nonneg (sub_nonneg.2 hy'')] at h2
        exact (le_abs_self _).trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 hα.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hα.ne'] at h4
      linarith
    linarith

end IGBlueprint.Lib.N1_1
