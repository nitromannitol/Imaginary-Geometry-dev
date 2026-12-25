import MoT.S03F3B

/-!
# F3, part C: the size of the modes

Almost surely the family of the modes is `Tame`, and its integrals over disks are summable with the
weight `n^{-2}` (`Fine`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

/-! ## A tail bound for Brownian motion -/

theorem wiener_sup (γ : ℝ) (T : ℝ≥0) (hγ : γ ^ 2 * T = 1) {D : Set ℝ≥0} (hD : D.Countable)
    (hDT : ∀ t ∈ D, t ≤ T) (l : ℝ) :
    wiener {w | ∃ t ∈ D, l < γ * w t} ≤
      ENNReal.ofReal ((1 + 2 * √(Real.exp 1 - 1)) * Real.exp (1 / 2) * Real.exp (-l)) := by
  have hB : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener.toIsPreBrownianReal
  have h := QuantumZipper.E6.lintegral_iSup_expMart_le hB γ T hD hDT
  rw [hγ] at h
  set S : HalfPath → ℝ≥0∞ := fun w => ⨆ t ∈ D, ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t)) with hS
  have hSm : Measurable S := Measurable.biSup _ hD fun t _ =>
    (Real.measurable_exp.comp (((ContinuousMap.measurable_eval t).const_mul γ).sub
      measurable_const)).ennreal_ofReal
  have hsub : {w : HalfPath | ∃ t ∈ D, l < γ * w t} ⊆ {w | ENNReal.ofReal (Real.exp (l - 1 / 2)) ≤ S w} := by
    rintro w ⟨t, ht, hl⟩
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (le_iSup₂_of_le (f := fun t (_ : t ∈ D) => ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))) t ht le_rfl)
    have h1 : γ ^ 2 * (t : ℝ) ≤ γ ^ 2 * T :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hDT t ht)) (sq_nonneg _)
    rw [hγ] at h1
    linarith
  refine (measure_mono hsub).trans ?_
  have hm := mul_meas_ge_le_lintegral (μ := wiener) hSm (ENNReal.ofReal (Real.exp (l - 1 / 2)))
  have hpos : ENNReal.ofReal (Real.exp (l - 1 / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h2 : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal √(Real.exp 1 - 1) =
      ENNReal.ofReal (1 + 2 * √(Real.exp 1 - 1)) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul zero_le_two]
    simp
  have h3 : wiener {w | ENNReal.ofReal (Real.exp (l - 1 / 2)) ≤ S w} ≤
      ENNReal.ofReal (1 + 2 * √(Real.exp 1 - 1)) / ENNReal.ofReal (Real.exp (l - 1 / 2)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hm.trans (h.trans h2.le)
  refine h3.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 1
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The constant of the tail bound. -/
def tailK : ℝ := 2 * ((1 + 2 * √(Real.exp 1 - 1)) * Real.exp (1 / 2))

theorem tailK_nonneg : 0 ≤ tailK := by unfold tailK; positivity

theorem wiener_tail {T : ℝ≥0} (hT : 0 < T) (l : ℝ) :
    wiener {w | ∃ t ≤ T, l * √T < |w t|} ≤ ENNReal.ofReal (tailK * Real.exp (-l)) := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 hT'
  set D : Set ℝ≥0 := range (TopologicalSpace.denseSeq ℝ≥0) ∩ Iio T with hD
  have hDc : D.Countable := (countable_range _).mono inter_subset_left
  have hDT : ∀ t ∈ D, t ≤ T := fun t ht => le_of_lt ht.2
  have hsub : {w : HalfPath | ∃ t ≤ T, l * √T < |w t|} ⊆
      {w | ∃ t ∈ D, l < (1 / √T) * w t} ∪ {w | ∃ t ∈ D, l < (-(1 / √T)) * w t} := by
    rintro w ⟨t, ht, hl⟩
    have hO : IsOpen {t : ℝ≥0 | l * √T < |w t|} := isOpen_lt continuous_const w.continuous.abs
    have htc : t ∈ closure (Iio T) := by
      have e : closure (Iio T) = Iic T := closure_Iio' ⟨0, hT⟩
      rw [e]; exact ht
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 htc _ hO hl
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      (hO.inter isOpen_Iio) ⟨s, hs1, hs2⟩ |>.elim fun n hn =>
        (⟨_, hn, mem_range_self n⟩ : ∃ r, (l * √T < |w r| ∧ r < T) ∧ r ∈ range (TopologicalSpace.denseSeq ℝ≥0))
    rcases abs_cases (w r) with ⟨h, -⟩ | ⟨h, -⟩
    · left
      refine ⟨r, ⟨hr3, hr2⟩, ?_⟩
      rw [h] at hr1
      rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hs]; exact hr1
    · right
      refine ⟨r, ⟨hr3, hr2⟩, ?_⟩
      rw [h] at hr1
      rw [neg_mul, ← mul_neg, one_div, ← div_eq_inv_mul, lt_div_iff₀ hs]; exact hr1
  have hg : (1 / √(T : ℝ)) ^ 2 * T = 1 := by
    rw [div_pow, Real.sq_sqrt hT'.le, one_pow]; field_simp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (wiener_sup _ T hg hDc hDT l) (wiener_sup _ T (by rw [neg_sq]; exact hg) hDc hDT l)).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; unfold tailK; ring

/-! ## One mode -/

/-- The mode exceeds the level `e √v` on `[-R, R]`. -/
def bigSet (v R : ℝ) : Set C(ℝ, ℝ) := {X | ∃ x, |x| ≤ R ∧ √v * Real.exp 1 < |X x|}

theorem measurableSet_bigSet (v R : ℝ) : MeasurableSet (bigSet v R) := by
  have h : IsClosed (bigSet v R)ᶜ := by
    have e : (bigSet v R)ᶜ = ⋂ x ∈ Icc (-R) R, {X : C(ℝ, ℝ) | |X x| ≤ √v * Real.exp 1} := by
      ext X; simp [bigSet, abs_le]
    rw [e]
    exact isClosed_biInter fun x _ => isClosed_le (continuous_eval_const x).abs continuous_const
  exact h.measurableSet.of_compl

theorem mode_tail {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) (R : ℕ) :
    modeLaw v n (bigSet v R) ≤ ENNReal.ofReal ((2 * n * R + 1) * (tailK * Real.exp (-√n))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold modeLaw
  rw [Measure.map_apply (measurable_modePath v n) (measurableSet_bigSet v R)]
  let T : ℤ → ℝ≥0 := fun k => (Real.exp (2 * ((k : ℝ) + 1))).toNNReal
  have hTc : ∀ k, ((T k : ℝ≥0) : ℝ) = Real.exp (2 * ((k : ℝ) + 1)) := fun k =>
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hTs : ∀ k, √(T k : ℝ) = Real.exp ((k : ℝ) + 1) := fun k => by
    rw [hTc, show 2 * ((k : ℝ) + 1) = ((k : ℝ) + 1) + ((k : ℝ) + 1) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hTp : ∀ k, 0 < T k := fun k => Real.toNNReal_pos.2 (Real.exp_pos _)
  have hsub : modePath v n ⁻¹' bigSet v R ⊆
      ⋃ k ∈ Finset.Icc (-((n * R : ℕ) : ℤ)) ((n * R : ℕ) : ℤ), {w | ∃ t ≤ T k, √n * √(T k) < |w t|} := by
    rintro w ⟨x, hx, hl⟩
    change √v * Real.exp 1 < |√(v / n) * (Real.exp (-(n * x)) * w (Real.exp (2 * (n * x))).toNNReal)| at hl
    set s : ℝ := n * x with hsdef
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have h1 : Real.exp 1 * √n < Real.exp (-s) * |w (Real.exp (2 * s)).toNNReal| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_div hv, div_mul_eq_mul_div, lt_div_iff₀ hsn, mul_assoc] at hl
      have h0 : 0 ≤ √v := Real.sqrt_nonneg v
      exact lt_of_mul_lt_mul_left hl h0
    have hk1 := Int.floor_le s
    have hk2 := (Int.lt_floor_add_one s).le
    have hs : |s| ≤ ((n * R : ℕ) : ℝ) := by
      rw [hsdef, abs_mul, abs_of_pos hn']; push_cast; gcongr
    rw [abs_le] at hs
    refine mem_iUnion₂.2 ⟨⌊s⌋, Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast at hs ⊢; exact hs.1),
      Int.floor_le_iff.2 (by push_cast at hs ⊢; linarith [hs.2])⟩, (Real.exp (2 * s)).toNNReal, ?_, ?_⟩
    · exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by linarith))
    · rw [hTs]
      have h2 : Real.exp s * (Real.exp 1 * √n) < |w (Real.exp (2 * s)).toNNReal| := by
        have := mul_lt_mul_of_pos_left h1 (Real.exp_pos s)
        rwa [← mul_assoc (Real.exp s) (Real.exp (-s)), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          one_mul] at this
      refine lt_of_le_of_lt ?_ h2
      rw [← mul_assoc, ← Real.exp_add, mul_comm]
      gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => wiener_tail (hTp k) √n).trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
    ENNReal.ofReal_mul (p := (2 * n * R + 1 : ℝ)) (by positivity)]
  congr 1
  rw [show ((n * R : ℕ) : ℤ) + 1 - -((n * R : ℕ) : ℤ) = ((2 * n * R + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast, ← ENNReal.ofReal_natCast]
  congr 1; push_cast; ring

theorem tail_le (n : ℕ) (hn : 0 < n) (R : ℕ) :
    (2 * n * R + 1) * (tailK * Real.exp (-√n)) ≤ ((2 * R + 1) * (720 * tailK)) * (1 / (n : ℝ) ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.pow_div_factorial_le_exp _ hsn.le 6
  have h2 : √(n : ℝ) ^ 6 = (n : ℝ) ^ 3 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  rw [h2] at h1
  have h3 : Real.exp (-√n) ≤ 720 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    simpa [Nat.factorial] using h1
  have h4 : (2 * n * R + 1 : ℝ) ≤ (2 * R + 1) * n := by nlinarith
  calc _ ≤ ((2 * R + 1) * n) * (tailK * (720 / (n : ℝ) ^ 3)) :=
        mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 tailK_nonneg)
          (mul_nonneg tailK_nonneg (Real.exp_pos _).le) (by positivity)
    _ = _ := by field_simp

/-! ## The family -/

section Family
variable {ι : Type} [Countable ι] {fr : ι → ℕ} {v : ℝ}

/-- The law of the family: independent modes, the frequency of `i` being `fr i + 1`. -/
def famLaw (v : ℝ) (fr : ι → ℕ) : Measure (ι → C(ℝ, ℝ)) :=
  Measure.infinitePi fun i => modeLaw v (fr i + 1)

theorem prob_mode (hv : 0 ≤ v) (n : ℕ) : IsProbabilityMeasure (modeLaw v (n + 1)) :=
  (gpath_mode hv n.succ_pos).prob

instance prob_modeLaw (v : ℝ) (n : ℕ) : IsProbabilityMeasure (modeLaw v n) := by
  unfold modeLaw; infer_instance

instance : IsProbabilityMeasure (famLaw v fr) := by unfold famLaw; infer_instance

omit [Countable ι] in
theorem fam_eval (i : ι) : MeasurePreserving (fun a : ι → C(ℝ, ℝ) => a i) (famLaw v fr) (modeLaw v (fr i + 1)) :=
  measurePreserving_eval_infinitePi _ i

theorem ae_tame (hv : 0 ≤ v) (hs : Summable fun i => 1 / ((fr i : ℝ) + 1) ^ 2) :
    ∀ᵐ a ∂famLaw v fr, Tame fr a := by
  have h : ∀ R : ℕ, ∀ᵐ a ∂famLaw v fr, {i | a i ∈ bigSet v R}.Finite := by
    intro R
    refine ae_finite_setOfPred_mem (s := fun i => {a : ι → C(ℝ, ℝ) | a i ∈ bigSet v R}) ?_
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun i =>
      ENNReal.ofReal (((2 * R + 1) * (720 * tailK)) * (1 / ((fr i : ℝ) + 1) ^ 2))) fun i => ?_)
    · exact (hs.mul_left _).tsum_ofReal_ne_top
    · have := (fam_eval (v := v) (fr := fr) i).measure_preimage (measurableSet_bigSet v R).nullMeasurableSet
      refine this.le.trans ((mode_tail hv (Nat.succ_pos _) R).trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 := tail_le (fr i + 1) (Nat.succ_pos _) R
      push_cast at h1 ⊢
      exact h1
  filter_upwards [ae_all_iff.2 h] with a ha R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hb : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |x| ≤ R → |a i x| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn (a i).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x (abs_le.1 hx)).trans (le_max_left _ _)⟩
  choose B hB0 hB using hb
  refine ⟨fun i => if a i ∈ bigSet v N then B i else √v * Real.exp 1, fun i x hx => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hB i x hx
    · by_contra hc
      exact hi ⟨x, hx.trans hN, not_le.1 hc⟩
  · refine (summable_congr_cofinite ?_).2 (hs.mul_left (√v * Real.exp 1))
    filter_upwards [(ha N).compl_mem_cofinite] with i hi
    have hi' : a i ∉ bigSet v N := hi
    rw [ite_eq_right hi', mul_one_div]

/-- The modes can be integrated over disks, and the integrals are summable with weight `n^{-2}`. -/
def Fine (fr : ι → ℕ) (a : ι → C(ℝ, ℝ)) : Prop :=
  ∀ R : ℕ, (∀ i, IntegrableOn (fun z : ℂ => a i (Real.log ‖z‖)) (Metric.ball 0 R)) ∧
    Summable fun i => (∫ z in Metric.ball (0 : ℂ) R, |a i (Real.log ‖z‖)|) / ((fr i : ℝ) + 1) ^ 2

end Family

end MoT.S03F3
