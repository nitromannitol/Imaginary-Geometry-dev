import IGBlueprint.S29PhaseData

/-!
# Node 29.16: the phases

Arithmetic of `modHeight`; the Haar law on the generated phases exists and is unique
(`exists_unique_haar`); for an irrational ratio it is the uniform law (`haar_uniform`); the reduced
uniform sample has a nonzero first Fourier coefficient and is not invariant (`fourier_reduced`,
`reduced_not_invariant`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N29_16Fin

open IGBlueprint

variable {P r : ℝ}

/-! ### Representatives -/

theorem modHeight_eq (hP : 0 < P) (x : ℝ) : modHeight P x = Int.fract (x / P) * P := by
  unfold modHeight Int.fract
  rw [sub_mul, div_mul_cancel₀ _ hP.ne', mul_comm P]

theorem modHeight_mem (hP : 0 < P) (x : ℝ) : modHeight P x ∈ Ico 0 P := by
  rw [modHeight_eq hP]
  have h1 := Int.fract_nonneg (x / P)
  have h2 := Int.fract_lt_one (x / P)
  exact ⟨by positivity, by nlinarith⟩

theorem modHeight_of_mem (hP : 0 < P) {x : ℝ} (h : x ∈ Ico 0 P) : modHeight P x = x := by
  rw [modHeight_eq hP, Int.fract_eq_self.2 ⟨div_nonneg h.1 hP.le, (div_lt_one hP).2 h.2⟩,
    div_mul_cancel₀ _ hP.ne']

theorem modHeight_add_int (hP : 0 < P) (x : ℝ) (n : ℤ) :
    modHeight P (x + n * P) = modHeight P x := by
  rw [modHeight_eq hP, modHeight_eq hP, add_div, mul_div_cancel_right₀ _ hP.ne',
    Int.fract_add_intCast]

theorem modHeight_spec (P x : ℝ) : ∃ n : ℤ, modHeight P x = x + n * P :=
  ⟨-⌊x / P⌋, by unfold modHeight; push_cast; ring⟩

theorem modHeight_add_left (hP : 0 < P) (x y : ℝ) :
    modHeight P (modHeight P x + y) = modHeight P (x + y) := by
  obtain ⟨n, hn⟩ := modHeight_spec P x
  rw [hn, show x + n * P + y = x + y + n * P by ring, modHeight_add_int hP]

theorem modHeight_add_right (hP : 0 < P) (x y : ℝ) :
    modHeight P (x + modHeight P y) = modHeight P (x + y) := by
  rw [add_comm, modHeight_add_left hP, add_comm]

theorem measurable_modHeight (P : ℝ) : Measurable (modHeight P) := by
  unfold modHeight
  exact measurable_id.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const P))))

theorem measurable_turn (P a : ℝ) : Measurable fun v => modHeight P (v + a) :=
  (measurable_modHeight P).comp (measurable_id.add_const a)

theorem mem_generated (hP : 0 < P) (r : ℝ) (n : ℤ) : modHeight P (n * r) ∈ generatedPhases P r :=
  ⟨modHeight_mem hP _, subset_closure ⟨n, rfl⟩⟩

/-! ### Uniqueness -/

/-- Convolution of two invariant laws gives either of them. -/
theorem haar_unique {μ ν : Measure ℝ} (hμ : HaarPhases P r μ) (hν : HaarPhases P r ν) : μ = ν := by
  obtain ⟨m1, m2, m3⟩ := hμ
  obtain ⟨n1, n2, n3⟩ := hν
  have hf : Measurable fun x : ℝ × ℝ => modHeight P (x.1 + x.2) :=
    (measurable_modHeight P).comp (measurable_fst.add measurable_snd)
  refine Measure.ext fun s hs => ?_
  have h1 : (μ.prod ν).map (fun x => modHeight P (x.1 + x.2)) s = μ s := by
    rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs)]
    have : ∀ᵐ a ∂ν, μ ((fun v => (v, a)) ⁻¹' ((fun x : ℝ × ℝ => modHeight P (x.1 + x.2)) ⁻¹' s)) =
        μ s := by
      filter_upwards [n2] with a ha
      conv_rhs => rw [← m3 a ha]
      rw [Measure.map_apply (measurable_turn P a) hs]; rfl
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  have h2 : (μ.prod ν).map (fun x => modHeight P (x.1 + x.2)) s = ν s := by
    rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
    have : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' ((fun x : ℝ × ℝ => modHeight P (x.1 + x.2)) ⁻¹' s)) =
        ν s := by
      filter_upwards [m2] with a ha
      conv_rhs => rw [← n3 a ha]
      rw [Measure.map_apply (measurable_turn P a) hs]
      simp only [preimage, mem_ofPred_eq, add_comm a]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  rw [← h1, h2]

/-! ### The irrational case -/

theorem generated_irrational (hP : 0 < P) (h : ¬∃ q : ℚ, r / P = q) :
    generatedPhases P r = Ico 0 P := by
  refine Subset.antisymm inter_subset_left fun x hx => ⟨hx, ?_⟩
  have hd : Dense (AddSubgroup.closure {r, P} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 fun ⟨q, hq⟩ => h ⟨q, hq.symm⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, hyS⟩ := hd.exists_between (show x < min (x + ε) P from lt_min (by linarith) hx.2)
  obtain ⟨n, m, hnm⟩ := AddSubgroup.mem_closure_pair.1 hy
  refine ⟨y, ⟨n, ?_⟩, ?_⟩
  · rw [zsmul_eq_mul, zsmul_eq_mul] at hnm
    show modHeight P (n * r) = y
    rw [← modHeight_add_int hP (n * r) m, hnm]
    exact modHeight_of_mem hP ⟨hx.1.trans hyS.1.le, hyS.2.trans_le (min_le_right _ _)⟩
  · have := hyS.2.trans_le (min_le_left (x + ε) P)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyS.1]

theorem uniform_eq (r : ℝ) :
    uniformHeight r = (ENNReal.ofReal r)⁻¹ • volume.restrict (Ico 0 r) := by
  unfold uniformHeight normalize
  rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]

theorem isProb_uniform (hr : 0 < r) : IsProbabilityMeasure (uniformHeight r) := ⟨by
  rw [uniform_eq r, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel (by simpa using hr) ENNReal.ofReal_ne_top]⟩

theorem ae_uniform_mem (r : ℝ) : ∀ᵐ v ∂uniformHeight r, v ∈ Ico 0 r := by
  rw [uniform_eq r]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ico) _

theorem uniform_invariant (hP : 0 < P) (a : ℝ) :
    (uniformHeight P).map (fun v => modHeight P (v + a)) = uniformHeight P := by
  have hm : Measurable fun v => modHeight P (v + a) :=
    (measurable_modHeight P).comp (measurable_id.add_const a)
  rw [uniform_eq P, Measure.map_smul (hf := hm.aemeasurable)]
  congr 1
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  set S := modHeight P ⁻¹' s with hS
  have hSm : MeasurableSet S := measurable_modHeight P hs
  have e1 : (fun v => modHeight P (v + a)) ⁻¹' s ∩ Ico 0 P = (fun v => v + a) ⁻¹' (S ∩ Ico a (a + P)) := by
    ext v
    simp only [hS, mem_inter_iff, mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have e2 : s ∩ Ico 0 P = S ∩ Ico 0 (0 + P) := by
    ext v
    simp only [hS, mem_inter_iff, mem_preimage, zero_add]
    exact and_congr_left fun h => by rw [modHeight_of_mem hP h]
  rw [e1, e2, measure_preimage_add_right]
  have hio : ∀ t : ℝ, volume (S ∩ Ico t (t + P)) = volume (S ∩ Ioc t (t + P)) := fun t =>
    measure_congr (EventuallyEqSet.inter (EventuallyEq.refl _ _) Ico_ae_eq_Ioc)
  rw [hio, hio]
  refine (isAddFundamentalDomain_Ioc hP a).measure_set_eq (isAddFundamentalDomain_Ioc hP 0)
    hSm fun g => ?_
  obtain ⟨g, n, rfl⟩ := g
  ext v
  show modHeight P (n • P + v) ∈ s ↔ modHeight P v ∈ s
  rw [zsmul_eq_mul, add_comm, modHeight_add_int hP]

theorem haar_uniform (hP : 0 < P) (h : ¬∃ q : ℚ, r / P = q) : HaarPhases P r (uniformHeight P) :=
  ⟨isProb_uniform hP, by rw [generated_irrational hP h]; exact ae_uniform_mem P,
    fun a _ => uniform_invariant hP a⟩

/-! ### The rational case -/

theorem haar_rational (hP : 0 < P) {q : ℚ} (h : r / P = q) : ∃ μ, HaarPhases P r μ := by
  obtain ⟨b, hb⟩ : ∃ b, q.den = b + 1 := Nat.exists_eq_succ_of_ne_zero q.den_ne_zero
  have hbr : ((b + 1 : ℕ) : ℝ) * r = q.num * P := by
    have h1 : (q : ℝ) = q.num / (b + 1 : ℕ) := by rw [← hb]; exact_mod_cast (Rat.num_div_den q).symm
    rw [h1, div_eq_div_iff hP.ne' (by positivity)] at h
    linarith
  set c : ℕ → ℝ := fun n => modHeight P (n * r) with hc
  have hcb : ∀ n, c (n + (b + 1)) = c n := fun n => by
    show modHeight P _ = modHeight P _
    rw [← modHeight_add_int hP (n * r) q.num, ← hbr]
    push_cast; congr 1; ring
  let ν : Measure ℝ := ∑ i ∈ Finset.range (b + 1), Measure.dirac (c i)
  have hstep : ∀ n : ℕ, ν.map (fun v => modHeight P (v + c n)) = ν := fun n => by
    have hm : ∀ n, Measurable fun v => modHeight P (v + c n) := fun n =>
      (measurable_modHeight P).comp (measurable_id.add_const _)
    have e1 : ν.map (fun v => modHeight P (v + c n)) =
        ∑ i ∈ Finset.range (b + 1), Measure.dirac (c (i + n)) := by
      rw [← Measure.mapₗ_apply_of_measurable (hm n), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.mapₗ_apply_of_measurable (hm n), Measure.map_dirac' (hm n)]
      congr 1
      show modHeight P (modHeight P (i * r) + modHeight P (n * r)) = modHeight P ((i + n : ℕ) * r)
      rw [modHeight_add_left hP, modHeight_add_right hP]
      push_cast; congr 1; ring
    rw [e1]
    clear e1
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, Finset.sum_range_succ, Finset.sum_range_succ' _ b]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [show i + (n + 1) = i + 1 + n by ring]
      · rw [show b + (n + 1) = n + (b + 1) by ring, hcb, zero_add]
  have hrange : (range fun n : ℤ => modHeight P (n * r)) = c '' (Finset.range (b + 1) : Set ℕ) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have h1 := Int.emod_nonneg n (show ((b + 1 : ℕ) : ℤ) ≠ 0 by positivity)
      have h2 := Int.emod_lt_of_pos n (show (0 : ℤ) < (b + 1 : ℕ) by positivity)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h1
      refine ⟨m, by rw [Finset.coe_range, mem_Iio]; omega, ?_⟩
      have h3 := Int.emod_add_mul_ediv n ((b + 1 : ℕ) : ℤ)
      rw [hm] at h3
      show modHeight P (m * r) = modHeight P (n * r)
      have h4 : (n : ℝ) * r = m * r + ((q.num * (n / ((b + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * P := by
        conv_lhs => rw [← h3]
        rw [Int.cast_mul, mul_right_comm, ← hbr]
        push_cast; ring
      rw [h4, modHeight_add_int hP]
    · rintro _ ⟨m, -, rfl⟩
      exact ⟨m, by simp [hc]⟩
  have hgen : generatedPhases P r = Ico 0 P ∩ c '' (Finset.range (b + 1) : Set ℕ) := by
    unfold generatedPhases
    rw [hrange, (((Finset.finite_toSet _).image c).isClosed).closure_eq]
  have huniv : ν univ = (b + 1 : ℕ) := by simp [ν]
  refine ⟨((b + 1 : ℕ) : ℝ≥0∞)⁻¹ • ν, ⟨?_⟩, ?_, fun a ha => ?_⟩
  · rw [Measure.smul_apply, huniv, smul_eq_mul,
      ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)]
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_finsetSum_measure_iff]
    intro i hi
    refine (ae_dirac_iff ?_).2 ?_
    · rw [hgen]
      exact measurableSet_Ico.inter ((Finset.finite_toSet _).image c).measurableSet
    · rw [hgen]; exact ⟨modHeight_mem hP _, i, by simpa using hi, rfl⟩
  · rw [hgen] at ha
    obtain ⟨-, n, -, rfl⟩ := ha
    rw [Measure.map_smul (hf := (measurable_turn P (c n)).aemeasurable), hstep]

theorem exists_unique_haar (hP : 0 < P) (r : ℝ) : ∃! μ, HaarPhases P r μ := by
  have h : ∃ μ, HaarPhases P r μ := by
    by_cases h : ∃ q : ℚ, r / P = q
    · obtain ⟨q, hq⟩ := h; exact haar_rational hP hq
    · exact ⟨_, haar_uniform hP h⟩
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, hμ, fun ν hν => haar_unique hν hμ⟩

/-! ### The reduced uniform sample -/

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_int (n : ℤ) : cis (fullTurn * n) = 1 := by
  unfold cis fullTurn
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem cis_mod (hP : 0 < P) (x : ℝ) : cis (fullTurn * modHeight P x / P) = cis (fullTurn * x / P) := by
  obtain ⟨n, hn⟩ := modHeight_spec P x
  rw [hn, show fullTurn * (x + n * P) / P = fullTurn * x / P + fullTurn * n by field_simp, cis_add,
    cis_int, mul_one]

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem fourier_reduced (hP : 0 < P) (hr : 0 < r) :
    (∫ v, cis (fullTurn * v / P) ∂(uniformHeight r).map (modHeight P)) =
      (cis (fullTurn * r / P) - 1) / ((fullTurn * r / P : ℝ) * Complex.I) := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have hc : Continuous fun v : ℝ => cis (fullTurn * v / P) := continuous_cis.comp (by fun_prop)
  rw [integral_map (measurable_modHeight P).aemeasurable hc.aestronglyMeasurable]
  simp only [cis_mod hP]
  rw [uniform_eq r, integral_smul_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr.le]
  set C : ℂ := (fullTurn / P : ℝ) * Complex.I with hC
  have hC0 : C ≠ 0 := mul_ne_zero (by exact_mod_cast (div_pos hft hP).ne') Complex.I_ne_zero
  have e1 : ∀ v : ℝ, cis (fullTurn * v / P) = Complex.exp (C * v) := fun v => by
    unfold cis; rw [hC]; congr 1; push_cast; ring
  simp only [e1]
  rw [integral_exp_mul_complex hC0, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul,
    show ((fullTurn * r / P : ℝ) : ℂ) * Complex.I = r * C by rw [hC]; push_cast; ring]
  push_cast
  field_simp

theorem reduced_not_invariant (hP : 0 < P) (hr : 0 < r) (h : ¬∃ q : ℚ, r / P = q) :
    ((uniformHeight r).map (modHeight P)).map (fun v => modHeight P (v + r)) ≠
      (uniformHeight r).map (modHeight P) := fun he => by
  have hc : Continuous fun v : ℝ => cis (fullTurn * v / P) := continuous_cis.comp (by fun_prop)
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have hm : Measurable fun v => modHeight P (v + r) :=
    (measurable_modHeight P).comp (measurable_id.add_const r)
  have h1 := congrArg (fun μ => ∫ v, cis (fullTurn * v / P) ∂μ) he
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable] at h1
  have e1 : ∀ v, cis (fullTurn * modHeight P (v + r) / P) =
      cis (fullTurn * v / P) * cis (fullTurn * r / P) := fun v => by
    rw [cis_mod hP, ← cis_add]; congr 1; ring
  simp only [e1] at h1
  rw [integral_mul_const, fourier_reduced hP hr] at h1
  have hne : cis (fullTurn * r / P) ≠ 1 := fun h2 => by
    unfold cis at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    have h3 : ((fullTurn * r / P : ℝ) : ℂ) = ((n * fullTurn : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
      unfold fullTurn; push_cast; ring
    have h4 : fullTurn * r / P = n * fullTurn := by exact_mod_cast h3
    refine h ⟨n, ?_⟩
    push_cast
    refine mul_left_cancel₀ hft.ne' ?_
    rw [← mul_div_assoc, h4, mul_comm]
  have hd : ((fullTurn * r / P : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (div_pos (mul_pos hft hr) hP).ne') Complex.I_ne_zero
  have h0 : (cis (fullTurn * r / P) - 1) / ((fullTurn * r / P : ℝ) * Complex.I) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hne) hd
  exact hne (mul_left_cancel₀ h0 (h1.trans (mul_one _).symm))

/-! ### The two test periods -/

theorem generated_half (hr : 0 < r) (h : P = 2 * r) : generatedPhases r P = {0} := by
  have h1 : (fun n : ℤ => modHeight r (n * P)) = fun _ => 0 := by
    funext n
    rw [h, show (n : ℝ) * (2 * r) = 0 + ((2 * n : ℤ) : ℝ) * r by push_cast; ring,
      modHeight_add_int hr, modHeight_of_mem hr ⟨le_rfl, hr⟩]
  unfold generatedPhases
  rw [h1, range_const, closure_singleton]
  exact inter_eq_right.2 (singleton_subset_iff.2 ⟨le_rfl, hr⟩)

end IGBlueprint.Lib.N29_16Fin
