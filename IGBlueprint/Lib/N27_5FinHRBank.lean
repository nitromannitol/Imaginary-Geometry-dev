import IGBlueprint.Lib.N25_6FinBnk

/-!
# Node 27.5, the heights read from the field: tests at a bank

`tst j n`: a test of mass one in the half-plane, at the scale `2 ^ (-j)` on the right of the origin and at the
height `2 ^ (-n)`. `Val f v`: the field `f` has the boundary value `v` on the right of the origin, along these
tests. The value is unique (`Val.unique`), it only depends on the field near the origin (`Val.congr`), and for the
field of the bare word it is the height of the word (`ae_val`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint

/-- The profile. -/
def pr : ℝ → ℝ := bumpIn (Ioo (1 / 2) 1)

theorem pr_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pr := N26_6.bumpIn_spec.1
theorem pr_nonneg (x : ℝ) : 0 ≤ pr x := N26_6.bumpIn_spec.2.2.2.1 x
theorem pr_int : ∫ x, pr x = 1 := N26_6.bumpIn_spec.2.2.2.2
theorem pr_ne {x : ℝ} (h : pr x ≠ 0) : x ∈ Ioo (1 / 2 : ℝ) 1 :=
  N26_6.bumpIn_spec.2.2.1 (subset_tsupport _ h)

/-- The profile at the scale `2 ^ (-j)`. -/
def prs (j : ℕ) (x : ℝ) : ℝ := 2 ^ j * pr (2 ^ j * x)

theorem prs_smooth (j : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prs j) :=
  contDiff_const.mul (pr_smooth.comp (contDiff_const.mul contDiff_id))

theorem prs_nonneg (j : ℕ) (x : ℝ) : 0 ≤ prs j x := mul_nonneg (by positivity) (pr_nonneg _)

theorem prs_int (j : ℕ) : ∫ x, prs j x = 1 := by
  unfold prs
  rw [integral_const_mul, Measure.integral_comp_mul_left pr, pr_int, abs_inv, abs_of_pos (by positivity), smul_eq_mul,
    mul_one, mul_inv_cancel₀ (by positivity)]

/-- The profile lives here. -/
def seg (j : ℕ) : Set ℝ := Icc (2 * 2 ^ j : ℝ)⁻¹ ((2 : ℝ) ^ j)⁻¹

theorem prs_seg {j : ℕ} {x : ℝ} (h : prs j x ≠ 0) : x ∈ seg j := by
  have h1 := pr_ne (right_ne_zero_of_mul h)
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  refine ⟨?_, ?_⟩
  · rw [← one_div, div_le_iff₀ (by positivity)]; linarith [h1.1]
  · rw [← one_div, le_div_iff₀ h2]; linarith [h1.2]

theorem seg_pos {j : ℕ} {x : ℝ} (h : x ∈ seg j) : 0 < x := lt_of_lt_of_le (by positivity) h.1

/-- The product of the profiles. -/
def bf (j n : ℕ) (z : ℂ) : ℝ := prs j z.re * prs n z.im

theorem bf_supp (j n : ℕ) : tsupport (bf j n) ⊆ {z | z.re ∈ seg j ∧ z.im ∈ seg n} := by
  refine closure_minimal (fun z hz => ⟨prs_seg (left_ne_zero_of_mul hz), prs_seg (right_ne_zero_of_mul hz)⟩) ?_
  exact (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem bf_norm {j n : ℕ} {z : ℂ} (hz : z ∈ tsupport (bf j n)) :
    ‖z‖ ≤ ((2 : ℝ) ^ j)⁻¹ + ((2 : ℝ) ^ n)⁻¹ := by
  obtain ⟨h1, h2⟩ := bf_supp j n hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_pos (seg_pos h1), abs_of_pos (seg_pos h2)]
  exact add_le_add h1.2 h2.2

theorem bf_compact (j n : ℕ) : HasCompactSupport (bf j n) :=
  (isCompact_closedBall (0 : ℂ) (((2 : ℝ) ^ j)⁻¹ + ((2 : ℝ) ^ n)⁻¹)).of_isClosed_subset (isClosed_tsupport _)
    fun _ hz => mem_closedBall_zero_iff.2 (bf_norm hz)

theorem bf_smooth (j n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bf j n) :=
  ((prs_smooth j).comp Complex.reCLM.contDiff).mul ((prs_smooth n).comp Complex.imCLM.contDiff)

theorem mem_hWin {z : ℂ} : z ∈ (hWin : Set ℂ) ↔ 0 < z.im := Iff.rfl

/-- **The tests.** -/
def tst (j n : ℕ) : HTest :=
  ⟨bf j n, bf_smooth j n, bf_compact j n, fun _ hz => mem_hWin.2 (seg_pos (bf_supp j n hz).2)⟩

theorem coe_tst (j n : ℕ) : (tst j n : ℂ → ℝ) = bf j n := rfl

theorem tst_nonneg (j n : ℕ) (z : ℂ) : 0 ≤ tst j n z := mul_nonneg (prs_nonneg _ _) (prs_nonneg _ _)

theorem tst_mass (j n : ℕ) : ∫ z, tst j n z = 1 := by
  have he : (∫ z, tst j n z) = ∫ p : ℝ × ℝ, prs j p.1 * prs n p.2 := by
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
    rfl
  rw [he, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul, prs_int, prs_int, one_mul]

theorem pow_lim : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

/-- The tests concentrate at the origin. -/
theorem tst_near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    tsupport (tst j n) ⊆ IGBlueprint.H ∩ ball 0 ε := by
  have h := pow_lim.eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [h] with j hj
  filter_upwards [h] with n hn z hz
  refine ⟨seg_pos (bf_supp j n hz).2, mem_ball_zero_iff.2 ((bf_norm hz).trans_lt (by linarith))⟩

/-- **Averages of a function with a boundary value.** -/
theorem tst_mean {f : ℂ → ℝ} (hf : ContinuousOn f IGBlueprint.H) {c : ℝ}
    (hb : ∀ x : ℝ, 0 < x → Tendsto f (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => ∫ z, f z * tst j n z) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ seg j, 0 < t → |f (x + t * Complex.I) - c| < ε / 2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (t : ℝ) (x : ℝ) =>
      0 < t → |f (x + t * Complex.I) - c| < ε / 2) fun x hx => ?_
    have h2 := (Metric.tendsto_nhdsWithin_nhds.1 (hb x (seg_pos hx))) (ε / 2) (half_pos hε)
    obtain ⟨r, hr, h3⟩ := h2
    have h4 : Tendsto (fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * Complex.I) (𝓝 (0, x)) (𝓝 (x : ℂ)) := by
      have : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * Complex.I := by fun_prop
      have h5 := this.tendsto (0, x)
      simpa using h5
    filter_upwards [h4 (ball_mem_nhds _ hr)] with p hp h0
    have h6 := h3 (x := (p.2 : ℂ) + p.1 * Complex.I) (by
      show 0 < ((p.2 : ℂ) + p.1 * Complex.I).im
      simpa using h0) hp
    rwa [Real.dist_eq] at h6
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (pow_lim.eventually (eventually_lt_nhds hr))
  refine ⟨N, fun n hn => ?_⟩
  have h3 : ∀ z ∈ tsupport (tst j n), |f z - c| ≤ ε / 2 := fun z hz => by
    obtain ⟨h4, h5⟩ := bf_supp j n hz
    have h6 := h2 (y := z.im) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (seg_pos h5)]; exact h5.2.trans_lt (hN n hn)) z.re h4 (seg_pos h5)
    rw [Complex.re_add_im] at h6
    exact h6.le
  have i1 := N4_6FieldCompose.integrable_mul_test (U := hWin) hf (tst j n)
  have i2 := N4_6FieldCompose.integrable_mul_test (U := hWin) (continuousOn_const (c := c)) (tst j n)
  have e1 : (∫ z, f z * tst j n z) - c = ∫ z, (f z - c) * tst j n z := by
    have : (fun z => (f z - c) * tst j n z) = fun z => f z * tst j n z - c * tst j n z := by funext z; ring
    rw [this, integral_sub i1 i2, integral_const_mul, tst_mass, mul_one]
  have hint : Integrable fun z => ε / 2 * tst j n z :=
    ((tst j n).continuous.integrable_of_hasCompactSupport (tst j n).hasCompactSupport).const_mul _
  have h4 : ∀ᵐ z ∂(volume : Measure ℂ), ‖(f z - c) * tst j n z‖ ≤ ε / 2 * tst j n z := ae_of_all _ fun z => by
    by_cases h : z ∈ tsupport (tst j n)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tst_nonneg j n z)]
      exact mul_le_mul_of_nonneg_right (h3 z h) (tst_nonneg j n z)
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero, norm_zero]
  have h5 := norm_integral_le_of_norm_le hint h4
  rw [integral_const_mul, tst_mass, mul_one] at h5
  rw [Real.dist_eq, e1]
  exact (Real.norm_eq_abs _ ▸ h5).trans_lt (by linarith)

/-! ### The boundary value -/

/-- The field has the boundary value `v` on the right of the origin. -/
def Val (f : HField) (v : ℝ) : Prop := ∀ᶠ j in atTop, Tendsto (fun n => f (tst j n)) atTop (𝓝 v)

theorem Val.unique {f : HField} {v w : ℝ} (h : Val f v) (h' : Val f w) : v = w := by
  obtain ⟨j, h1, h2⟩ := (h.and h').exists
  exact tendsto_nhds_unique h1 h2

/-- Fields which differ by a constant near the origin. -/
theorem Val.congr {f g : HField} {v c ε : ℝ} (h : Val g v) (hε : 0 < ε)
    (he : ∀ φ : HTest, tsupport φ ⊆ IGBlueprint.H ∩ ball 0 ε → f φ = g φ + c * ∫ z, φ z) : Val f (v + c) := by
  filter_upwards [h, tst_near hε] with j h1 h2
  refine (h1.add_const c).congr' ?_
  filter_upwards [h2] with n hn
  rw [he _ hn, tst_mass, mul_one]

/-! ### The field of the bare word -/

theorem tst_var (j : ℕ) : ∃ C ≥ 0, ∀ n, greenCov (points hWin) (tst j n) (tst j n) ≤ C * (1 / 2 : ℝ) ^ n := by
  have hpc : HasCompactSupport (prs j) := (isCompact_Icc (a := (2 * 2 ^ j : ℝ)⁻¹) (b := ((2 : ℝ) ^ j)⁻¹)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x hx => prs_seg hx) isClosed_Icc)
  obtain ⟨M, hM⟩ := (hpc.isCompact_range (prs_smooth j).continuous).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg (prs j 0)).trans (hM _ (mem_range_self _))
  refine ⟨2 * π * M, by positivity, fun n => ?_⟩
  have h := (N29_1.separated_bank_cov_le (prs_smooth j).continuous (prs_smooth n).continuous (prs_nonneg j)
    (prs_nonneg n) (prs_int j) (prs_int n) (M := M) (ε := ((2 : ℝ) ^ n)⁻¹)
    (fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ (mem_range_self x))) (by positivity)
    fun y hy => ⟨seg_pos (prs_seg hy), (prs_seg hy).2⟩).2
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow]; ring

/-- The value of the bare word. -/
def val0 (k : ℝ) : ℝ := Word.bare.heights k 1

theorem bare_height (k : ℝ) {x : ℝ} (hx : 0 < x) : Word.bare.heights k x = val0 k := by
  have h : ∀ y : ℝ, 0 < y → Word.bare.heights k y = Real.pi / Real.sqrt k * (1 + 0) := fun y hy => by
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [ite_eq_right (not_lt.2 hy.le)]
    congr 2
  rw [h x hx, val0, h 1 one_pos]

/-- **Almost surely the field of the bare word has this boundary value.** -/
theorem ae_val {k : ℝ} (hk : 0 < k) : ∀ᵐ x ∂paired k Word.bare, Val x.2 (val0 k) := by
  have hc : ContinuousOn (Word.bare.mean k) IGBlueprint.H := N2_2Integrand.continuousOn_mean Word.bare k
  have hG := N25_2.gff_gffLaw N37_3.hWin_adm (m := Word.bare.mean k)
    (hc.locallyIntegrableOn hWin.isOpen.measurableSet)
  refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (p := fun g : HField => Val g (val0 k)) ?_
  rw [N37_3.paired_snd hk N1_3.ordered_bare]
  have h1 : ∀ᵐ g ∂Word.bare.field k, ∀ j, Tendsto (fun n => g (tst j n)) atTop (𝓝 (val0 k)) := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨C, hC, hv⟩ := tst_var j
    filter_upwards [N28_3.ae_centered_gff_geometric hG (tst j) C hC (.of_forall hv)] with g hg
    have h2 := hg.add (tst_mean hc (c := val0 k) (fun x hx => by
      rw [← bare_height k hx]
      refine (N2_2Integrand.mean_ext Word.bare k).2.2 x fun h => ?_
      rcases h with h | ⟨⟨i, -⟩ | ⟨i, -⟩⟩
      · exact hx.ne' h
      · exact i.elim0
      · exact i.elim0) j)
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    show g (tst j n) - _ + _ = _
    ring
  exact h1.mono fun g hg => .of_forall hg

end IGBlueprint.Lib.N27_5FinHR
