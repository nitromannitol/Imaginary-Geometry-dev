import IGBlueprint.Lib.N27_5BankCompare

/-! The bank integral against the test functions which approach the flat side of
a chart: an error bounded near the flat side and vanishing at almost every point
of it does not count. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

/-- A bound near every point of a compact part of the flat side is uniform. -/
theorem uniform_near_flat {E : ℂ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ Ioo (-1 : ℝ) 1)
    (hb : ∀ x ∈ K, ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), |E w| ≤ M) :
    ∃ M h : ℝ, 0 < h ∧ ∀ w : ℂ, w.re ∈ K → 0 < w.im → w.im < h → |E w| ≤ M := by
  refine hK.induction_on
    (p := fun s => ∃ M h : ℝ, 0 < h ∧ ∀ w : ℂ, w.re ∈ s → 0 < w.im → w.im < h → |E w| ≤ M)
    ⟨0, 1, one_pos, fun w hw => absurd hw (notMem_empty _)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨M, h, hh, hM⟩
    exact ⟨M, h, hh, fun w hw => hM w (hst hw)⟩
  · rintro s t ⟨M, h, hh, hM⟩ ⟨M', h', hh', hM'⟩
    refine ⟨max M M', min h h', lt_min hh hh', fun w hw h0 h1 => ?_⟩
    rcases hw with hw | hw
    · exact (hM w hw h0 (h1.trans_le (min_le_left _ _))).trans (le_max_left _ _)
    · exact (hM' w hw h0 (h1.trans_le (min_le_right _ _))).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨M, hM⟩ := hb x hx
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhdsWithin_iff.1 hM
    have hx1 : |x| < 1 := abs_lt.2 (hKI hx)
    set δ := min ε (1 - |x|) / 2 with hδ
    have hδ0 : 0 < δ := half_pos (lt_min hε (by linarith))
    have hδε : 2 * δ ≤ ε := by rw [hδ]; linarith [min_le_left ε (1 - |x|)]
    have hδx : 2 * δ ≤ 1 - |x| := by rw [hδ]; linarith [min_le_right ε (1 - |x|)]
    refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ0), M, δ, hδ0,
      fun w hw h0 h1 => ?_⟩
    rw [mem_ball, Real.dist_eq] at hw
    have h2 : ‖w - x‖ < 2 * δ := by
      refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      rw [abs_of_pos h0]
      linarith
    refine hε' ⟨?_, h0, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      exact h2.trans_le hδε
    · rw [mem_ball_zero_iff]
      have h3 : ‖w‖ ≤ ‖w - x‖ + ‖(x : ℂ)‖ := by
        simpa using norm_add_le (w - x) (x : ℂ)
      rw [norm_real, Real.norm_eq_abs] at h3
      linarith

theorem tendsto_to_flat {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (⟨x, t / 2 ^ n⟩ : ℂ)) atTop (𝓝[halfDisk 1] (x : ℂ)) := by
  have h1 : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun n : ℕ => (⟨x, t / 2 ^ n⟩ : ℂ)) atTop (𝓝 (x : ℂ)) := by
    have h3 : Tendsto (fun n : ℕ => (x : ℂ) + ((t / 2 ^ n : ℝ) : ℂ) * I) atTop
        (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
      tendsto_const_nhds.add (((continuous_ofReal.tendsto _).comp h1).mul_const I)
    simp only [ofReal_zero, zero_mul, add_zero] at h3
    exact h3.congr fun n => (mk_eq_add_mul_I _ _).symm
  refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
  have h3 := h2.norm
  rw [norm_real, Real.norm_eq_abs] at h3
  filter_upwards [h3.eventually (gt_mem_nhds (abs_lt.2 hx))] with n hn
  exact ⟨show (0 : ℝ) < t / 2 ^ n by positivity, mem_ball_zero_iff.2 hn⟩

/-- The integral of a measurable error against the test functions vanishes. -/
theorem tendsto_bank_error {E : ℂ → ℝ} (hE : Measurable E) {ψ b : ℝ → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ioo (-1 : ℝ) 1)
    (hb : Continuous b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ioo (1 / 2) 1)
    (hbd : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), |E w| ≤ M)
    (h0 : ∀ᵐ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → Tendsto E (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ z : ℂ, E z * (ψ z.re * (2 : ℝ) ^ n * b ((2 : ℝ) ^ n * z.im)))
      atTop (𝓝 0) := by
  obtain ⟨M, h, hh, hM⟩ := uniform_near_flat (E := E) hψc hψs fun x hx => hbd x (hψs hx)
  set F : ℕ → ℝ × ℝ → ℝ := fun n p => E ⟨p.1, p.2 / 2 ^ n⟩ * (ψ p.1 * b p.2) with hF
  set B : ℝ × ℝ → ℝ := fun p => |M| * ‖ψ p.1 * b p.2‖ with hB
  have hmk : Measurable fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
    Complex.measurableEquivRealProd.symm.measurable
  have hψb : Integrable (fun p : ℝ × ℝ => ψ p.1 * b p.2) :=
    (hψ.integrable_of_hasCompactSupport hψc).mul_prod
      (hb.integrable_of_hasCompactSupport hbc)
  have hBi : Integrable B := hψb.norm.const_mul _
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n => by
    refine ((hE.comp (hmk.comp (measurable_fst.prodMk
      (measurable_snd.div_const _)))).aestronglyMeasurable).mul ?_
    exact hψb.aestronglyMeasurable
  have hev : ∀ᶠ n : ℕ in atTop, ∀ p, ‖F n p‖ ≤ B p := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [h1.eventually (gt_mem_nhds hh)] with n hn p
    rw [hF, hB]
    simp only
    rw [norm_mul]
    by_cases hp : ψ p.1 * b p.2 = 0
    · simp [hp]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have m1 : p.1 ∈ tsupport ψ := subset_tsupport ψ (left_ne_zero_of_mul hp)
    have m2 := hbs (subset_tsupport b (right_ne_zero_of_mul hp))
    have m3 : (0 : ℝ) < p.2 := lt_trans (by norm_num) m2.1
    rw [Real.norm_eq_abs]
    refine le_trans (hM _ m1 (show (0 : ℝ) < p.2 / 2 ^ n by positivity) ?_) (le_abs_self M)
    refine lt_of_le_of_lt ?_ hn
    exact div_le_div_of_nonneg_right m2.2.le (by positivity)
  have hlim : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    have h1 : ∀ᵐ p : ℝ × ℝ, p.1 ∈ Ioo (-1 : ℝ) 1 →
        Tendsto E (𝓝[halfDisk 1] (p.1 : ℂ)) (𝓝 0) :=
      Measure.quasiMeasurePreserving_fst.ae h0
    filter_upwards [h1] with p hp
    by_cases h2 : ψ p.1 * b p.2 = 0
    · simp [hF, h2]
    have m1 := hψs (subset_tsupport ψ (left_ne_zero_of_mul h2))
    have m2 := hbs (subset_tsupport b (right_ne_zero_of_mul h2))
    have m3 : (0 : ℝ) < p.2 := lt_trans (by norm_num) m2.1
    have h3 := ((hp m1).comp (tendsto_to_flat m1 m3)).mul_const (ψ p.1 * b p.2)
    rw [zero_mul] at h3
    exact h3
  have hT : Tendsto (fun n => ∫ p, F n p) atTop (𝓝 0) := by
    have h1 := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (l := atTop) (F := F) (f := fun _ => (0 : ℝ)) B (Eventually.of_forall hFm)
      (hev.mono fun n hn => Eventually.of_forall hn) hBi hlim
    simpa using h1
  refine hT.congr' ?_
  filter_upwards [hev] with n hn
  set d : ℝ := (2 : ℝ) ^ n with hd
  have hd0 : 0 < d := by positivity
  set G : ℝ × ℝ → ℝ := fun p => E ⟨p.1, p.2⟩ * (ψ p.1 * d * b (d * p.2)) with hG
  have hFi : Integrable (F n) := hBi.mono' (hFm n) (Eventually.of_forall hn)
  have hGi : Integrable G := by
    have h1 : Integrable (fun p : ℝ × ℝ => ψ p.1 * (d * b (d * p.2))) :=
      (hψ.integrable_of_hasCompactSupport hψc).mul_prod
        (((hb.integrable_of_hasCompactSupport hbc).comp_mul_left' hd0.ne').const_mul d)
    refine (h1.norm.const_mul |M|).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine ((hE.comp hmk).aestronglyMeasurable).mul ?_
      refine (h1.aestronglyMeasurable).congr (Eventually.of_forall fun p => ?_)
      ring
    · have h2 := hn (p.1, d * p.2)
      have h3 : (d * p.2) / 2 ^ n = p.2 := by rw [← hd]; field_simp
      simp only [hF, hB, h3] at h2
      have h4 : G p = (E ⟨p.1, p.2⟩ * (ψ p.1 * b (d * p.2))) * d := by simp only [hG]; ring
      have h5 : ψ p.1 * (d * b (d * p.2)) = (ψ p.1 * b (d * p.2)) * d := by ring
      rw [h4, h5, norm_mul (E ⟨p.1, p.2⟩ * (ψ p.1 * b (d * p.2))) d,
        norm_mul (ψ p.1 * b (d * p.2)) d]
      exact le_trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg d)) (le_of_eq (by ring))
  have h1 : (∫ z : ℂ, E z * (ψ z.re * d * b (d * z.im))) = ∫ p, G p := by
    have h2 := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
    rw [← h2.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [hG, Complex.measurableEquivRealProd_symm_apply]
  rw [h1, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (∫ t, F n (x, t)) = ∫ y, G (x, y)
  have h3 : (fun y => G (x, y)) = fun y => d * F n (x, d * y) := by
    funext y
    have h4 : (d * y) / 2 ^ n = y := by rw [← hd]; field_simp
    simp only [hG, hF, h4]
    ring
  rw [h3, integral_const_mul, Measure.integral_comp_mul_left (fun t => F n (x, t)),
    abs_of_pos (inv_pos.2 hd0), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]

/-- The bank data of one sample follows from a decomposition of its pulled back
field into a part vanishing on the tests and a function with the right boundary
values. -/
theorem bankData_of_error {Ω : Type} [MeasurableSpace Ω] {d : View Ω} {O : Window} {k : ℝ}
    {x : Ω} {m : ℤ} {dir : Bool} {τ : ℝ → ℝ} {f : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ}
    (hΛ : ChordLift f Λ)
    (hflat : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
      Λ z z' = argSel (d.line x m) dir τ z z')
    {F : ℂ → ℝ} (hF : ContinuousOn F (halfDisk 1)) {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0))
    (hdec : ∀ᶠ n in atTop,
      pullAdd (hCap 1) f (fun _ => 0) (d.read O x) (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) n)
        = R n + ∫ z, F z * testFn (bumpIn (Ioo (1/2) 1)) n z)
    (hbd : ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ),
      |F w - chi k * Λ w w - bankConst k (d.line x m) dir| ≤ M)
    (h0 : ∀ᵐ x0 : ℝ, x0 ∈ Ioo (-1 : ℝ) 1 →
      Tendsto (fun w => F w - chi k * Λ w w - bankConst k (d.line x m) dir)
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0)) :
    BankData d O k x m dir τ f := by
  refine ⟨Λ, hΛ, hflat, ?_⟩
  set c := bankConst k (d.line x m) dir with hc
  have hbump := N26_6.bumpIn_spec
  set ψ : ℝ → ℝ := bumpIn (Ioo (1/2) 1) with hψ
  have hsub : tsupport ψ ⊆ Ioo (-1) 1 :=
    hbump.2.2.1.trans (Ioo_subset_Ioo (by norm_num) le_rfl)
  have hopen : IsOpen (halfDisk 1) := isOpen_halfDisk
  have hdiag : ContinuousOn (fun z : ℂ => Λ z z) (halfDisk 1) := by
    refine hΛ.1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ?_
    exact ⟨Or.inl hz, Or.inl hz, fun _ => hz⟩
  have hG : ContinuousOn (fun z => chi k * Λ z z + c) (halfDisk 1) :=
    (hdiag.const_smul (chi k)).add continuousOn_const
  set E : ℂ → ℝ := (halfDisk 1).piecewise (fun w => F w - chi k * Λ w w - c) (fun _ => 0)
    with hE
  have hEm : Measurable E := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hopen.measurableSet
    exact (hF.sub (hdiag.const_smul (chi k))).sub continuousOn_const
  have hEeq : ∀ x0 ∈ Ioo (-1 : ℝ) 1,
      E =ᶠ[𝓝[halfDisk 1] (x0 : ℂ)] fun w => F w - chi k * Λ w w - c := fun x0 _ => by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hE, piecewise_eq_of_mem _ _ _ hw]
  have hT := tendsto_bank_error hEm (ψ := ψ) (b := ψ) hbump.1.continuous hbump.2.1 hsub
    hbump.1.continuous hbump.2.1 hbump.2.2.1
    (fun x0 hx0 => by
      obtain ⟨M, hM⟩ := hbd x0 hx0
      refine ⟨M, ?_⟩
      filter_upwards [hM, hEeq x0 hx0] with w h1 h2
      rwa [h2])
    (by
      filter_upwards [h0] with x0 h1 hx0
      exact (h1 hx0).congr' (hEeq x0 hx0).symm)
  have hsum := hR.add hT
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hdec, testFn_eventually hbump.2.1 hsub] with n hn hK
  obtain ⟨K, hKs, hKc, hz⟩ := hK
  have hint : ∀ L : ℂ → ℝ, ContinuousOn L (halfDisk 1) →
      Integrable (fun z => L z * testFn ψ n z) := by
    intro L hL
    have hcont : ContinuousOn (fun z => L z * testFn ψ n z) K :=
      (hL.mono hKs).mul (testFn_continuous hbump.1 n).continuousOn
    refine (integrableOn_iff_integrable_of_support_subset fun z hzz => ?_).1
      (hcont.integrableOn_compact hKc)
    by_contra hmem
    exact hzz (by simp [hz z hmem])
  have h1 : (∫ z, E z * testFn ψ n z)
      = (∫ z, F z * testFn ψ n z) - ∫ z, (chi k * Λ z z + c) * testFn ψ n z := by
    rw [← integral_sub (hint F hF) (hint _ hG)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hm : z ∈ K
    · simp only [hE, piecewise_eq_of_mem _ _ _ (hKs hm)]
      ring
    · simp [hz z hm]
  change R n + (∫ z, E z * testFn ψ n z) = _
  rw [hn, h1]
  ring

end IGBlueprint.Lib.N27_5
