import IGBlueprint.Lib.N32_3FinSpC
import IGBlueprint.Lib.N25_1FinSrv

/-!
# Node 32.3, `SplitStep`: one test on each side, and the approximation of a test

`same_mean`: the conditional means given the two records have the same characters on the tests of the common side. `split_two`: for
one test on each side the event and its conditional probability given the smaller record and the field on `A` have the same
integrals. `approx`: a test is replaced by the sum of a test on each side, chosen from a countable list by the windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N32_3FinSp
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin LQGMetric N30_4FinFld N2_3 N25_4Fin
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker)

section Two
variable {Ω : Type} {G F Q : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H M N : Ω → PlaneField} {O V A B : Ω → Window}

theorem cis_one_of_re {t : ℝ} (h : (cis t).re = 1) : cis t = 1 := by
  have h1 := norm_cis t
  have h2 : ‖cis t‖ ^ 2 = (cis t).re ^ 2 + (cis t).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h1, h] at h2
  have h3 : (cis t).im = 0 := by nlinarith [sq_nonneg (cis t).im]
  exact Complex.ext (by simpa using h) (by simpa using h3)

theorem gc_aesm (hG : G ≤ mΩ) (hM : GreenGiven P G H M fun x => points (O x)) (φ : PlaneTest) :
    AEStronglyMeasurable[mΩ] (fun x => greenCov (points (O x)) φ φ) P := by
  obtain ⟨f, hf, h⟩ := N26_1Fin.exists_var_version hM φ
  exact AEStronglyMeasurable.mono hG ⟨f, hf.stronglyMeasurable, h⟩

/-- **The two conditional means have the same characters.** -/
theorem same_mean (hGQ : G ≤ Q) (hQ : Q ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hN : GreenGiven P Q H N fun x => points (V x)) (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hV : ∀ᵐ x ∂P, ZBAdmissible (V x))
    {S : Set Ω} (hS : Known P G S) (φ : PlaneTest)
    (hc : ∀ᵐ x ∂P, x ∈ S → greenCov (points (O x)) φ φ = greenCov (points (V x)) φ φ) :
    ∀ᵐ x ∂P, x ∈ S → cis (N x φ) = cis (M x φ) := by
  have hMφ := mean_aesm hM φ
  have hNφ := mean_aesm hN φ
  have w1 : Wgt P G fun x => wt S x * cis (-(M x φ)) := (Wgt.event hS).mul (Wgt.char hMφ.neg)
  have h1 := green_int (hGQ.trans hQ) hH hM hO w1 φ
  have h2 := green_int hQ hH hN hV (w1.mono hGQ) φ
  let r : Ω → ℝ := fun x => S.indicator (fun _ => (1 : ℝ)) x *
    (Real.exp (-(max (greenCov (points (O x)) φ φ) 0) / 2) * (1 - (cis (N x φ - M x φ)).re))
  have hre : ∀ t, (cis t).re ≤ 1 := fun t => (Complex.re_le_norm _).trans (norm_cis t).le
  have hr0 : ∀ x, 0 ≤ r x := fun x => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hre _)))
  let f1 : Ω → ℂ := fun x => wt S x * cis (-(M x φ)) * (cis (M x φ) * ev (greenCov (points (O x)) φ φ))
  let f2 : Ω → ℂ := fun x => wt S x * cis (-(M x φ)) * (cis (N x φ) * ev (greenCov (points (V x)) φ φ))
  have i1 : Integrable f1 P := ((w1.mono (hGQ.trans hQ)).mul ((Wgt.char (hMφ.mono (hGQ.trans hQ))).mul
    (Wgt.var (gc_aesm (hGQ.trans hQ) hM φ)))).int
  have i2 : Integrable f2 P := ((w1.mono (hGQ.trans hQ)).mul ((Wgt.char (hNφ.mono hQ)).mul (Wgt.var (gc_aesm hQ hN φ)))).int
  have h3 : ∫ x, (f1 x - f2 x) ∂P = 0 := by rw [integral_sub i1 i2, sub_eq_zero]; exact h1.symm.trans h2
  have h4 : ∀ᵐ x ∂P, (f1 x - f2 x).re = r x := by
    filter_upwards [hc] with x hx
    by_cases h : x ∈ S
    · show (wt S x * cis (-(M x φ)) * (cis (M x φ) * ev (greenCov (points (O x)) φ φ)) -
        wt S x * cis (-(M x φ)) * (cis (N x φ) * ev (greenCov (points (V x)) φ φ))).re = _
      have e : wt S x * cis (-(M x φ)) * (cis (M x φ) * ev (greenCov (points (O x)) φ φ)) -
          wt S x * cis (-(M x φ)) * (cis (N x φ) * ev (greenCov (points (V x)) φ φ)) =
          ev (greenCov (points (O x)) φ φ) * (1 - cis (N x φ - M x φ)) := by
        rw [wt_mem h, ← hx h, sub_eq_add_neg (N x φ), cis_add]
        linear_combination ev (greenCov (points (O x)) φ φ) * cis_neg_mul (M x φ)
      rw [e]
      show (((Real.exp _ : ℝ) : ℂ) * _).re = S.indicator (fun _ => (1 : ℝ)) x * _
      rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, indicator_of_mem h, one_mul]
    · show (wt S x * cis (-(M x φ)) * _ - wt S x * cis (-(M x φ)) * _).re = S.indicator (fun _ => (1 : ℝ)) x * _
      rw [wt_not h, indicator_of_notMem h]; simp
  have h5 : ∫ x, r x ∂P = 0 := by
    rw [← integral_congr_ae h4]
    have := integral_re (𝕜 := ℂ) (i1.sub i2)
    refine this.trans ?_
    rw [show ∫ x, (f1 - f2) x ∂P = 0 from h3]; simp
  have hri : Integrable r P := ((i1.sub i2).re).congr h4
  filter_upwards [(integral_eq_zero_iff_of_nonneg hr0 hri).1 h5] with x hx hxS
  have h6 : S.indicator (fun _ => (1 : ℝ)) x *
    (Real.exp (-(max (greenCov (points (O x)) φ φ) 0) / 2) * (1 - (cis (N x φ - M x φ)).re)) = 0 := hx
  rw [indicator_of_mem hxS, one_mul] at h6
  have h7 := cis_one_of_re (sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (Real.exp_pos _).ne')).symm
  have e : N x φ = (N x φ - M x φ) + M x φ := by ring
  rw [e, cis_add, h7, one_mul]

/-- The conditional probability, with values in the unit interval. -/
theorem exists_prob (hF : F ≤ mΩ) {E : Set Ω} (hE : Known P mΩ E) : ∃ u : Ω → ℝ, Measurable[F] u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
    ∀ v : Ω → ℂ, Wgt P F v → ∫ x, v x * wt E x ∂P = ∫ x, v x * (u x : ℂ) ∂P := by
  obtain ⟨E', hE', hEe⟩ := hE
  have hi : Integrable (E'.indicator fun _ => (1 : ℝ)) P := (integrable_const _).indicator hE'
  let u : Ω → ℝ := P[E'.indicator (fun _ => (1 : ℝ)) | F]
  have hu : Measurable[F] u := stronglyMeasurable_condExp.measurable
  have h0 : 0 ≤ᵐ[P] u := condExp_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
  have h1 : u ≤ᵐ[P] fun _ => 1 := by
    have h2 := condExp_mono (m := F) hi (integrable_const (1 : ℝ)) (ae_of_all P fun x =>
      indicator_le_self' (fun _ _ => zero_le_one) x)
    rwa [condExp_const hF] at h2
  refine ⟨fun x => max 0 (min (u x) 1), (@measurable_const _ _ _ F _).max (hu.min measurable_const),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, fun v hv => ?_⟩
  have h3 : Integrable (fun x => ((E'.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) P := hi.ofReal
  have h4 : ∫ x, v x * wt E x ∂P = ∫ x, v x * ((E'.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) ∂P := by
    refine integral_congr_ae (hEe.mono fun x hx => ?_)
    show v x * wt E x = v x * wt E' x
    by_cases h : x ∈ E'
    · rw [wt_mem h, wt_mem (hx.2 h)]
    · rw [wt_not h, wt_not fun h' => h (hx.1 h')]
  rw [h4, integral_mul_condExp hF hv.1 hv.2 h3]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ofReal' hF hi, h0, h1] with x a1 a2 a3
  rw [a1]
  show v x * ((u x : ℝ) : ℂ) = v x * ((max 0 (min (u x) 1) : ℝ) : ℂ)
  rw [min_eq_left a3, max_eq_right (show (0 : ℝ) ≤ u x from a2)]

/-- **One test on each side.** -/
theorem split_two (hGQ : G ≤ Q) (hGF : G ≤ F) (hQ : Q ≤ mΩ) (hF : F ≤ mΩ) (hH : AEMeasurable H P)
    (hN : GreenGiven P Q H N fun x => points (V x)) (hV : ∀ᵐ x ∂P, ZBAdmissible (V x)) {E : Set Ω} (hE : Known P Q E)
    {u : Ω → ℝ} (hu : Wgt P F fun x => (u x : ℂ)) (huE : ∀ v : Ω → ℂ, Wgt P F v → ∫ x, v x * wt E x ∂P = ∫ x, v x * (u x : ℂ) ∂P)
    {ψ φ : PlaneTest} (hM : AEMeasurable M P) (hMφ : AEStronglyMeasurable[G] (fun x => M x φ) P)
    (hB : AEStronglyMeasurable[G] (fun x => greenCov (points (B x)) φ φ) P)
    (hr : AEStronglyMeasurable[F] (fun x => rd A H x ψ) P) {w : Ω → ℂ} (hw : Wgt P G w)
    (hψ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (ψ : ℂ → ℝ) ⊆ points (A x))
    (half : ∀ᵐ x ∂P, w x ≠ 0 → (P[fun y => cis ((H y - M y) φ) | F]) x = ev (greenCov (points (B x)) φ φ))
    (same : ∀ᵐ x ∂P, x ∈ E → w x ≠ 0 → cis (N x φ) = cis (M x φ))
    (cov : ∀ᵐ x ∂P, x ∈ E → w x ≠ 0 → greenCov (points (V x)) (ψ + φ : PlaneTest) (ψ + φ : PlaneTest) =
      greenCov (points (V x)) ψ ψ + greenCov (points (B x)) φ φ ∧ 0 ≤ greenCov (points (B x)) φ φ) :
    ∫ x, w x * (wt E x - (u x : ℂ)) * cis (H x (ψ + φ)) ∂P = 0 := by
  have hGm := hGQ.trans hQ
  have wE := Wgt.event hE
  have wr := Wgt.char hr
  have wM := Wgt.char hMφ
  have wB := Wgt.var hB
  have hR : Integrable (fun y => cis ((H y - M y) φ)) P :=
    (Wgt.char (G := mΩ) (((pair_aem hH φ).sub (pair_aem hM φ)).aestronglyMeasurable)).int
  have T1 := green_int hQ hH hN hV ((hw.mono hGQ).mul wE) (ψ + φ)
  have w2 : Wgt P F fun x => w x * (cis (rd A H x ψ) * cis (M x φ)) := (hw.mono hGF).mul (wr.mul (wM.mono hGF))
  have T2 : ∫ x, w x * (u x : ℂ) * cis (H x (ψ + φ)) ∂P =
      ∫ x, w x * wt E x * (cis (M x φ) * ev (greenCov (points (B x)) φ φ)) * (cis (N x ψ) * ev (greenCov (points (V x)) ψ ψ)) ∂P := by
    have a1 : ∫ x, w x * (u x : ℂ) * cis (H x (ψ + φ)) ∂P =
        ∫ x, w x * (cis (rd A H x ψ) * cis (M x φ)) * (u x : ℂ) * cis ((H x - M x) φ) ∂P := by
      refine integral_congr_ae (hψ.mono fun x hx => ?_)
      by_cases h : w x = 0
      · simp [h]
      have e : rd A H x ψ = H x ψ := ite_eq_left (hx h)
      have e2 : H x φ = M x φ + (H x - M x) φ := by show _ = M x φ + (H x φ - M x φ); ring
      show w x * (u x : ℂ) * cis (H x (ψ + φ)) = w x * (cis (rd A H x ψ) * cis (M x φ)) * (u x : ℂ) * cis ((H x - M x) φ)
      rw [e, map_add, cis_add, e2, cis_add]; ring
    have a2 := integral_mul_condExp hF (w2.mul hu).1 (w2.mul hu).2 hR
    have a3 : ∫ x, w x * (cis (rd A H x ψ) * cis (M x φ)) * (u x : ℂ) * (P[fun y => cis ((H y - M y) φ) | F]) x ∂P =
        ∫ x, w x * (cis (rd A H x ψ) * cis (M x φ)) * ev (greenCov (points (B x)) φ φ) * (u x : ℂ) ∂P := by
      refine integral_congr_ae (half.mono fun x hx => ?_)
      by_cases h : w x = 0
      · simp [h]
      show _ * _ = _
      rw [hx h]; ring
    have a4 := huE _ (w2.mul (wB.mono hGF))
    have a5 : ∫ x, w x * (cis (rd A H x ψ) * cis (M x φ)) * ev (greenCov (points (B x)) φ φ) * wt E x ∂P =
        ∫ x, w x * wt E x * (cis (M x φ) * ev (greenCov (points (B x)) φ φ)) * cis (H x ψ) ∂P := by
      refine integral_congr_ae (hψ.mono fun x hx => ?_)
      by_cases h : w x = 0
      · simp [h]
      have e : rd A H x ψ = H x ψ := ite_eq_left (hx h)
      show w x * (cis (rd A H x ψ) * cis (M x φ)) * ev (greenCov (points (B x)) φ φ) * wt E x = _
      rw [e]; ring
    exact a1.trans (a2.trans (a3.trans (a4.symm.trans (a5.trans
      (green_int hQ hH hN hV (((hw.mono hGQ).mul wE).mul ((wM.mono hGQ).mul (wB.mono hGQ))) ψ)))))
  have e : ∀ x, w x * (wt E x - (u x : ℂ)) * cis (H x (ψ + φ)) =
      w x * wt E x * cis (H x (ψ + φ)) - w x * (u x : ℂ) * cis (H x (ψ + φ)) := fun x => by ring
  simp only [e]
  rw [integral_sub ((((hw.mono hGQ).mul wE).mono hQ).int_mul (wgt_field hH _).int)
    (((hw.mono hGm).mul (hu.mono hF)).int_mul (wgt_field hH _).int), T1, T2, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [same, cov, hV] with x b1 b2 b3
  by_cases h : w x = 0
  · simp [h]
  by_cases hx : x ∈ E
  · obtain ⟨c1, c2⟩ := b2 hx h
    show w x * wt E x * _ = _
    rw [c1, ev_add (gc_nonneg b3 ψ) c2, map_add, cis_add, b1 hx h]; ring
  · show w x * wt E x * _ = _
    rw [wt_not hx]; ring

end Two

end IGBlueprint.Lib.N32_3FinSp
