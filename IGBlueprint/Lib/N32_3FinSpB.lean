import IGBlueprint.Lib.N32_3FinSpA

/-!
# Node 32.3, `HalfStep`: weights and the law on one side against characters of the other side

`Wgt P G w`: `w` is a function known from `G` with values in the unit disk. `green_int`: the integral of a character of the field
against a weight. `half_many`: the centred character of a test on the side `B`, minus its mean, is orthogonal to all characters of
the readings on the side `A`, against weights which are known from the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N32_3FinSp
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin LQGMetric
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker HalfStep)

/-- The character factor of a variance. -/
def ev (g : ℝ) : ℂ := ((Real.exp (-(max g 0) / 2) : ℝ) : ℂ)

theorem norm_ev (g : ℝ) : ‖ev g‖ ≤ 1 := by
  unfold ev
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := le_max_right g 0
  linarith

theorem continuous_ev : Continuous ev := by unfold ev; fun_prop

theorem ev_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ev (a + b) = ev a * ev b := by
  unfold ev
  rw [max_eq_left ha, max_eq_left hb, max_eq_left (add_nonneg ha hb), ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

theorem char_ev (m : ℝ) {v : ℝ} (hv : 0 ≤ v) : charGaussian m v = cis m * ev v := by
  unfold charGaussian cis ev
  rw [max_eq_left hv, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [← cis_add, neg_add_cancel]; simp [cis]

section Weights
variable {Ω : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A function known from `G` with values in the unit disk. -/
structure Wgt (P : Measure Ω) (G : MeasurableSpace Ω) (w : Ω → ℂ) : Prop where
  aesm : AEStronglyMeasurable[G] w P
  le : ∀ x, ‖w x‖ ≤ 1

theorem Wgt.mul {w v : Ω → ℂ} (h : Wgt P G w) (h' : Wgt P G v) : Wgt P G fun x => w x * v x :=
  ⟨h.1.mul h'.1, fun x => by rw [norm_mul]; exact (mul_le_mul (h.2 x) (h'.2 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

theorem Wgt.mono {w : Ω → ℂ} (h : Wgt P G w) (hG : G ≤ G') : Wgt P G' w := ⟨h.1.mono hG, h.2⟩

theorem Wgt.event {S : Set Ω} (h : Known P G S) : Wgt P G (wt S) := by
  obtain ⟨C, hC, h1⟩ := ae_wt h
  refine ⟨AEStronglyMeasurable.congr (f := wt C) ?_ h1.symm, norm_wt S⟩
  have h2 : Measurable[G] (C.indicator fun _ => (1 : ℝ)) := (@measurable_const _ _ _ G _).indicator hC
  exact (Complex.measurable_ofReal.comp h2).stronglyMeasurable.aestronglyMeasurable

theorem Wgt.char {f : Ω → ℝ} (h : AEStronglyMeasurable[G] f P) : Wgt P G fun x => cis (f x) :=
  ⟨continuous_cis.comp_aestronglyMeasurable h, fun _ => (norm_cis _).le⟩

theorem Wgt.var {f : Ω → ℝ} (h : AEStronglyMeasurable[G] f P) : Wgt P G fun x => ev (f x) :=
  ⟨continuous_ev.comp_aestronglyMeasurable h, fun _ => norm_ev _⟩

theorem Wgt.int [IsProbabilityMeasure P] {w : Ω → ℂ} (h : Wgt P mΩ w) : Integrable w P :=
  Integrable.of_bound h.1 1 (ae_of_all _ h.2)

theorem Wgt.int_mul [IsProbabilityMeasure P] {w f : Ω → ℂ} (h : Wgt P mΩ w) (hf : Integrable f P) :
    Integrable (fun x => w x * f x) P := hf.bdd_mul h.1 (ae_of_all _ h.2)

theorem known_compl {S : Set Ω} (h : Known P G S) : Known P G Sᶜ := by
  obtain ⟨C, hC, h1⟩ := h
  exact ⟨Cᶜ, @MeasurableSet.compl _ _ G hC, h1.mono fun x hx => not_congr hx⟩

omit mΩ in
theorem wt_mem {S : Set Ω} {x : Ω} (h : x ∈ S) : wt S x = 1 := by simp [wt, h]
omit mΩ in
theorem wt_not {S : Set Ω} {x : Ω} (h : x ∉ S) : wt S x = 0 := by simp [wt, h]

variable [IsProbabilityMeasure P] {H M : Ω → PlaneField} {O A B : Ω → Window}

omit [IsProbabilityMeasure P] in
theorem pair_aem (hH : AEMeasurable H P) (χ : PlaneTest) : AEMeasurable (fun x => H x χ) P :=
  (measurable_distOn_apply χ).comp_aemeasurable hH

theorem wgt_field (hH : AEMeasurable H P) (χ : PlaneTest) : Wgt P mΩ fun x => cis (H x χ) :=
  Wgt.char (pair_aem hH χ).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem mean_aesm (hM : GreenGiven P G H M fun x => points (O x)) (χ : PlaneTest) :
    AEStronglyMeasurable[G] (fun x => M x χ) P := by
  obtain ⟨M₀, hM₀, hMe⟩ := N26_1Fin.exists_mean_version hM
  exact ⟨fun x => M₀ x χ, ((measurable_distOn_apply χ).comp hM₀).stronglyMeasurable, hMe.mono fun x hx => by
    show M x χ = M₀ x χ
    rw [hx]⟩

/-- **A character of the field against a weight.** -/
theorem green_int (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) {w : Ω → ℂ} (hw : Wgt P G w) (χ : PlaneTest) :
    ∫ x, w x * cis (H x χ) ∂P = ∫ x, w x * (cis (M x χ) * ev (greenCov (points (O x)) χ χ)) ∂P := by
  rw [integral_mul_condExp hG hw.1 hw.2 (wgt_field hH χ).int]
  refine integral_congr_ae ?_
  filter_upwards [hM.2.2 χ, hO] with x h1 h2
  rw [h1, char_ev _ (gc_nonneg h2 χ)]

/-- **One test on each side.** -/
theorem half_two (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hP : ∀ᵐ x ∂P, Parts (O x) (A x) (B x)) {φ ψ : PlaneTest}
    (hB : AEStronglyMeasurable[G] (fun x => greenCov (points (B x)) φ φ) P) {w : Ω → ℂ} (hw : Wgt P G w)
    (hφ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (φ : ℂ → ℝ) ⊆ points (B x))
    (hψ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (ψ : ℂ → ℝ) ⊆ points (A x)) :
    ∫ x, w x * (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) * cis (H x ψ) ∂P = 0 := by
  have hMφ := mean_aesm hM φ
  have w1 : Wgt P G fun x => w x * cis (-(M x φ)) := hw.mul (Wgt.char hMφ.neg)
  have w2 : Wgt P G fun x => w x * ev (greenCov (points (B x)) φ φ) := hw.mul (Wgt.var hB)
  have h1 := green_int hG hH hM hO w1 (ψ + φ)
  have h2 := green_int hG hH hM hO w2 ψ
  have e : ∀ x, w x * (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) * cis (H x ψ) =
      w x * cis (-(M x φ)) * cis (H x (ψ + φ)) - w x * ev (greenCov (points (B x)) φ φ) * cis (H x ψ) := fun x => by
    have : (H x - M x) φ = -(M x φ) + H x φ := by show H x φ - M x φ = _; ring
    rw [this, cis_add, map_add, cis_add]; ring
  simp only [e]
  rw [integral_sub ((w1.mono hG).int_mul (wgt_field hH _).int) ((w2.mono hG).int_mul (wgt_field hH _).int), h1, h2,
    sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [hO, hP, hφ, hψ] with x a1 a2 a3 a4
  by_cases h0 : w x = 0
  · rw [h0]; ring
  obtain ⟨b1, b2⟩ := adm_parts a1 a2
  rw [gc_sum a1 a2 (off_of_supp (a4 h0) a2.2) (off_of_supp (a3 h0) a2.2.symm), ev_add (gc_nonneg a1 _) (gc_nonneg b2 _),
    map_add, cis_add]
  linear_combination (w x * cis (M x ψ) * ev (greenCov (points (O x)) ψ ψ) * ev (greenCov (points (B x)) φ φ)) *
    cis_neg_mul (M x φ)

/-- The reading of a test on the window. -/
def rd (A : Ω → Window) (H : Ω → PlaneField) (x : Ω) (i : PlaneTest) : ℝ :=
  if tsupport (i : ℂ → ℝ) ⊆ points (A x) then H x i else 0

omit [IsProbabilityMeasure P] in
theorem rd_aem (hG : G ≤ mΩ) (hH : AEMeasurable H P) {i : PlaneTest}
    (hA : Known P G {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}) : AEMeasurable (fun x => rd A H x i) P := by
  obtain ⟨C, hC, h1⟩ := hA
  refine ((pair_aem hH i).indicator (hG _ hC)).congr ?_
  filter_upwards [h1] with x hx
  by_cases h : x ∈ C
  · rw [indicator_of_mem h]; exact (ite_eq_left (hx.2 h)).symm
  · rw [indicator_of_notMem h]; exact (ite_eq_right fun h' => h (hx.1 h')).symm

/-- **All readings on the side `A`.** -/
theorem half_many (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hP : ∀ᵐ x ∂P, Parts (O x) (A x) (B x)) {φ : PlaneTest}
    (hB : AEStronglyMeasurable[G] (fun x => greenCov (points (B x)) φ φ) P)
    (hA : ∀ i : PlaneTest, Known P G {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}) (a : PlaneTest → ℝ) (J : Finset PlaneTest) :
    ∀ (w : Ω → ℂ) (ψ : PlaneTest), Wgt P G w → (∀ᵐ x ∂P, w x ≠ 0 → tsupport (φ : ℂ → ℝ) ⊆ points (B x)) →
      (∀ᵐ x ∂P, w x ≠ 0 → tsupport (ψ : ℂ → ℝ) ⊆ points (A x)) →
        ∫ x, w x * (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) *
          (cis (H x ψ) * cis (∑ i ∈ J, a i * rd A H x i)) ∂P = 0 := by
  induction J using Finset.induction_on with
  | empty =>
    intro w ψ hw hφ hψ
    rw [← half_two hG hH hM hO hP hB hw hφ hψ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [cis]
  | insert i J hi ih =>
    intro w ψ hw hφ hψ
    let S := {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}
    have hS := Wgt.event (hA i)
    have hSc := Wgt.event (known_compl (hA i))
    have h1 := ih (fun x => w x * wt S x) (ψ + a i • i) (hw.mul hS) (hφ.mono fun x hx h => hx (left_ne_zero_of_mul h)) (by
      filter_upwards [hψ] with x hx h
      have hxS : x ∈ S := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      refine (tsupport_add (f := (ψ : ℂ → ℝ)) (g := ((a i • i : PlaneTest) : ℂ → ℝ))).trans (union_subset (hx (left_ne_zero_of_mul h)) ?_)
      exact (tsupport_smul_subset_right (fun _ => a i) (i : ℂ → ℝ)).trans hxS)
    have h2 := ih (fun x => w x * wt Sᶜ x) ψ (hw.mul hSc) (hφ.mono fun x hx h => hx (left_ne_zero_of_mul h))
      (hψ.mono fun x hx h => hx (left_ne_zero_of_mul h))
    have hD : Integrable (fun x => cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) P := by
      refine Integrable.sub ?_ ((Wgt.var hB).mono hG).int
      exact (Wgt.char (G := mΩ) (((pair_aem hH φ).sub (pair_aem hM.1 φ)).aestronglyMeasurable)).int
    have hr : Wgt P mΩ fun x => cis (∑ i ∈ J, a i * rd A H x i) := by
      refine Wgt.char (AEMeasurable.aestronglyMeasurable ?_)
      exact Finset.aemeasurable_fun_sum _ fun i _ => (rd_aem hG hH (hA i)).const_mul _
    have int : ∀ (v : Ω → ℂ) (χ : PlaneTest), Wgt P G v → Integrable (fun x => v x *
        (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) * (cis (H x χ) * cis (∑ i ∈ J, a i * rd A H x i))) P :=
      fun v χ hv => by
        refine (((hv.mono hG).mul ((wgt_field hH χ).mul hr)).int_mul hD).congr (ae_of_all _ fun x => ?_)
        show v x * (_ * _) * _ = v x * _ * (_ * _)
        ring
    have h3 := congrArg₂ (· + ·) h1 h2
    simp only [add_zero] at h3
    rw [← integral_add (int _ _ (hw.mul hS)) (int _ _ (hw.mul hSc))] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = _ + _
    simp only [Finset.sum_insert hi]
    by_cases hx : x ∈ S
    · have e : rd A H x i = H x i := ite_eq_left hx
      rw [wt_mem hx, wt_not (fun h : x ∈ Sᶜ => h hx), e, cis_add, map_add, map_smul, cis_add, smul_eq_mul]
      ring
    · have e : rd A H x i = 0 := ite_eq_right hx
      rw [wt_not hx, wt_mem (show x ∈ Sᶜ from hx), e, cis_add]
      simp [cis]

end Weights

end IGBlueprint.Lib.N32_3FinSp
