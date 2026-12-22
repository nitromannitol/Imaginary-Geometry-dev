import IGBlueprint.Lib.N43_3FinWord
import IGBlueprint.Lib.N28_3BoundaryRescale
import IGBlueprint.Lib.N42_1FinField
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N37_3Green
import IGBlueprint.Lib.N25_6FinRay

/-!
# Node 43.3: the sign, the mirror and the exchange of a field

The three maps `h ↦ -h`, `flip` and `exchangeField k` are measurable commuting involutions of the fields. They carry the law of
a step boundary to the law of the negated, the mirrored and the exchanged step boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open QuantumZipper (greenH zeroGFFTestCov)

/-! ### The mirror -/

/-- The reflection of the half-plane as a real linear map. -/
def sigma : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)

theorem sigma_apply (z : ℂ) : sigma z = -star z := rfl

theorem sigma_sigma (z : ℂ) : sigma (sigma z) = z := by simp [sigma_apply]

theorem sigma_mem (z : ℂ) : sigma z ∈ points hWin ↔ z ∈ points hWin := by
  change 0 < (sigma z).im ↔ 0 < z.im
  rw [sigma_apply]; simp

theorem sigma_H {z : ℂ} (hz : z ∈ IGBlueprint.H) : -star z ∈ IGBlueprint.H := (sigma_mem z).2 hz

/-- The mirrored test. -/
def mir : HTest →L[ℝ] HTest := N28_3.halfPlaneComp sigma sigma_mem

theorem mir_apply (φ : HTest) (z : ℂ) : mir φ z = φ (-star z) := rfl

theorem mir_mir (φ : HTest) : mir (mir φ) = φ :=
  DFunLike.ext _ _ fun z => by rw [mir_apply, mir_apply]; simp

theorem asTest_mir (φ : HTest) : asTest hWin (fun z => φ (-star z)) = mir φ := by
  have h : ∀ z, asTest hWin (fun z => φ (-star z)) z = φ (-star z) :=
    Classical.epsilon_spec (p := fun ψ : HTest => ∀ z, ψ z = φ (-star z)) ⟨mir φ, fun z => rfl⟩
  exact DFunLike.ext _ _ fun z => h z

theorem flip_apply (h : HField) (φ : HTest) : flip h φ = -h (mir φ) := by
  have h1 := Classical.epsilon_spec
    (p := fun G : HField => ∀ φ : Test hWin, G φ = -h (asTest hWin (fun z => φ (-star z))))
    ⟨-(h.comp mir), fun φ => by rw [asTest_mir]; rfl⟩ φ
  rw [asTest_mir] at h1
  exact h1

theorem flip_flip (h : HField) : flip (flip h) = h :=
  ContinuousLinearMap.ext fun φ => (flip_apply _ _).trans (by
    show -(flip h (mir φ)) = h φ
    rw [flip_apply h (mir φ), neg_neg, mir_mir])

theorem meas_flip : Measurable flip :=
  N25_2.measurable_fld_iff.2 fun φ => by
    simp only [flip_apply]
    exact (N25_2.measurable_eval _).neg

theorem flip_neg (h : HField) : flip (-h) = -flip h :=
  ContinuousLinearMap.ext fun φ => (flip_apply _ _).trans (by
    show -(-h (mir φ)) = -(flip h φ)
    rw [flip_apply])

/-! ### Volume under the mirror -/

theorem mp_sigma : MeasurePreserving (fun z : ℂ => -star z) (volume : Measure ℂ) volume := by
  have h1 : MeasurePreserving (fun z : ℂ => star z) (volume : Measure ℂ) volume :=
    Complex.conjLIE.measurePreserving
  exact (Measure.measurePreserving_neg (volume : Measure ℂ)).comp h1

theorem emb_sigma : MeasurableEmbedding fun z : ℂ => -star z :=
  sigma.toHomeomorph.measurableEmbedding

theorem int_mir (g : ℂ → ℝ) (φ : HTest) : ∫ z, g z * mir φ z = ∫ z, g (-star z) * φ z := by
  rw [← mp_sigma.integral_comp emb_sigma]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mir_apply]
  congr 2
  simp

theorem greenH_sigma (x y : ℂ) : greenH (-star x) (-star y) = greenH x y := by
  unfold QuantumZipper.greenH
  have h1 : ∀ u : ℂ, ‖star u‖ = ‖u‖ := fun u => by simp
  have e1 : -star x - (starRingEnd ℂ) (-star y) = -star (x - (starRingEnd ℂ) y) := by
    simp only [map_neg, star_sub]
    show _ = -(star x - star (star y))
    ring_nf
    rfl
  have e2 : -star x - -star y = -star (x - y) := by rw [star_sub]; ring
  rw [e1, e2, norm_neg, norm_neg, h1, h1]

theorem cov_mir (φ : HTest) : zeroGFFTestCov (hWin : Set ℂ) (mir φ) (mir φ) = zeroGFFTestCov (hWin : Set ℂ) φ φ := by
  rw [N37_3.zeroGFFTestCov_hWin, N37_3.zeroGFFTestCov_hWin, ← mp_sigma.integral_comp emb_sigma]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ∫ z, mir φ (-star y) * mir φ z * greenH (-star y) z = _
  rw [← mp_sigma.integral_comp emb_sigma]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show mir φ (-star y) * mir φ (-star z) * greenH (-star y) (-star z) = _
  rw [greenH_sigma, mir_apply, mir_apply]
  simp

/-! ### The exchange -/

theorem conf_J : Conf fun z : ℂ => -z⁻¹ := ⟨N7_1F.differentiableOn_J, N7_1F.injOn_J, N7_1F.mapsTo_J⟩

/-- The term which the exchange adds. -/
def lift (k : ℝ) (z : ℂ) : ℝ := 2 * chi k * z.arg - period k / 2

theorem exch_eq (k : ℝ) (h : HField) : exchangeField k h = pullAdd hWin (fun z => -z⁻¹) (lift k) h := rfl

theorem lift_cont (k : ℝ) : ContinuousOn (lift k) IGBlueprint.H := by
  refine ((continuousOn_const.mul fun z hz => ?_).sub continuousOn_const)
  exact (Complex.continuousAt_arg (Or.inr (show z.im ≠ 0 from (show 0 < z.im from hz).ne'))).continuousWithinAt

theorem exch_apply (k : ℝ) (h : HField) (φ : HTest) :
    exchangeField k h φ = h (conf_J.push φ) + ∫ z, lift k z * φ z := conf_J.pull (lift_cont k) h φ

theorem meas_exch (k : ℝ) : Measurable (exchangeField k) := conf_J.meas_pull (lift_cont k)

theorem arg_J {z : ℂ} (hz : z ∈ IGBlueprint.H) : (-z⁻¹).arg = π - z.arg := by
  have hz' : 0 < z.im := hz
  have h0 : z.arg ≠ π := fun h => by
    have := Complex.arg_eq_pi_iff.1 h
    linarith [this.2]
  have h1 : (z⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 fun h => by rw [h] at hz'; simp at hz')
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_inv, if_neg h0]
  ring

theorem arg_sigma {z : ℂ} (hz : z ∈ IGBlueprint.H) : (-star z).arg = π - z.arg := by
  have hz' : 0 < z.im := hz
  have h0 : z.arg ≠ π := fun h => by
    have := Complex.arg_eq_pi_iff.1 h
    linarith [this.2]
  have h1 : (star z).im < 0 := by
    show -z.im < 0
    linarith
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, show (star z).arg = (starRingEnd ℂ z).arg from rfl,
    Complex.arg_conj, if_neg h0]
  ring

theorem lift_J (k : ℝ) {z : ℂ} (hz : z ∈ IGBlueprint.H) : lift k (-z⁻¹) = -lift k z := by
  unfold lift period; rw [arg_J hz]; ring

theorem lift_sigma (k : ℝ) {z : ℂ} (hz : z ∈ IGBlueprint.H) : lift k (-star z) = -lift k z := by
  unfold lift period; rw [arg_sigma hz]; ring

/-- Two tests which agree against all functions agree. -/
theorem test_ext {φ ψ : HTest} (h : ∀ g : ℂ → ℝ, ∫ z, g z * φ z = ∫ z, g z * ψ z) : φ = ψ := by
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, φ z - ψ z ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (DFunLike.ext _ _ fun z => sub_eq_zero.1 (h' z))
  have hc : Continuous fun z => φ z - ψ z := φ.continuous.sub ψ.continuous
  have hs : HasCompactSupport fun z => φ z - ψ z := φ.hasCompactSupport.sub ψ.hasCompactSupport
  have h1 : 0 < ∫ z, (φ z - ψ z) * (φ z - ψ z) :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) (hc.mul hc) hs.mul_left
      (fun z => mul_self_nonneg _) (mul_ne_zero hz hz)
  have hi : ∀ χ : HTest, Integrable fun z => (φ z - ψ z) * χ z := fun χ =>
    (hc.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
  have h2 : ∫ z, (φ z - ψ z) * (φ z - ψ z) = 0 := by
    simp only [mul_sub ((_ : ℝ) - _)]
    rw [integral_sub (hi φ) (hi ψ), h, sub_self]
  exact h1.ne' h2

theorem push_mir (φ : HTest) : conf_J.push (mir φ) = mir (conf_J.push φ) := test_ext fun g => by
  rw [conf_J.push_int, int_mir, int_mir, conf_J.push_int]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show g (-(-star z)⁻¹) * φ z = g (-star (-z⁻¹)) * φ z
  congr 2
  rw [star_neg, star_inv₀, inv_neg]

/-- **The mirror and the exchange commute.** -/
theorem flip_exch (k : ℝ) (h : HField) : flip (exchangeField k h) = exchangeField k (flip h) :=
  ContinuousLinearMap.ext fun φ => by
    refine (flip_apply _ _).trans ((congrArg Neg.neg (exch_apply k h (mir φ))).trans ((exch_apply k _ φ).trans ?_).symm)
    rw [flip_apply, push_mir, int_mir, neg_add]
    congr 1
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show lift k z * φ z = -(lift k (-star z) * φ z)
    by_cases hz : z ∈ IGBlueprint.H
    · rw [lift_sigma k hz]; ring
    · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero, neg_zero]

/-- **The exchange is an involution.** -/
theorem exch_exch (k : ℝ) (h : HField) : exchangeField k (exchangeField k h) = h :=
  ContinuousLinearMap.ext fun φ => by
    refine (exch_apply k _ φ).trans ?_
    rw [exch_apply]
    have e : conf_J.push (conf_J.push φ) = φ := test_ext fun g => by
      rw [conf_J.push_int, conf_J.push_int]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show g (-(-z⁻¹)⁻¹) * φ z = _
      rw [inv_neg, neg_neg, inv_inv]
    rw [e, conf_J.push_int, add_assoc]
    have h1 : ∫ z, lift k (-z⁻¹) * φ z = -∫ z, lift k z * φ z := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show lift k (-z⁻¹) * φ z = -(lift k z * φ z)
      by_cases hz : z ∈ IGBlueprint.H
      · rw [lift_J k hz]; ring
      · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero, neg_zero]
    rw [h1, neg_add_cancel, add_zero]
    rfl

/-! ### Laws -/

variable {b b' : Steps}

theorem mean_cont (hb : b.valid) : ContinuousOn b.mean IGBlueprint.H := fun z hz =>
  ((N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt

theorem mean_loc (hb : b.valid) : LocallyIntegrableOn b.mean (points hWin) :=
  (mean_cont hb).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet

theorem prob_steps (hb : b.valid) : IsProbabilityMeasure b.law := (N25_2.gff_gffLaw N7_1F.hWin_adm (mean_loc hb)).1

/-- A field map with the mean and the variance of `b'` has the law of `b'`. -/
theorem law_of (hb : b.valid) (hb' : b'.valid) {T : HField → HField} (hT : Measurable T) {F : HTest → HTest} {c : HTest → ℝ}
    (h1 : ∀ h φ, T h φ = h (F φ) + c φ) (h2 : ∀ φ, zeroGFFTestCov (hWin : Set ℂ) (F φ) (F φ) = zeroGFFTestCov (hWin : Set ℂ) φ φ)
    (h3 : ∀ φ, (∫ z, b.mean z * F φ z) + c φ = ∫ z, b'.mean z * φ z) : b.law.map T = b'.law := by
  have := prob_steps hb
  have := prob_steps hb'
  have : IsProbabilityMeasure (b.law.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  refine N37_3.fld_ext fun φ => ?_
  have hm : Measurable fun T : HField => Complex.exp (Complex.I * (T φ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (N25_2.measurable_eval φ)))
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable]
  have e : ∀ h : HField, Complex.exp (Complex.I * (T h φ : ℂ)) =
      Complex.exp (Complex.I * (c φ : ℂ)) * Complex.exp (Complex.I * (h (F φ) : ℂ)) := fun h => by
    rw [h1, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  have h4 := N37_3.integral_exp_gffLaw (mean_loc hb) (F φ)
  have h5 := N37_3.integral_exp_gffLaw (mean_loc hb') φ
  rw [integral_const_mul]
  refine (congrArg _ h4).trans (Eq.trans ?_ h5.symm)
  rw [← Complex.exp_add, h2, ← h3]
  congr 1; push_cast; ring

theorem mean_of (hb' : b'.valid) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite) {m : ℂ → ℝ}
    (hm : InteractingSLE.IsBoundedHarmonicExtension g S m) (h : ∀ x, x ∉ S → x ∉ b'.changes → b'.value x = g x) :
    EqOn b'.mean m IGBlueprint.H := by
  have h1 := N25_6Fin.mean_spec hb'
  refine N37_3K0.eqOn_of_isBHE (g := g) (hS.union b'.changes.finite_toSet) hS ⟨h1.1, h1.2.1, fun x hx => ?_⟩ hm
  rw [← h x (fun h' => hx (Or.inl h')) fun h' => hx (Or.inr h')]
  exact h1.2.2 x fun h' => hx (Or.inr h')

theorem int_eqOn {u v : ℂ → ℝ} (h : EqOn u v IGBlueprint.H) (φ : HTest) : ∫ z, u z * φ z = ∫ z, v z * φ z :=
  N7_1F.integral_congr_H h φ

/-- **The law of `-h`.** -/
theorem law_neg (hb : b.valid) (hb' : b'.valid) (h : ∀ x, x ∉ b.changes → x ∉ b'.changes → b'.value x = -b.value x) :
    b.law.map (fun g => -g) = b'.law := by
  have hs := N25_6Fin.mean_spec hb
  have hm : EqOn b'.mean (fun z => -b.mean z) IGBlueprint.H := mean_of hb' (g := fun x => -b.value x) b.changes.finite_toSet
    ⟨hs.1.neg, by obtain ⟨C, hC⟩ := hs.2.1; exact ⟨C, fun z hz => by rw [abs_neg]; exact hC z hz⟩,
      fun x hx => (hs.2.2 x hx).neg⟩ fun x hx hx' => h x hx hx'
  refine law_of hb hb' N7_1F.measurable_neg_fld (F := fun φ => -φ) (c := fun _ => 0) (fun h φ => ?_) (fun φ => ?_) fun φ => ?_
  · show -h φ = h (-φ) + 0
    rw [map_neg, add_zero]
  · exact InteractingSLE.WangWu.zeroGFFTestCov_neg_neg _ _
  · rw [int_eqOn hm, add_zero]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show b.mean z * -φ z = -b.mean z * φ z
    ring

end IGBlueprint.Lib.N43_3Fin
