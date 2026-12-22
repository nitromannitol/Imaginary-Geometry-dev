import IGBlueprint.Lib.N47_2FinSliOff
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.GFFField
import IGBlueprint.Lib.N9_5FinField

/-!
# Node 47.2, the slit: the law of the field in the chart of a candidate

`slit_law`: the field of the outward program of a valid candidate has the boundary data `(d.profile K w).moved d.x`.
`centeredOut_eq`: the centered outward field is a return field of the first paper; `out_target`: the outward field seen from a real
target is a translate of the outward field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid pastS pastS_valid)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {k K : ℝ} {w : Word} {b b' : Steps}

/-! ### Fields with given boundary data -/

theorem law_of_gff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → HField}
    (hb : b.valid) (h : IsGFFWithBoundaryData P Y b.value b.changes) : P.map Y = b.law := by
  have h1 := N25_6Fin.mean_spec hb
  have h2 : ContinuousOn b.mean (points hWin) := fun z hz => (h1.1 z hz).1.continuousAt.continuousWithinAt
  exact N9_5Fin.gff_eq N7_1F.hWin_adm (h2.locallyIntegrableOn hWin.isOpen.measurableSet)
    ⟨inferInstance, h.1, h.2 _ h1⟩

theorem gff_of_law (hb : b.valid) : IsProbabilityMeasure b.law ∧ IsGFFWithBoundaryData b.law id b.value b.changes := by
  have h1 := N25_6Fin.mean_spec hb
  have h2 : ContinuousOn b.mean (points hWin) := fun z hz => (h1.1 z hz).1.continuousAt.continuousWithinAt
  obtain ⟨a1, -, a3⟩ := N25_2.gff_gffLaw N7_1F.hWin_adm (h2.locallyIntegrableOn hWin.isOpen.measurableSet)
  refine ⟨a1, measurable_id, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ b.mean QuantumZipper.H := Impl.eqOn_of_isBoundedHarmonicExtension b.changes.finite_toSet h1 hu₀
  have e : (fun φ (f : HField) => id f φ - ∫ z, u₀ z * φ z) = fun φ (f : HField) => f φ - ∫ z, b.mean z * φ z := by
    funext φ f
    rw [N7_1F.integral_congr_H he φ]
    rfl
  rw [e]
  exact a3

/-- Data which agree off a finite set have the same law. -/
theorem law_congr (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : S.Finite) (h : ∀ y ∉ S, b.value y = b'.value y) :
    b.law = b'.law := by
  have h1 := N25_6Fin.mean_spec hb
  have h2 := N25_6Fin.mean_spec hb'
  refine N15_6.gffLaw_congr fun z hz => ?_
  refine N37_3K0.eqOn_of_isBHE (g := b.value) (hS.union (b.changes.finite_toSet)) (b'.changes.finite_toSet.union hS)
    ⟨h1.1, h1.2.1, fun x hx => h1.2.2 x fun h' => hx (Or.inr h')⟩ ⟨h2.1, h2.2.1, fun x hx => ?_⟩ hz
  rw [h x fun h' => hx (Or.inr h')]
  exact h2.2.2 x fun h' => hx (Or.inl h')

theorem moved_valid (hb : b.valid) (x : ℝ) : (b.moved x).valid := by
  intro y hy
  have h2 := hb (y + x) fun h => hy (Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩)
  have h3 : Tendsto (fun z : ℝ => z + x) (𝓝 y) (𝓝 (y + x)) := (continuous_id.add continuous_const).tendsto y
  exact h3.eventually h2

/-! ### The outward field -/

theorem centeredOut_eq (k : ℝ) (g : HField) : centeredOut k g = returnField (-(π * chi k)) (-chi k) g := by
  have hc : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) (points hWin) := fun z hz =>
    (continuousAt_const.mul ((continuousAt_const.mul (Complex.continuousAt_arg (Or.inr (ne_of_gt hz)))).sub
      continuousAt_const)).continuousWithinAt
  ext φ
  have e1 : SupercriticalConformalCovariance.confPushTest N9_5Fin.J_bij φ = Chart.pushTest isConformal_infinityReturnChart φ := by
    ext z
    by_cases hz : z ∈ QuantumZipper.H
    · have hw := N7_1F.J_mem hz
      have hzz := N7_1F.J_J (N7_1F.ne_zero_of_mem hz)
      have h1 := N9_5Fin.confPush_val N9_5Fin.J_bij φ hw
      have h2 := N33_1FinBd.push_inv isConformal_infinityReturnChart φ hw
      change Chart.pushTest isConformal_infinityReturnChart φ (N7_1F.J (N7_1F.J z)) *
        ‖deriv N7_1F.J (N7_1F.J z)‖ ^ 2 = _ at h2
      rw [hzz] at h1 h2
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (N7_1F.deriv_J_ne (N7_1F.ne_zero_of_mem hw))))
        (h1.trans h2.symm)
    · exact ((SupercriticalConformalCovariance.confPushTest N9_5Fin.J_bij φ).zero_on_compl hz).trans
        ((Chart.pushTest isConformal_infinityReturnChart φ).zero_on_compl hz).symm
  have h1 : centeredOut k g φ = _ := N9_5Fin.pull_eq N9_5Fin.J_bij hc (-g) φ
  rw [h1, returnField_apply, e1]
  have h2 : (-g) (Chart.pushTest isConformal_infinityReturnChart φ) =
    -(g (Chart.pushTest isConformal_infinityReturnChart φ)) := rfl
  have h3 : ∫ z, chi k * (2 * z.arg - π) * φ z =
      -(π * chi k) * (∫ z, φ z) + -chi k * ∫ z, infinitySourceChart.2.2 z * φ z := by
    have hi1 : Integrable fun w => φ w := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hi2 : Integrable fun w => infinitySourceChart.2.2 w * φ w :=
      integrable_mul_testOn_of_continuousOn continuousOn_infinitySourceChart_lift' φ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    congr 1
    funext z
    rw [infinitySourceChart_lift]
    ring
  rw [h2, h3]
  ring

theorem ret_out (k : ℝ) (g : HField) : returnField (π * chi k) (chi k) (centeredOut k g) = g := by
  rw [centeredOut_eq, show -(π * chi k) = π * chi k - 2 * π * chi k by ring]
  exact GFFField.returnField_returnInv _ _ g

theorem out_ret (k : ℝ) (g : HField) : centeredOut k (returnField (π * chi k) (chi k) g) = g := by
  rw [centeredOut_eq, show -(π * chi k) = π * chi k - 2 * π * chi k by ring]
  exact GFFField.returnInv_returnField _ _ g

/-- **The outward field seen from a real target** is a translate of the outward field. -/
theorem out_target (hK : 0 < K) {e : ℝ} (he : e ≠ 0) (g : HField) :
    centeredOut (dual K) (targetField K e g) = Exist.flowField (-e⁻¹) 0 (centeredOut (dual K) g) := by
  have h1 := N33_1FinBd.field_move (K := K) hK he (π * chi (dual K)) (centeredOut (dual K) g)
  have h2 := ret_out (dual K) g
  have h3 : returnField (π * chi (dual K)) (chiC (dual K)) (Exist.flowField (-e⁻¹) 0 (centeredOut (dual K) g)) =
      targetField K e g := h1.trans (congrArg _ h2)
  rw [← h3]
  exact out_ret (dual K) _

theorem moveField_eq (x : ℝ) (h : HField) : moveField hWin x 0 h = Exist.flowField x 0 h := by
  have hV : ∀ w ∈ points hWin, w + (x : ℂ) ∈ points hWin := fun w hw => by
    show 0 < (w + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hw
  ext φ
  rw [N28_2Fin.moveField_apply hV, Exist.flowField_apply, zero_mul, zero_mul]
  congr 2
  ext z
  rw [Exist.pushTest_shiftChart_apply]
  rfl

/-! ### The data -/

theorem outS_eq (K : ℝ) (w : Word) : outS K w = w.outerSteps K := by
  have h1 : (outS K w).value = (w.outerSteps K).value := by
    funext y
    show -w.heights K (-y⁻¹) + -(π * chiC (dual K)) + -chiC (dual K) * liftBoundary y =
      -w.heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K))
    unfold liftBoundary
    split_ifs <;> ring
  have h2 : (outS K w).changes = (w.outerSteps K).changes := by
    show insert 0 ((N7_1H.marksF w).image _) = insert 0 (w.breaks.image _)
    rw [N8_2Fin.breaks_eq]
  cases h3 : outS K w
  cases h4 : w.outerSteps K
  rw [h3, h4] at h1 h2
  exact congrArg₂ Steps.mk h1 h2

theorem outerSteps_valid (K : ℝ) (w : Word) : (w.outerSteps K).valid := outS_eq K w ▸ outS_valid

theorem out_gff (K : ℝ) (w : Word) : IsGFFWithBoundaryData (w.field K) (centeredOut (dual K)) (outS K w).value (outS K w).changes := by
  have h0 := N7_1F.gff_word K w
  rw [← N7_1H.coe_marksF] at h0
  have h1 := isGFFWithBoundaryData_returnField (-(π * chi (dual K))) (-chi (dual K))
    ((PiecewiseConstant.existsUnique_isBoundedHarmonicExtension (N7_1H.stepsOf_valid K w)).imp fun _ h => h.1) h0
  have e : centeredOut (dual K) = fun g => returnField (-(π * chi (dual K))) (-chi (dual K)) (id g) :=
    funext (centeredOut_eq _)
  rw [e]
  exact h1

/-- The outward data of a retargeted word. -/
theorem retarget_out (hK : 0 < K) (hw : w.ordered) {e : ℝ} (he : e ≠ 0) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (pastS K w (-e)).value y = ((w.retarget K e).outerSteps K).value y := by
  obtain ⟨S, h2, k2⟩ := N33_1FinBd.heights_retarget hw hK he
    fun h => N35_3.positive_ordered (N15_3.ordered_swap hw) K (neg_pos.2 h)
  have hinj : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
  refine ⟨insert 0 (insert e⁻¹ ((fun y : ℝ => -y⁻¹) ⁻¹' S)), ((h2.preimage hinj.injOn).insert _).insert _, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_preimage, not_or] at hy
  obtain ⟨hy0, hye, hy2⟩ := hy
  have hs : e * y - 1 ≠ 0 := fun h => hye (by field_simp; linarith)
  have hu : e * -y⁻¹ / (e + -y⁻¹) = -(y + (-e)⁻¹)⁻¹ := by
    have h3 : e + -y⁻¹ = (e * y - 1) / y := by field_simp; ring
    have h4 : y + (-e)⁻¹ = (e * y - 1) / e := by field_simp; ring
    rw [h3, h4, inv_div]
    field_simp
  have hun : -y⁻¹ + e < 0 ↔ (e * y - 1) / y < 0 := by
    rw [show -y⁻¹ + e = (e * y - 1) / y by field_simp; ring]
  have hun' : y + (-e)⁻¹ < 0 ↔ (e * y - 1) / e < 0 := by
    rw [show y + (-e)⁻¹ = (e * y - 1) / e by field_simp; ring]
  show -w.heights K (-(y + (-e)⁻¹)⁻¹) + -(π * chiC (dual K)) + -chiC (dual K) * liftBoundary (y + (-e)⁻¹) =
    -(w.retarget K e).heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K))
  rw [k2 _ hy2, hu, show chi K = -chiC (dual K) by rw [N33_1FinBd.chi_neg hK, neg_neg]]
  unfold liftBoundary N33_1FinBd.turnAt
  rw [if_congr hun rfl rfl, if_congr hun' rfl rfl]
  change _ = _ + (if y < 0 then -(-π * chiC (dual K)) else -π * chiC (dual K))
  rcases lt_or_gt_of_ne he with h | h <;> rcases lt_or_gt_of_ne hy0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hs with h3 | h3
  · rw [ite_eq_right (not_lt.2 (div_pos_of_neg_of_neg h3 h).le), ite_eq_right (not_lt.2 (div_pos_of_neg_of_neg h3 h0).le),
      ite_eq_left h, ite_eq_left h0]; ring
  · rw [ite_eq_left (div_neg_of_pos_of_neg h3 h), ite_eq_left (div_neg_of_pos_of_neg h3 h0),
      ite_eq_left h, ite_eq_left h0]; ring
  · rw [ite_eq_right (not_lt.2 (div_pos_of_neg_of_neg h3 h).le), ite_eq_left (div_neg_of_neg_of_pos h3 h0),
      ite_eq_left h, ite_eq_right (not_lt.2 h0.le)]; ring
  · nlinarith
  · rw [ite_eq_left (div_neg_of_neg_of_pos h3 h), ite_eq_right (not_lt.2 (div_pos_of_neg_of_neg h3 h0).le),
      ite_eq_right (not_lt.2 h.le), ite_eq_left h0]; ring
  · nlinarith
  · rw [ite_eq_left (div_neg_of_neg_of_pos h3 h), ite_eq_left (div_neg_of_neg_of_pos h3 h0),
      ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h0.le)]; ring
  · rw [ite_eq_right (not_lt.2 (div_pos h3 h).le), ite_eq_right (not_lt.2 (div_pos h3 h0).le),
      ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h0.le)]; ring

/-- The field in which the outward program of a candidate runs. -/
def slitField (d : Candidate) (K : ℝ) (g : HField) : HField :=
  moveField hWin d.x 0 (centeredOut (dual K) (if d.e = pole then g else targetField K (value d.e).re g))

theorem profile_valid (d : Candidate) (K : ℝ) (w : Word) : (d.profile K w).valid := outerSteps_valid _ _

/-- A real target. -/
theorem target_ne {d : Candidate} (h1 : d.e ∈ frontier half) (h2 : d.e ≠ pt 0) (h : d.e ≠ pole) : (value d.e).re ≠ 0 := by
  rcases N7_3Fin.closed_cases (frontier_subset_closure h1) with h3 | h3 | ⟨x, h3⟩
  · rw [N1_2.isRegion_half.1.frontier_eq] at h1
    exact absurd h3 h1.2
  · exact absurd h3 h
  · rw [h3] at h2 ⊢
    exact fun h0 => h2 (congrArg realPt h0)

/-- **The law of the field of the slit.** -/
theorem slit_law (hK : 0 < K) (hw : w.ordered) (d : Candidate) (h1 : d.e ∈ frontier half) (h2 : d.e ≠ pt 0) :
    Measurable (slitField d K) ∧ (w.field K).map (slitField d K) = ((d.profile K w).moved d.x).law := by
  have hP := N7_1F.isProb_word K w
  have key : ∃ b : Steps, b.valid ∧ (∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, b.value y = (d.profile K w).value y) ∧
      IsGFFWithBoundaryData (w.field K)
        (fun g => centeredOut (dual K) (if d.e = pole then g else targetField K (value d.e).re g)) b.value b.changes := by
    unfold Candidate.profile
    by_cases he : d.e = pole
    · simp only [ite_eq_left he]
      exact ⟨outS K w, outS_valid, ⟨∅, finite_empty, fun y _ => by rw [outS_eq]⟩, out_gff K w⟩
    · simp only [ite_eq_right he]
      have h3 := target_ne h1 h2 he
      refine ⟨pastS K w (-(value d.e).re), pastS_valid, retarget_out hK hw h3, ?_⟩
      have h4 := Supp9.IsGFFWithBoundaryData.recenter outS_valid (-(value d.e).re⁻¹) (out_gff K w)
      simp only [out_target hK h3]
      unfold pastS
      rw [inv_neg]
      exact h4
  obtain ⟨b, hb, ⟨S, hS, hbS⟩, hG⟩ := key
  have h3 := Supp9.IsGFFWithBoundaryData.recenter hb d.x hG
  have e : slitField d K = fun g => Exist.flowField d.x 0
      (centeredOut (dual K) (if d.e = pole then g else targetField K (value d.e).re g)) := by
    funext g
    exact moveField_eq _ _
  rw [e]
  refine ⟨h3.1, (law_of_gff (b := b.moved d.x) (moved_valid hb _) h3).trans ?_⟩
  refine law_congr (moved_valid hb _) (moved_valid (profile_valid d K w) _) (S := (fun y => y + d.x) ⁻¹' S)
    (hS.preimage (add_left_injective _).injOn) fun y hy => ?_
  exact hbS _ hy

end IGBlueprint.Lib.N47_2Fin
