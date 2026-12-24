import IGBlueprint.Lib.N47_2FinLawWor
import IGBlueprint.Lib.N47_2FinTipCha
import IGBlueprint.Lib.ExtWangWuLevelEqui
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N33_1FinBdWord

/-!
# Node 47.2, step `LawStep`: the field in a cell

`transport_eq`: a transported field of the first paper is the field in the coordinates. `act_dil`: the signed field of a dilated chart.
`paired_same`: the coupled law of the word of a code is that of the data of the cell, dilated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {k K : ℝ} {ch : InteractingSLE.Chart} {f : HField}

/-- **A transported field is the field in the coordinates of the chart.** -/
theorem transport_eq (hc : ch.IsConformal) {h' : HField} (ht : InteractingSLE.IsChartTransport ch 1 0 (QuantumZipper.chiC k) f h') :
    h' = coordField hWin ch.2.1 (fun z => -ch.2.2 (ch.2.1 z)) (chi k) f := by
  have h1 : PullAdd ch.2.1 (fun z => chi k * ch.2.2 (ch.2.1 z)) f h' := fun φ => by
    refine ⟨InteractingSLE.Chart.pushTest hc φ, ?_, fun z hz => ?_, ?_⟩
    · have h1 := InteractingSLE.Chart.tsupport_pushTest_subset hc φ
      rw [hc.coe_dom] at h1
      exact h1
    · rw [InteractingSLE.Chart.pushTest_apply_of_mem hc φ (hc.inv_mem_dom hz), hc.2.2 z hz, mul_comm _ (φ z), mul_assoc,
        ← mul_pow, ← norm_mul, N47_2FinTip.deriv_mul_inv hc hz, norm_one, one_pow, mul_one]
    · rw [ht.apply_eq hc, one_mul, zero_mul, add_zero, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      ring
  have e : (fun z => -chi k * -ch.2.2 (ch.2.1 z)) = fun z => chi k * ch.2.2 (ch.2.1 z) := funext fun z => by ring
  unfold coordField
  rw [e]
  refine N4_1.pullAdd_unique (fun z hz h0 => ?_) h1 (Classical.epsilon_spec ⟨h', h1⟩)
  have h2 := N47_2FinTip.deriv_mul_inv hc hz
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

theorem conf_neginv : Conf fun z : ℂ => -z⁻¹ := by
  have h0 : ∀ z ∈ IGBlueprint.H, z ≠ 0 := fun z hz e => by
    have h1 : 0 < z.im := hz
    rw [e] at h1; exact lt_irrefl _ h1
  refine ⟨fun z hz => (differentiableAt_inv (h0 z hz)).neg.differentiableWithinAt, fun _ _ _ _ e => inv_injective (neg_injective e), fun z hz => ?_⟩
  have h1 : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 (h0 z hz))

theorem conf_dil {β : ℝ} (hβ : 0 < β) : Conf fun z : ℂ => (β : ℂ) * z :=
  ⟨(differentiableOn_const _).mul differentiableOn_id, fun _ _ _ _ e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ.ne') e,
    fun _ hz => dil_memH hβ hz⟩

theorem arg_cont : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) IGBlueprint.H := by
  refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul fun z hz => ?_))
  exact (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < z.im from hz)))).continuousWithinAt

/-- **The signed field of a dilated chart.** -/
theorem act_dil {F : ℂ → ℂ} {A : ℂ → ℝ} (hF : Conf F) (hA : ContinuousOn A IGBlueprint.H) {β σ : ℝ} (hβ : 0 < β) (h : HField) :
    signedIn k (coordField hWin F A σ h) =
      dilField (inv_pos.2 hβ) (signedIn k (coordField hWin (fun z => F (β * z)) (fun z => A (β * z)) σ h)) := by
  have hA' : ContinuousOn (fun z => σ * A z) IGBlueprint.H := continuousOn_const.mul hA
  have hB := conf_dil hβ
  have hFB : Conf fun z => F (β * z) := ⟨hF.hol.comp hB.hol hB.maps, fun z hz w hw e => hB.inj hz hw (hF.inj (hB.maps hz) (hB.maps hw) e),
    fun z hz => hF.maps (hB.maps hz)⟩
  have hAB : ContinuousOn (fun z : ℂ => σ * A (β * z)) IGBlueprint.H := hA'.comp hB.hol.continuousOn hB.maps
  have hn := conf_neginv
  have h0 : ∀ z ∈ IGBlueprint.H, z ≠ 0 := fun z hz e => by
    have h1 : 0 < z.im := hz
    rw [e] at h1; exact lt_irrefl _ h1
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hneg : ∀ {F : ℂ → ℂ} {a : ℂ → ℝ}, Conf F → ContinuousOn a IGBlueprint.H →
      -pullAdd hWin F (fun z => -σ * a z) h = pullAdd hWin F (fun z => σ * a z) (-h) := fun {F a} hF ha => by
    refine Eq.trans ?_ (N34_5FinDsk.pull_neg (U := hWin) (V := hWin) hF.hol hF.inj hF.maps (continuousOn_const.mul ha) h).symm
    congr 2
    funext z
    show -σ * a z = -(σ * a z)
    ring
  unfold signedIn coordField
  rw [ExtWangWuLevel.dilField_eq_pull, hneg hF hA, hneg (a := fun z => A (β * z)) hFB (hA.comp hB.hol.continuousOn hB.maps)]
  show _ = pullAdd hWin (fun z => z / ((β⁻¹ : ℝ) : ℂ)) (fun _ => 0) _
  have e1 : (fun z : ℂ => z / ((β⁻¹ : ℝ) : ℂ)) = fun z => (β : ℂ) * z := funext fun z => by
    rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm]
  rw [e1, hF.pullAdd_comp hn hA' arg_cont, hFB.pullAdd_comp hn hAB arg_cont]
  have hc1 : Conf ((fun z => F (β * z)) ∘ fun z => -z⁻¹) := ⟨hFB.hol.comp hn.hol hn.maps, fun z hz w hw e =>
    hn.inj hz hw (hFB.inj (hn.maps hz) (hn.maps hw) e), fun z hz => hFB.maps (hn.maps hz)⟩
  have hc2 : ContinuousOn (fun z : ℂ => σ * A (β * -z⁻¹) + chi k * (π - 2 * z.arg)) IGBlueprint.H :=
    (hAB.comp hn.hol.continuousOn hn.maps).add arg_cont
  rw [hc1.pullAdd_comp hB hc2 continuousOn_const]
  have e2 : ∀ z ∈ IGBlueprint.H, (β : ℂ) * -((β : ℂ) * z)⁻¹ = -z⁻¹ := fun z hz => by
    have := h0 z hz
    field_simp
  refine N42_1Fin.pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) _
  · show F (-z⁻¹) = F (β * -(β * z)⁻¹)
    rw [e2 z hz]
  · show σ * A (-z⁻¹) + chi k * (π - 2 * z.arg) = σ * A (β * -(β * z)⁻¹) + chi k * (π - 2 * ((β : ℂ) * z).arg) + 0
    rw [e2 z hz, Complex.arg_real_mul _ hβ, add_zero]

theorem marks_finite (v : Word) : v.marks.Finite := by
  rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _

/-- **The coupled law of a word with the outward data of a cell** is that of the data of the cell, dilated. -/
theorem paired_same (hK : 4 < K) {bC : Steps} (hC : bC.valid) {v : Word} (hv : v.ordered) {β : ℝ} (hβ : 0 < β)
    (h : ∀ x, x ≠ 0 → x ∉ bC.changes → β * x ∉ (v.outerSteps K).changes → (v.outerSteps K).value (β * x) = bC.value x) :
    (paired K (bC.innerWord K)).map (fun p => (p.1.map (dilation β⁻¹), dilField (inv_pos.2 hβ) p.2)) = paired K v := by
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  have ho := N47_2Fin.Wal.inner_ordered (K := K) bC
  rw [ExtWangWuLevel.paired_dil hK0 ho (inv_pos.2 hβ)]
  have hinj : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
  have hinj2 : Function.Injective fun y : ℝ => -y⁻¹ / β := fun a b h => hinj ((div_left_inj' hβ.ne').1 h)
  have hinj3 : Function.Injective fun y : ℝ => β * y := fun a b h => mul_left_cancel₀ hβ.ne' h
  refine N33_1FinBd.paired_eq_of_heights hK0 (N61_1.ordered_wdil (inv_pos.2 hβ) ho) hv
    (S := {0} ∪ (N61_1.wdil β⁻¹ (bC.innerWord K)).marks ∪ v.marks ∪ (fun y : ℝ => -y⁻¹) ⁻¹' ((v.outerSteps K).changes : Set ℝ) ∪
      (fun y : ℝ => -y⁻¹ / β) ⁻¹' (bC.changes : Set ℝ) ∪ (fun y : ℝ => β * y) ⁻¹' ((N19_1Cor.retS K bC).changes : Set ℝ))
    (((((((finite_singleton _).union (marks_finite _)).union (marks_finite _)).union ((Finset.finite_toSet _).preimage hinj.injOn)).union
      ((Finset.finite_toSet _).preimage hinj2.injOn))).union ((Finset.finite_toSet _).preimage hinj3.injOn)) fun y hy => ?_
  simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hy
  obtain ⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y5⟩ := hy
  obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.opp.ray := by
    rcases lt_or_gt_of_ne y0 with h2 | h2
    · exact ⟨.right, by show 0 < (-1 : ℝ) * y; linarith⟩
    · exact ⟨.left, by show 0 < (1 : ℝ) * y; linarith⟩
  have hsg : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  have ht : -y⁻¹ ∈ s.ray := by
    have h1 : 0 < s.opp.sign * y := hs
    rw [hsg] at h1
    show 0 < s.sign * -y⁻¹
    have : s.sign * -y⁻¹ = -s.sign * y * (y⁻¹) ^ 2 := by field_simp
    rw [this]; positivity
  have hx : -y⁻¹ / β ∈ s.ray := by
    have h1 : 0 < s.sign * -y⁻¹ := ht
    show 0 < s.sign * (-y⁻¹ / β)
    rw [← mul_div_assoc]; exact div_pos h1 hβ
  have e1 : -(-y⁻¹ / β)⁻¹ = β * y := by field_simp
  have e2 : |-y⁻¹ / β|⁻¹ = |y| / β⁻¹ := by
    rw [abs_div, abs_neg, abs_inv, abs_of_pos hβ]; field_simp
  have k1 := inner_cum (K := K) hK0 hC hx (by rw [e1]; exact y5)
  have k2 := N47_2Fin.outer_value (K := K) hv ht y3
  have k3 := h (-y⁻¹ / β) (div_ne_zero (neg_ne_zero.2 (inv_ne_zero y0)) hβ.ne') y4 (by rw [mul_div_cancel₀ _ hβ.ne']; exact y3)
  rw [mul_div_cancel₀ _ hβ.ne'] at k3
  have k4 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  rw [e2] at k1
  rw [k3, k4, abs_neg, abs_inv, inv_inv] at k2
  rw [N42_1Fin.heights_cum (N61_1.ordered_wdil (inv_pos.2 hβ) ho) hs y1, N42_1Fin.heights_cum hv hs y2, N14_1.cum_wdil_div (inv_pos.2 hβ), k1]
  congr 1
  have : v.cum s.opp |y| = crit K + 1 + s.sign * bC.value (-y⁻¹ / β) / lam K := by
    rw [k2]; field_simp; ring
  rw [this]

end IGBlueprint.Lib.N47_2FinLaw
