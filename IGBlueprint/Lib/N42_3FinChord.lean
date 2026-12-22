import IGBlueprint.Lib.N42_3FinAsm
import IGBlueprint.Lib.N33_1FinBdPair
import IGBlueprint.Lib.N33_1FinBd

/-!
# Node 42.3: the chord is the counterflow of the outward field

`signedIn_eq`: the signed inward field of the text is the returned field of the first paper. `chord_step`: the counterflow of
the outward field, with its field, has the coupled law of the word (`N33_1FinBd.counterflow_pair`), so its path is the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint InteractingSLE.Sec7.StripSysField
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open QuantumZipper (chiC)

variable {k K : ℝ} {w : Word}

theorem signedIn_eq (k : ℝ) (h : HField) : signedIn k h = returnField (π * chiC k) (chiC k) h := by
  have hc := isConformal_infinityReturnChart
  have hd : ∀ z ∈ points hWin, deriv (fun z : ℂ => -z⁻¹) z ≠ 0 := fun z hz => by
    have hz0 : z ≠ 0 := mem_H_ne_zero hz
    have h1 : HasDerivAt (fun z : ℂ => -z⁻¹) (-(-(z ^ 2)⁻¹)) z := (hasDerivAt_inv hz0).neg
    rw [h1.deriv, neg_neg]
    exact inv_ne_zero (pow_ne_zero 2 hz0)
  have h1 : PullAdd (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-h) (returnField (π * chiC k) (chiC k) h) := by
    intro φ
    refine ⟨InteractingSLE.Chart.pushTest hc φ, ?_, fun z hz => ?_, ?_⟩
    · have h2 := InteractingSLE.Chart.tsupport_pushTest_subset hc φ
      have e : (fun z : ℂ => -z⁻¹) '' points hWin = (infinityReturnChart.dom : Set ℂ) := by
        rw [coe_dom_infinityReturnChart]
        refine Subset.antisymm (image_subset_iff.2 fun z hz => negInv_mem_H hz) fun z hz => ?_
        exact ⟨-z⁻¹, negInv_mem_H hz, negInv_negInv z⟩
      rw [e]; exact h2
    · have h3 : -z⁻¹ ∈ infinityReturnChart.dom := by
        rw [← SetLike.mem_coe, coe_dom_infinityReturnChart]; exact negInv_mem_H hz
      have hz0 : z ≠ 0 := mem_H_ne_zero hz
      have d1 : ∀ v : ℂ, v ≠ 0 → deriv (fun z : ℂ => -z⁻¹) v = (v ^ 2)⁻¹ := fun v hv => by
        have h4 : HasDerivAt (fun z : ℂ => -z⁻¹) (-(-(v ^ 2)⁻¹)) v := (hasDerivAt_inv hv).neg
        rw [h4.deriv, neg_neg]
      rw [InteractingSLE.Chart.pushTest_apply_of_mem hc φ h3]
      show ‖deriv (fun z : ℂ => -z⁻¹) (-z⁻¹)‖ ^ 2 * φ (-(-z⁻¹)⁻¹) * _ = _
      rw [negInv_negInv, d1 _ hz0, d1 _ (neg_ne_zero.2 (inv_ne_zero hz0)), mul_right_comm, ← mul_pow, ← norm_mul]
      have e : ((-z⁻¹) ^ 2)⁻¹ * (z ^ 2)⁻¹ = 1 := by field_simp
      rw [e, norm_one, one_pow, one_mul]
    · have i1 := N37_3.integrable_mul_test (continuousOn_infinitySourceChart_lift') φ
      have i2 := N37_3.integrable_mul_test (v := fun _ => (1 : ℝ)) continuousOn_const φ
      simp only [one_mul] at i2
      rw [returnField_apply, add_assoc, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i2.const_mul _) (i1.const_mul _)]
      congr 1
      · show _ = -(h _); ring
      · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show π * chiC k * φ z + chiC k * (InteractingSLE.infinitySourceChart.2.2 z * φ z) = chiC k * (π - 2 * z.arg) * φ z
        rw [infinitySourceChart_lift]; ring
  exact N4_1.pullAdd_unique hd (Classical.epsilon_spec ⟨_, h1⟩) h1

theorem trace_of_pole {c : Curve} (hc : pole ∈ c.trace) : c.trace = insert pole (pt '' c.finiteTrace) := by
  ext z
  constructor
  · intro hz
    induction z using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w => exact Or.inr ⟨w, hz, rfl⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact hc
    · exact hw

theorem outer_value {z : ℝ} (hz : z ≠ 0) : (w.outerSteps K).value z = (N19_1Cor.outS K w).value z := by
  show -w.heights K (-z⁻¹) + (if z < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
  rcases lt_or_gt_of_ne hz with h | h
  · rw [N19_1Cor.outS_neg h, ite_eq_left h]; ring
  · rw [N19_1Cor.outS_pos h, ite_eq_right (not_lt.2 h.le)]; ring

/-- The word of the returned outward data. -/
def inW (K : ℝ) (w : Word) : Word := (N19_1Cor.retS K (w.outerSteps K)).word K 0 0

theorem inW_heights (hK : 0 < K) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (inW K w).heights K y = w.heights K y := by
  obtain ⟨S, hS, h⟩ := N33_1FinBd.word_heights hK (N19_1Cor.retS_valid (K := K) (outer_valid (w := w) (K := K)))
  refine ⟨insert 0 S, hS.insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  refine (h y hy.2).trans ?_
  have hy' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy.1)
  rw [← N19_1Cor.ret_outS (K := K) (w := w) hy.1]
  show returnData _ _ _ y = _
  simp only [returnData, liftBoundary]
  rw [outer_value hy']

theorem inW_ordered : (inW K w).ordered := N5_2.word_ordered _ _ _ _

theorem inW_legal (hK : 0 < K) (hw : w.legal) : (inW K w).legal := by
  obtain ⟨S, hS, h⟩ := inW_heights (w := w) hK
  refine ⟨inW_ordered, fun s r hr => ?_⟩
  rw [N8_4Fin.cum_of_heights hK inW_ordered hw.1 hS h s r hr]
  exact hw.2 s r hr

theorem paired_inW (hK : 0 < K) (hw : w.legal) : paired K (inW K w) = paired K w := by
  obtain ⟨S, hS, h⟩ := inW_heights (w := w) hK
  exact N33_1FinBd.paired_eq_of_heights hK inW_ordered hw.1 hS h

theorem chord_step : ChordStep := by
  intro K w hK hw Ω _ _ P _ h hh
  have hk := hK_dual hK
  have hK0 : 0 < K := by linarith
  have hb : (w.outerSteps K).valid := outer_valid
  have hcf := InteractingSLE.Theorem14.GW4Traverse.isCenteredCounterflowDriver_cfDrv theorem12Param hk.1
    (w.outerSteps K).value (w.outerSteps K).changes N2_3.theorem13 hb hh
  refine ⟨_, _, hcf, ?_⟩
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (InteractingSLE.Theorem14.GW4Traverse.cfDrv theorem12Param hk.1
    (w.outerSteps K).value (w.outerSteps K).changes (h ω)).1 t
  set ζ : Ω → ℝ≥0∞ := fun ω => (InteractingSLE.Theorem14.GW4Traverse.cfDrv theorem12Param hk.1
    (w.outerSteps K).value (w.outerSteps K).changes (h ω)).2
  obtain ⟨-, -, p3⟩ := N16_1Fin.counterflow_path hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (inW_legal hK0 hw) rfl
  have p4 := N33_1FinBd.counterflow_pair hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (inW_legal hK0 hw) rfl
  rw [paired_inW hK0 hw] at p4
  have p5 : ∀ᵐ ω ∂P, graphPath K w (returnField (π * chiC (dual K)) (chiC (dual K)) (h ω)) =
      FlowLineLaw.drvPath (fun t => W t ω) (ζ ω) := by
    have h1 := (N15_6.fieldGraph_graphPath hK0 hw.1).2
    rw [← p4.2] at h1
    exact ae_of_ae_map p4.1 h1
  refine ⟨p3.mono fun _ h => h.1, ?_⟩
  filter_upwards [p3, p5] with ω ⟨a1, a, a2, a3, a4⟩ b1
  have e : chord K w (h ω) = a.path.map exchange := by
    unfold chord
    rw [signedIn_eq, b1, a4]
  have c1 := N15_1.finiteTrace_counterflow a2.1 a2.2.1 a2.2.2.1 a2.2.2.2
  have c2 : pole ∈ (a.path.map exchange).trace := by
    rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
    refine ⟨pt 0, ?_, N6_3.exchange_zero⟩
    rw [← a2.halfChord.1]
    exact ⟨0, by simp, rfl⟩
  rw [e, trace_of_pole c2, c1, a3]
  rfl

end IGBlueprint.Lib.N42_3Fin
